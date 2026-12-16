import Stele.Notation

/-!
# PQValidatorRegistrations surface spec

The EIP-8483 contract for registrations of post-quantum material for validators, as
`ethereum/sys-asm` implements it in Geas (`contracts/sys-asm/src/pq_validator_registrations/`,
which includes `common/fake_expo.eas` and `common/leanxmss.eas`).  `HANDOFF.md` records the
provenance and the audit.

There is no Solidity reference for this contract.  The specification follows the pseudocode of
EIP-8483 (`add_pq_registration_request`, `get_fee`, `fake_exponential`,
`process_pq_registration_requests`, `dequeue_pq_registration_requests`, `update_excess`) with
the sizes of the sys-asm code, which the EIP text has not caught up with (72 bytes of `pq_data`,
a 36-byte leanXMSS key, a 1894-byte signature).  Where the pseudocode and the bytecode differ in
order, the specification follows the bytecode; `HANDOFF.md` lists the places.

The proof of possession is checked with `verify` and `leafIndex`, which are the functions of
`LeanXMSS/Verifier/SpecSyntax.lean` (`LeanXmssReference.sol`) copied without change, with the constants
they use.  `Spec.lean` checks that the copy is identical.

The bytecode has no selector dispatch.  It dispatches on the caller and on the calldata size, so
the entry point is a `fallback` over the raw calldata that returns raw bytes:

* from `SYSTEM_ADDRESS`, any calldata: dequeue (`processRequests`);
* otherwise, `REQUEST_SIZE` bytes: add a request (`addRequest`), and return nothing;
* otherwise, no bytes and no value: return the fee as a word;
* anything else reverts.

Storage is the queue of EIP-7251 in solc's layout: four words at slots 0 to 3, then the queue,
an array of five-word items from slot 4, so item `i` is at slots `4 + 5 i … 8 + 5 i`.  Every
field is a whole word, as the bytecode reads and writes them.  The queue is declared with
`QUEUE_CAPACITY` items: the bytecode computes `4 + 5 i` modulo `2^256` and never checks a bound,
so the refinement holds on storage whose indices stay below the capacity (`storageWF` in
`Common.lean`).

What the surface language makes different from the bytecode's arithmetic: integers are
mathematical, so every operation that wraps in the bytecode is written `uint256(…)`.
-/

open Stele Stele.Notation

namespace LeanXMSS.PQValidatorRegistrations.Syntax

def contractSyntax : ContractDecl := solidity% contract PQValidatorRegistrations {

  -- A queued request: `source_address ‖ validator_pubkey ‖ pq_data`, 140 bytes in five words.
  struct Registration {
    -- The caller, as a word (`CALLER`).
    uint256 sourceAddress;
    -- `validator_pubkey[0 : 32]`.
    bytes32 word1;
    -- `validator_pubkey[32 : 48] ‖ pq_data[0 : 16]`.
    bytes32 word2;
    -- `pq_data[16 : 48]`.
    bytes32 word3;
    -- `pq_data[48 : 72] ‖ 0^8`.
    bytes32 word4;
  }

  -- Slot 0: the excess, or `EXCESS_INHIBITOR` or `EXCESS_PRE_FORK`.
  uint256 excess;
  -- Slot 1: the requests added since the last system call.
  uint256 count;
  -- Slot 2 and 3: the queue is `queue[queueHead : queueTail]`.
  uint256 queueHead;
  uint256 queueTail;
  -- Slot 4 on: the queue, of `QUEUE_CAPACITY` items.  The type needs the number as a literal.
  Registration[18446744073709551616] queue;

  address constant SYSTEM_ADDRESS = address(0xfffffffffffffffffffffffffffffffffffffffe);

  uint256 constant QUEUE_CAPACITY = 2 ** 64;
  uint256 constant EXCESS_INHIBITOR = 2 ** 256 - 1;
  uint256 constant EXCESS_PRE_FORK = 2 ** 256 - 2;
  uint256 constant PRE_FORK_FEE = 500000000000000;
  uint256 constant MIN_FEE = 1;
  uint256 constant TARGET_PER_BLOCK = 512;
  uint256 constant MAX_PER_BLOCK = 1024;
  uint256 constant FEE_UPDATE_FRACTION = 17;

  -- The request: `validator_pubkey (48) ‖ pq_data (72) ‖ signature (SIGNATURE_LENGTH)`.  The
  -- leanXMSS key is `pq_data[0 : KEY_LENGTH]`, so the message signs the first `SIGNED_LENGTH` bytes.
  uint256 constant BLS_PUBKEY_LENGTH = 48;
  uint256 constant PQ_DATA_LENGTH = 72;
  uint256 constant XMSS_PUBKEY_OFFSET = BLS_PUBKEY_LENGTH;
  uint256 constant SIGNED_LENGTH = XMSS_PUBKEY_OFFSET + KEY_LENGTH;
  uint256 constant INPUT_SIZE = BLS_PUBKEY_LENGTH + PQ_DATA_LENGTH;
  uint256 constant REQUEST_SIZE = INPUT_SIZE + SIGNATURE_LENGTH;

  -- The domain of the message of a proof of possession.  `SpecChecks.lean` checks that it is the
  -- word the bytecode pushes.
  bytes32 constant POP_DOMAIN = keccak256("leanXMSS registration proof of possession v1");

  -- The constants of `LeanXMSS/Verifier/SpecSyntax.lean`, unchanged.
  -- `n`: the length of a hash value, in bytes.
  uint256 constant N = 18;
  -- `v`: the chains of a one-time key, which have the positions 0 to 3.
  uint256 constant CHAINS = 72;
  -- `T`: the sum of the digits of a codeword.
  uint256 constant TARGET_SUM = 147;
  -- `h`: the height of the tree.
  uint256 constant HEIGHT = 32;
  uint256 constant KEY_LENGTH = 36;
  uint256 constant MESSAGE_LENGTH = 36;
  uint256 constant SIGNATURE_LENGTH = 1894;

  -- FIPS 205 compressed address types: chain step, one-time public key, tree node.
  uint8 constant ADRS_CHAIN = 0;
  uint8 constant ADRS_WOTS_PK = 1;
  uint8 constant ADRS_TREE = 2;

  -- `BE_8(0) ‖ BE_8(26) ‖ ctx`: the 28-byte prefix of the framed message `M'`, where `ctx` is
  -- the 26 ASCII bytes `leanXMSS:n18:h32:w4v72T147`.
  bytes28 constant FRAME = bytes28(0x001a6c65616e584d53533a6e31383a6833323a773476373254313437);

  -- The constructor stores `EXCESS_PRE_FORK`: requests pay the fixed fee until the first system
  -- call.  It has no `CALLVALUE` check.
  constructor() payable {
    excess = EXCESS_PRE_FORK;
  }

  -- `anonymous`: the record is the data of a `LOG0`.  Stele does not model the log.
  event Registered(bytes record) anonymous;

  fallback(bytes input) external payable returns (bytes) {
    if (msg.sender == SYSTEM_ADDRESS) {
      var requests = processRequests(input);
      return requests;
    }
    var fee = getFee();
    if (input.length == REQUEST_SIZE) {
      var _added = addRequest(input, fee);
      return bytes("");
    }
    -- The fee getter.
    require(input.length == 0);
    require(msg.value == 0);
    return abi.encodePacked(uint256(fee));
  }

  -- `add_pq_registration_request`, after `get_fee` (the bytecode computes the fee before it
  -- checks the size of the calldata).
  function addRequest(bytes input, uint256 fee) internal {
    require(msg.value >= fee);

    -- `valid_proof_of_possession`: a signature at leaf 0, by the key `pq_data[0 : 36]`, of
    -- `keccak256(POP_DOMAIN ‖ chain_id ‖ validator_pubkey ‖ pq_data[0 : 36]) ‖ 0^4`.  The leaf is
    -- checked first.
    var leaf = leafIndex(input[INPUT_SIZE : REQUEST_SIZE]);
    require(leaf == 0);
    bytes32 digest = keccak256(abi.encodePacked(bytes32(POP_DOMAIN), uint256(block.chainid),
      bytes(input[0 : SIGNED_LENGTH])));
    bytes message = bytes.concat(digest, bytes4(0));
    var accepted = verify(input[XMSS_PUBKEY_OFFSET : SIGNED_LENGTH], message,
      input[INPUT_SIZE : REQUEST_SIZE]);
    require(accepted);

    count = uint256(count + 1);

    uint256 tail = queueTail;
    queue[tail].sourceAddress = uint256(uint160(msg.sender));
    queue[tail].word1 = bytes32(input[0 : 32]);
    queue[tail].word2 = bytes32(input[32 : 64]);
    queue[tail].word3 = bytes32(input[64 : 96]);
    queue[tail].word4 = bytes32(bytes.concat(input[96 : INPUT_SIZE], bytes8(0)));
    emit Registered(abi.encodePacked(address(msg.sender), bytes(input[0 : INPUT_SIZE])));
    queueTail = uint256(tail + 1);
  }

  -- `get_fee`.
  function getFee() internal returns (uint256) {
    uint256 e = excess;
    require(e != EXCESS_INHIBITOR);
    if (e == EXCESS_PRE_FORK) {
      return PRE_FORK_FEE;
    }
    uint256 c = count;
    if (c > TARGET_PER_BLOCK) {
      e = uint256(e + (c - TARGET_PER_BLOCK));
    }
    var fee = fakeExponential(MIN_FEE, e, FEE_UPDATE_FRACTION);
    return fee;
  }

  -- `fake_exponential`, with the bytecode's wrapping arithmetic.
  function fakeExponential(uint256 factor, uint256 numerator, uint256 denominator)
      internal returns (uint256) {
    uint256 i = 1;
    uint256 output = 0;
    uint256 accum = uint256(factor * denominator);
    while (accum > 0) {
      output = uint256(output + accum);
      accum = uint256(accum * numerator) / uint256(denominator * i);
      i = uint256(i + 1);
    }
    return output / denominator;
  }

  -- `process_pq_registration_requests`: the records dequeued, concatenated.
  function processRequests(bytes input) internal returns (bytes) {
    var requests = dequeue();
    var _updated = updateExcess(input);
    count = 0;
    return requests;
  }

  -- `dequeue_pq_registration_requests`.
  function dequeue() internal returns (bytes) {
    uint256 tail = queueTail;
    uint256 head = queueHead;
    uint256 n = uint256(tail - head);
    if (n >= MAX_PER_BLOCK) {
      n = MAX_PER_BLOCK;
    }
    bytes memory requests = "";
    for (uint256 i = 0; i < n; i++) {
      uint256 k = uint256(head + i);
      -- The source address is the low 20 bytes of its word.
      requests = bytes.concat(requests, bytes20(uint160(queue[k].sourceAddress)),
        queue[k].word1, queue[k].word2, queue[k].word3, bytes24(queue[k].word4));
    }
    uint256 newHead = uint256(head + n);
    if (newHead == tail) {
      queueHead = 0;
      queueTail = 0;
    } else {
      queueHead = newHead;
    }
    return requests;
  }

  -- `update_excess`.
  function updateExcess(bytes input) internal {
    if (input.length != 0) {
      excess = EXCESS_INHIBITOR;
      return;
    }
    uint256 previous = excess;
    uint256 added = count;
    uint256 next = 0;
    if (previous < EXCESS_PRE_FORK) {
      uint256 sum = uint256(previous + added);
      if (sum > TARGET_PER_BLOCK) {
        next = sum - TARGET_PER_BLOCK;
      }
    }
    excess = next;
  }

  -- The verifier: the functions of `LeanXMSS/Verifier/SpecSyntax.lean`, unchanged.

  -- `Ver(root, P, M, σ)`: whether `signature` is a signature of `message` under `publicKey`.
  function verify(bytes publicKey, bytes message, bytes signature) internal returns (bool) {
    if (publicKey.length != KEY_LENGTH) { return false; }
    if (message.length != MESSAGE_LENGTH) { return false; }
    if (signature.length != SIGNATURE_LENGTH) { return false; }
    var r = root(publicKey, message, signature);
    return r.0 && r.1 == bytes18(publicKey[0 : 18]);
  }

  -- `V_32 = Tree.fold(e, Ots.leaf(e, M, R, y), π)`: the root that `signature` reaches from
  -- `message`, under `publicKey`, and whether its digest is a codeword.
  function root(bytes publicKey, bytes message, bytes signature) internal returns (bool, bytes18) {
    bytes18 pkRoot = bytes18(publicKey[0 : 18]);
    bytes18 parameter = bytes18(publicKey[18 : 36]);
    var index = leafIndex(signature);
    var ots = otsLeaf(parameter, pkRoot, index, message[0 : 36], bytes18(signature[4 : 22]),
      signature[22 : 1318]);
    var reached = fold(parameter, index, ots.1, signature[1318 : 1894]);
    return (ots.0, reached);
  }

  -- `e`: the leaf index of a signature, which starts with `LE_32(e)`.
  function leafIndex(bytes signature) internal returns (uint32) {
    var z = fromLe(signature[0 : 4]);
    return uint32(z);
  }

  -- `Ots.leaf(e, M, R, y)`: the leaf of the one-time key `e` that the chain values `y` reach
  -- from the digest of `M` and `R`, and whether that digest is a codeword.
  function otsLeaf(bytes18 parameter, bytes18 pkRoot, uint32 e, bytes message, bytes18 randomizer,
      bytes values) internal returns (bool, bytes18) {
    var digest = messageDigest(randomizer, parameter, pkRoot, e, message);
    var x = digits(digest);

    -- `D` is a codeword when its `v` digits sum to `T`.
    uint256 sum = 0;
    for (uint256 i = 0; i < CHAINS; i++) {
      sum += x[i];
    }
    bool codeword = sum == TARGET_SUM;

    -- `X_{0,e} = Th(A(0, 0, 1, e, 0, 0), C_{0,3} ‖ … ‖ C_{71,3})`.
    var a = adrs(ADRS_WOTS_PK, e, 0, 0);
    var ends = chainEnds(parameter, e, x, values);
    var leaf = th(parameter, a, ends);
    return (codeword, leaf);
  }

  -- `⌊Keccak(R ‖ P ‖ root ‖ M' ‖ BE_32(e))⌋_18`: the first 18 bytes of the digest of the framed
  -- message `M' = FRAME ‖ M` and the randomizer `R` for key `(root, P)` at leaf `e`.
  function messageDigest(bytes18 randomizer, bytes18 parameter, bytes18 pkRoot, uint32 e,
      bytes message) internal returns (bytes18) {
    return bytes18(
      keccak256(bytes.concat(randomizer, parameter, pkRoot, FRAME, message, bytes4(e))));
  }

  -- The `v` digits of a digest, most significant first (FIPS 205 `base_2b`):
  -- `x_i = ⌊D_{⌊i/4⌋} / 2^{6 - 2 (i mod 4)}⌋ mod 4`.
  function digits(bytes18 digest) internal returns (uint256[]) {
    uint256[] x = new uint256[](CHAINS);
    for (uint256 i = 0; i < CHAINS; i++) {
      x[i] = (uint8(digest[i / 4]) >>[uint8] (6 - 2 * (i % 4))) &[uint8] 3;
    }
    return x;
  }

  -- `C_{0,3} ‖ … ‖ C_{71,3}`: the ends of the chains of key `e`.  `y_i` is the value of chain `i`
  -- at position `x_i`, and the walk goes from there to position 3.
  function chainEnds(bytes18 parameter, uint32 e, uint256[] x, bytes values)
      internal returns (bytes) {
    bytes memory ends = "";
    for (uint256 i = 0; i < CHAINS; i++) {
      bytes18 value = bytes18(values[18 * i : 18 * i + 18]);
      -- `C_{i,μ+1} = Th(A(0, 0, 0, e, i, μ), C_{i,μ})`, for `μ = x_i, …, 2`.
      for (uint256 position = x[i]; position < 3; position++) {
        var a = adrs(ADRS_CHAIN, e, uint32(i), uint32(position));
        var next = th(parameter, a, bytes.concat(value));
        value = next;
      }
      ends = bytes.concat(ends, value);
    }
    return ends;
  }

  -- `Tree.fold(e, X, π)`: the root that the leaf `X` of key `e` reaches with the path `π`, which
  -- has the sibling of each of its `h` levels.
  function fold(bytes18 parameter, uint32 e, bytes18 leaf, bytes path) internal returns (bytes18) {
    bytes18 node = leaf;
    for (uint256 level = 0; level < HEIGHT; level++) {
      var above = parent(parameter, e, level, node, bytes18(path[18 * level : 18 * level + 18]));
      node = above;
    }
    return node;
  }

  -- `V_{λ+1} = Th(A(0, 0, 2, 0, λ + 1, ⌊e / 2^{λ+1}⌋), V_λ ‖ π_λ)`: the node above `V_λ`, the
  -- node at level `λ` of the path of key `e`, from its sibling `π_λ`.  The two children are
  -- swapped when bit `λ` of `e` is one.
  function parent(bytes18 parameter, uint32 e, uint256 level, bytes18 node, bytes18 sibling)
      internal returns (bytes18) {
    bool swapped = ((e >>[uint32] level) &[uint32] 1) == 1;
    var a = adrs(ADRS_TREE, 0, uint32(level + 1), uint32(uint64(e) >>[uint64] (level + 1)));
    var above = th(parameter, a,
      swapped ? bytes.concat(sibling, node) : bytes.concat(node, sibling));
    return above;
  }

  -- `Th(A, x) = ⌊Keccak(P ‖ A ‖ x)⌋_18`: the first 18 bytes of the Keccak-256 of `P ‖ A ‖ x`.
  function th(bytes18 parameter, bytes22 a, bytes payload) internal returns (bytes18) {
    return bytes18(keccak256(bytes.concat(parameter, a, payload)));
  }

  -- `A(0, 0, t, e, w_2, w_3) = BE_8(0) ‖ BE_64(0) ‖ BE_8(t) ‖ BE_32(e) ‖ BE_32(w_2) ‖ BE_32(w_3)`:
  -- FIPS 205's 22-byte compressed address at layer 0 and tree 0.
  function adrs(uint8 typ, uint32 keypair, uint32 word2, uint32 word3)
      internal returns (bytes22) {
    return bytes22(bytes.concat(
      bytes1(0), bytes8(0), bytes1(typ), bytes4(keypair), bytes4(word2), bytes4(word3)));
  }

  -- `LE⁻¹`: the integer that `encoded` is the little-endian encoding of.
  function fromLe(bytes encoded) internal returns (uint256) {
    uint256 z = 0;
    for (uint256 i = 0; i < encoded.length; i++) {
      z += uint256(uint8(encoded[i])) <<[uint256] (8 * i);
    }
    return z;
  }
}

end LeanXMSS.PQValidatorRegistrations.Syntax
