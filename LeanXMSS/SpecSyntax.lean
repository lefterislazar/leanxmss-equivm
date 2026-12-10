import Stele.Notation

/-!
# LeanXmssVerifier surface spec

The leanXMSS signature verifier of EIP-8483, as the `leanxmss_test` wrapper of `ethereum/sys-asm`
runs it (`contracts/sys-asm/src/common/leanxmss_test.eas`, which includes `leanxmss.eas`).
`HANDOFF.md` records the provenance and the audit.

The specification is `LeanXmssReference.verify` of `ethereum/leanxmss-evm-verifier`
(`contracts/leanxmss-evm-verifier/contracts/test/helpers/LeanXmssReference.sol`).  Its functions
are below under their names, in its order, with its statements: `verify`, `root`, `leafIndex`,
`otsLeaf`, `messageDigest`, `digits`, `chainEnds`, `fold`, `parent`, `th`, `adrs`, `fromLe`.

The bytecode has no selector dispatch: every message runs the same code on the raw calldata,
`publicKey (36) ‖ message (36) ‖ signature (1894)`.  The entry point is therefore a `fallback`,
and it is the only part with no counterpart in the reference:

* it reverts unless the calldata is 1966 bytes (the wrapper's one size check);
* it reverts unless `verify` of the three fields is `true`, where the reference returns `false`;
* it returns the 32-byte word `1`;
* it is `payable`: the wrapper has no `CALLVALUE` check.

The wrapper rejects a digest that is not a codeword before it walks the chains.  `verify` does
not: like the reference, it computes the root for any digest and returns
`codeword && reached == root`.  Neither order is observable.

What the surface language makes different from the Solidity:

* an internal call is bound to a name before it is used, and a pair is read as `r.0`, `r.1`;
* bit operations name their width (`>>[uint32]`): integers are mathematical;
* `digits` returns a `uint256[]` of length `CHAINS` for the reference's `uint256[CHAINS]`;
* `FRAME` is `bytes28(0x…)` for the reference's `hex"…"`.
-/

open Stele Stele.Notation

namespace LeanXMSS.Syntax

def contractSyntax : ContractDecl := solidity% contract LeanXmssVerifier {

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

  constructor() payable {
  }

  -- The wrapper: `publicKey ‖ message ‖ signature` in, the word `1` out when `Ver` accepts.
  fallback(bytes input) external payable returns (bytes) {
    require(input.length == 1966);
    var accepted = verify(input[0 : 36], input[36 : 72], input[72 : 1966]);
    require(accepted);
    return abi.encodePacked(uint256(1));
  }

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

end LeanXMSS.Syntax
