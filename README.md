# EIP-8483 registration contracts: specifications and refinement proofs

[EIP-8483](https://eips.ethereum.org/EIPS/eip-8483) has two system contracts, in which validators
and builders register post-quantum keys. This repository has a specification of each, and Lean
proofs that the deployed bytecode refines it:

| Contract | Specification | Proofs | Runtime bytecode |
|---|---|---|---|
| `pq_validator_registrations` | [`SpecSyntax.lean`](LeanXMSS/PQValidatorRegistrations/SpecSyntax.lean) | [`Correct.lean`](LeanXMSS/PQValidatorRegistrations/Correct.lean) | 1297 bytes |
| `pq_builder_registrations` | [`SpecSyntax.lean`](LeanXMSS/PQBuilderRegistrations/SpecSyntax.lean) | [`Correct.lean`](LeanXMSS/PQBuilderRegistrations/Correct.lean) | 1275 bytes |

The contracts are written in [Geas](https://github.com/fjl/geas), EVM assembly, in
[ethereum/sys-asm#60](https://github.com/ethereum/sys-asm/pull/60). The specifications are written
in the Solidity-like language of [EquiVM](https://github.com/argotorg/EquiVM), Stele, with named
storage, structs, loops and internal functions, in about 240 lines of code each.

**Status: proved.** Every message to a contract either runs out of gas or ends as the
specification says, under a [precondition on the queue's indices](#the-storage-precondition): an
invariant, which is proved, and a bound on the tail, which is assumed and takes about `2^64` requests
to reach. The theorems have no `sorry` and no axiom beyond Lean's
three (`propext`, `Classical.choice`, `Quot.sound`), and their proofs use no `native_decide` and no
`bv_decide`.

**Version.** These are the "devnet-0" contracts: the bytecode of sys-asm#60 at `fa4dbd67`. The
"devnet-1" contracts of [sys-asm#62](https://github.com/ethereum/sys-asm/pull/62) (a draft, as of
2026-12-16) are not covered. They have a fixed fee, other request sizes and validator
consolidations, accept a signature at any leaf, and call a separate contract to check it.

## What the contracts do

Each contract is a queue of registration requests. Anyone can add a request for a fee, and the
system call at the end of each block takes requests out. There are no function selectors: the
contracts dispatch on the caller and on the size of the calldata.

| Caller | Calldata | Effect |
|---|---|---|
| `SYSTEM_ADDRESS` | any | returns up to 1024 queued records and removes them, updates the excess, and resets the count; non-empty calldata disables the queue |
| any other | a request, of the exact size | checks the fee and the proof of possession, and queues a record |
| any other | empty, with no value | returns the current fee |
| any other | anything else | reverts |

The two contracts differ only in these numbers and in the layout that follows from them:

| | Validator | Builder |
|---|---|---|
| BLS public key | 48 bytes | 48 bytes |
| `pq_data` | 72 bytes; the first 36 are the leanXMSS key | 36 bytes, the leanXMSS key |
| Signature | 1894 bytes | 1894 bytes |
| Request | 2014 bytes | 1978 bytes |
| Record returned by the system call | 140 bytes | 104 bytes |
| Storage words per queued request | 5 | 4 |
| Target requests per block | 512 | 2 |

## The specifications

There is no Solidity reference for these contracts. The specifications were written for this
repository from EIP-8483's pseudocode of that version, with the sizes and the order of operations
of sys-asm's code.

Storage is four words and a queue of structs. For the validator:

```solidity
struct Registration {
  uint256 sourceAddress;
  bytes32 word1;  -- validator_pubkey[0 : 32]
  bytes32 word2;  -- validator_pubkey[32 : 48] ‖ pq_data[0 : 16]
  bytes32 word3;  -- pq_data[16 : 48]
  bytes32 word4;  -- pq_data[48 : 72] ‖ 0^8
}

uint256 excess;
uint256 count;
uint256 queueHead;
uint256 queueTail;
Registration[18446744073709551616] queue;
```

The fallback has the dispatch:

```solidity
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
```

Adding a request, for the validator:

```solidity
function addRequest(bytes input, uint256 fee) internal {
  require(msg.value >= fee);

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
```

| Function | What it does |
|---|---|
| `addRequest` | checks the value against the fee and the proof of possession, then queues a record |
| `getFee`, `fakeExponential` | the fee: fixed before the first system call, then rising with the excess of requests; reverts when the queue is disabled |
| `processRequests`, `dequeue` | the system call: returns the records and advances the queue |
| `updateExcess` | updates the excess, or disables the queue when the system call has calldata |
| `verify` and the functions after it | the leanXMSS signature check, which the bytecode has inline |

The proof of possession is a leanXMSS signature at leaf 0 by the registered key. Its message binds
the key to the BLS key and to the chain. `SpecChecks.lean` in each directory checks that the named
constants are the numbers in the bytecode.

## What is proved

```lean
theorem pqValidatorRegistrationsCorrect :
    runtimeRefinementWithWF storageWF noGasBound config pqValidatorRegistrationsBytecode contract

theorem pqValidatorRegistrationsContractCorrect :
    contractRefinementWF storageWF noGasBound config pqValidatorRegistrationsCreationBytecode contract
```

and `pqBuilderRegistrationsCorrect`, `pqBuilderRegistrationsContractCorrect` for the builder.

The first is about the deployed code, at every fork that EquiVM supports (Cancun onward). The
runtime code, given any message in any world state that satisfies `storageWF`, with any amount of
gas, either runs out of gas or ends as a run of the specification does:

- on success, with the same return data and the same accounts;
- with a revert, when the specification reverts;
- halted by a write in a static call, when the specification is.

The second adds deployment: the creation code stores `EXCESS_PRE_FORK`, as the specification's
constructor does, and returns that runtime code.

Two things are not covered:

- **Gas.** The theorems say what the code computes when it finishes, not that a given gas limit is
  enough.
- **The log of a registration.** The specification has an `emit` where the bytecode has its `LOG0`,
  but Stele does not model logs, so the logged data is not checked.

### The storage precondition

The refinement assumes two conditions on the queue's indices, together called `storageWF` (in each
`Common.lean`):

1. **The invariant: `queueHead ≤ queueTail`.** The queue is `queue[queueHead : queueTail]`, and the
   system call takes its length to be `queueTail - queueHead`. That subtraction wraps, so with the
   head past the tail the contract would read records that nobody queued.
2. **The bound: `queueTail < 2^64`.** The bytecode computes the slot of item `i` (`4 + 5 i` for the
   validator, `4 + 4 i` for the builder) modulo `2^256` and checks no bound. The specification's
   queue is an array of `2^64` items whose index is checked. Below the bound the slots do not wrap
   and the two agree; at it, the specification reverts a request that the bytecode accepts.

The bound is an assumption, not an invariant: the bytecode does not enforce it, and a request at a
tail of `2^64 - 1` breaks it. The invariant is proved for as long as the bound holds.

What is proved about them is proved on the bytecode, in `PostState.lean`
([validator](LeanXMSS/PQValidatorRegistrations/PostState.lean),
[builder](LeanXMSS/PQBuilderRegistrations/PostState.lean)).

**Both hold at deployment.** After any successful contract creation with the creation code, the new
account has the runtime code and `storageWF` holds (`pqValidatorRegistrationsDeployed`,
`pqBuilderRegistrationsDeployed`). Nothing is assumed of the state before: the EVM refuses to create
a contract at an address that already has storage, so both indices start at 0, and the constructor
writes only slot 0. For the validator:

```lean
theorem pqValidatorRegistrationsDeployed {σ σ₀ σ' : AccountMap} {A A' : Substate}
    {s o a : AccountAddress} {g p v g' : UInt256} {out : ByteArray} {e : Fin 1025}
    {ζ : Option ByteArray} {H : BlockHeader} {bv : List ByteArray} {bs : ProcessedBlocks}
    (hΛ : Lambda fork σ σ₀ A s o g p v pqValidatorRegistrationsCreationBytecode e ζ H bv bs true =
      (a, σ', g', A', true, out)) :
    (σ'.getD a default).code = pqValidatorRegistrationsBytecode ∧
      ∀ I : ExecutionEnv, I.codeOwner = a → storageWF σ' I
```

**The invariant holds after every successful call** from a state with `storageWF`, and the bound is
kept by every such call but one:

| Theorem | After a successful call from a state with `storageWF` |
|---|---|
| `pqValidatorRegistrationsQueueOrdered`, `pqBuilderRegistrationsQueueOrdered` | `queueHead ≤ queueTail`, and `queueTail ≤ 2^64` |
| `pqValidatorRegistrationsStorageWF`, `pqBuilderRegistrationsStorageWF` | `storageWF`, if `queueTail` was not `2^64 - 1` before the call |

A request adds one to the tail and no other call increases it, so from deployment it takes `2^64`
requests to break the bound. Past it, nothing is proved. A call that does not succeed leaves the
storage as it was. For the validator:

```lean
theorem pqValidatorRegistrationsStorageWF {σ σ₀ σ' : AccountMap} {A A' : Substate} {I : ExecutionEnv}
    {g g' : UInt256} {o : ByteArray}
    (hwf : storageWF σ I) (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsize : I.calldata.size < UInt256.size) (htail : (slotWord σ I 3).toNat ≠ 2 ^ 64 - 1)
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o)) :
    storageWF σ' I
```

### How it is proved

Each contract is proved path by path: the system call, a request, the fee getter, and any other
calldata. Each path is a trace of the bytecode (`Trace*.lean`) and a run of the specification
(`Source*.lean`) over shared definitions, joined in `Path*.lean`. Section 8 of each `HANDOFF.md`
maps the files.

## What is trusted

- **Lean's kernel** and the three axioms above;
- **evmlean's semantics of the EVM**, in which `CHAINID` is the constant 1;
- **Stele's semantics** and EquiVM's definitions of refinement;
- **the specifications**, `SpecSyntax.lean`, and `storageWF`;
- **the bytecode**, the `Bytecode.lean` and `CreationBytecode.lean` files. The checks below tie
  these to the pinned artifacts.

That a specification says what EIP-8483 intends is for a reader to judge. Each `HANDOFF.md` has
the audit of the specification against the bytecode, and where it departs from the EIP.

## The bytecode

The bytecode is sys-asm's own, assembled with geas v0.3.3:

| Contract | Sources in sys-asm | Runtime | Creation |
|---|---|---|---|
| validator | `src/pq_validator_registrations/`, `src/common/` | 1297 bytes | 1342 bytes |
| builder | `src/pq_builder_registrations/`, `src/common/` | 1275 bytes | 1320 bytes |

The sources are pinned under each `contracts/` directory, with their hashes in `sources.sha256`,
and reproduce the bytecode byte for byte (section 1 of each `HANDOFF.md`).

## Layout

| Path in `LeanXMSS/` | Content |
|---|---|
| `PQValidatorRegistrations/` | the validator contract |
| `PQBuilderRegistrations/` | the builder contract |
| `Verifier/` | definitions and lemmas about the inlined signature check, which both proofs use |
| `Deployment.lean` | a lemma about contract creation in the EVM, which both proofs use |
| `RegistrationTest.lean`, `vectors/` | the differential test of the two contracts, and its signed requests |

The two contract directories have the same files:

| Path | Content |
|---|---|
| `SpecSyntax.lean`, `Spec.lean` | the specification, and its configuration |
| `SpecChecks.lean` | checks of the specification's constants and of its signature check |
| `Correct.lean` | the refinement theorems |
| `Common.lean` | the storage precondition, `storageWF` |
| `PostState.lean` | what deployment and calls leave of the storage precondition |
| `Fallback.lean`, `Path*.lean` | the paths of a call |
| `Constructor.lean` | the creation code |
| `Trace*.lean` | the bytecode's side of each path |
| `Source*.lean` | the specification's side of each path |
| `FeeModel.lean`, `VerifyModel.lean`, `ReqModel.lean`, `ReqLeaf.lean`, `SourceSystemModel.lean` | the definitions the two sides share |
| `Bytecode.lean`, `CreationBytecode.lean`, `Selectors.lean`, `*Blocks_*.lean` | generated: the bytecode, its disassembly and its block summaries |
| `HANDOFF.md` | provenance, and the audit of the specification against the bytecode |
| `*.report.md` | the bytecode report |
| `contracts/`, `runtime.hex`, `creation.hex`, `sources.sha256` | the pinned sources and artifacts |

## Build

```sh
lake exe cache get                      # Mathlib's compiled files
lake build
```

## Checks

```sh
# The axioms of the theorems: [propext, Classical.choice, Quot.sound]
lake env lean --stdin <<'EOF'
import LeanXMSS.PQValidatorRegistrations.Correct
import LeanXMSS.PQValidatorRegistrations.PostState
import LeanXMSS.PQBuilderRegistrations.Correct
import LeanXMSS.PQBuilderRegistrations.PostState
#print axioms LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCorrect
#print axioms LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsContractCorrect
#print axioms LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsStorageWF
#print axioms LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsDeployed
#print axioms LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCorrect
#print axioms LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsContractCorrect
#print axioms LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsStorageWF
#print axioms LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsDeployed
EOF
grep -rnwE "sorry|native_decide|bv_decide|^axiom" --include='*.lean' LeanXMSS   # nothing

# The pinned sources and artifacts, and the Lean files generated from them
for N in PQValidatorRegistrations PQBuilderRegistrations; do
  python3 .lake/packages/EquiVM/scripts/scaffold.py check \
    --dir LeanXMSS/$N --contract $N --module LeanXMSS.$N
done

# The specifications against the bytecode, on signed requests and generated cases (over an hour)
lake env lean --run LeanXMSS/RegistrationTest.lean 50
```
