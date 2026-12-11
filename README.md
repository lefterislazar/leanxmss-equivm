# EIP-8483 contracts: refinement proofs

Machine-checked proofs, in Lean 4 with [EquiVM](https://github.com/argotorg/EquiVM), about three
contracts of [EIP-8483](https://github.com/ethereum/EIPs/pull/12609) as
[ethereum/sys-asm#60](https://github.com/ethereum/sys-asm/pull/60) implements them:

| Contract | Directory | Specification follows |
|---|---|---|
| the leanXMSS signature verifier | `LeanXMSS/` | the Solidity reference `LeanXmssReference.sol` of `ethereum/leanxmss-evm-verifier` |
| `pq_validator_registrations` | `LeanXMSS/PQValidatorRegistrations/` | EIP-8483's pseudocode (there is no high-level reference) |
| `pq_builder_registrations` | `LeanXMSS/PQBuilderRegistrations/` | the same, with the builder's constants |

For each, the theorem is that the deployed **bytecode refines a specification**: on every input,
the bytecode either runs out of gas or ends as the specification does (the same result, the same
return data, the same accounts afterwards). For the registration contracts this is under a
precondition on the queue indices in storage, described below.

**All three are written in [Geas](https://github.com/fjl/geas), EVM assembly, not compiled from a
high-level language.** The bytecode is what the proofs are about; it is assembled with geas v0.3.3
from the `.eas` sources of sys-asm#60, which are pinned under each `contracts/` directory with
their hashes and reproduce the bytecode byte for byte (each `HANDOFF.md`, section 1). There is no
Solidity or Vyper source whose compiler output is being checked. The specifications are separate
programs in Stele's Solidity notation, written for these proofs:

- for the verifier, from the Solidity reference, which is an independent implementation of the
  same algorithm (`LeanXMSS/HANDOFF.md` lists where the specification departs from it);
- for the registration contracts, by hand from EIP-8483's pseudocode, with the sizes of sys-asm's
  code, which the EIP text has not caught up with. Their check of the proof of possession is the
  verifier's specification, copied without change.

So a theorem here says that the Geas program does what its specification says. What the
specification says is for a reader to check against the EIP: each `HANDOFF.md` has the audit of
the specification against the bytecode and the EIP, and the differential runs.

## The verifier

The bytecode and the specification meet at a model, `Model.verifies`: a Lean function from the
calldata to whether the contract accepts it. There are three theorems.

**The bytecode follows the model** (`LeanXMSS/BytecodeModel.lean`). It is a statement about the
EVM and the model alone:

```lean
theorem leanXmssVerifierBytecode_model
    (hcode : I.code = leanXmssVerifierBytecode) (hsize : I.calldata.size < UInt256.size) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      if Model.verifies I.calldata then
        ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') Model.one)
      else ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o)
```

Run on any state with any gas, the bytecode runs out of gas, or returns the word `1` and leaves
the accounts as they were when the model accepts the calldata, or reverts when it does not.

**The specification follows the model** (`LeanXMSS/SpecModel.lean`). It is a statement about
Stele's execution of the specification and the model alone:

```lean
theorem leanXmssVerifierSpec_model :
    ∃ res, steleExec fork config contract ∅ σ σ₀ g A I res .rawBytes ∧
      if Model.verifies I.calldata then
        ∃ cs, res = .returned cs (initState σ σ₀ (.ofUInt256 g) A I) (some [.bytes Model.one])
      else res = .reverted
```

**The bytecode refines the specification** (`LeanXMSS/Correct.lean`), from the two:

```lean
theorem leanXmssVerifierCorrect : runtimeRefinement config leanXmssVerifierBytecode contract
```

- `leanXmssVerifierBytecode` (`LeanXMSS/Bytecode.lean`) is the 702-byte runtime code of the
  `leanxmss_test` wrapper of sys-asm, pinned in `LeanXMSS/runtime.hex`.
- `contract` (`LeanXMSS/SpecSyntax.lean`) is the specification, in Stele's Solidity notation. It
  follows `LeanXmssReference.sol`; `LeanXMSS/HANDOFF.md` lists the differences.
- `Model.verifies` (`LeanXMSS/Model.lean`) is the verifier as functions on byte lists.
- `runtimeRefinement` is defined in EquiVM's `Stele/Refine.lean`.

What each theorem asks a reader to trust is different. The first needs the EVM semantics and
the model, and nothing of Stele. The third needs the EVM semantics, Stele's semantics and the
specification, and not the model, which is then only the route of the proof.

`LeanXMSS/Boundary.lean` checks the separation when it is compiled: the first theorem depends on
no definition of Stele and on nothing of the specification, and the second neither on the
bytecode nor on the EVM's execution function.

### Layout of `LeanXMSS/`

| Path | Content |
|---|---|
| `LeanXMSS/Model.lean`, `Bytes.lean` | the model; it imports neither side |
| `LeanXMSS/Bytecode.lean`, `RuntimeBlocks_*.lean`, `BytecodeFacts.lean` | the bytecode and its block summaries |
| `LeanXMSS/Swar.lean`, `Trace*.lean`, `BytecodeModel.lean` | the bytecode follows the model |
| `LeanXMSS/SpecSyntax.lean`, `Spec.lean` | the specification |
| `LeanXMSS/Source*.lean`, `SpecModel.lean` | the specification follows the model |
| `LeanXMSS/Correct.lean` | the refinement, from the two |
| `LeanXMSS/Boundary.lean` | the check that the two halves share only the model |
| `LeanXMSS/contracts/` | the reference and the Geas sources, pinned by `LeanXMSS/sources.sha256` |
| `LeanXMSS/vectors/`, `VectorTest.lean`, `DiffTarget.lean` | test vectors run on the bytecode and on the specification |
| `LeanXMSS/HANDOFF.md` | provenance, the audit of the specification against the bytecode, and its differences from the reference |

### Build

Lean 4 (`lean-toolchain`) and [EquiVM](https://github.com/argotorg/EquiVM):

```sh
lake exe cache get                      # Mathlib's compiled files
lake build LeanXMSS.Correct
```

### Checks

```sh
# the axioms of the three theorems: propext, Classical.choice, Quot.sound
echo 'import LeanXMSS.Correct
#print axioms LeanXMSS.leanXmssVerifierBytecode_model
#print axioms LeanXMSS.leanXmssVerifierSpec_model
#print axioms LeanXMSS.leanXmssVerifierCorrect' > /tmp/axioms.lean && lake env lean /tmp/axioms.lean

# the boundary between the two halves
lake build LeanXMSS.Boundary

# the vectors, on the bytecode and on the specification
lake build LeanXMSS.VectorTest && lake env lean --run LeanXMSS/VectorTest.lean

# the pinned sources and the generated files
python3 .lake/packages/EquiVM/scripts/scaffold.py check \
  --dir LeanXMSS --contract LeanXmssVerifier --module LeanXMSS
```

## The registration contracts

`pq_validator_registrations` and `pq_builder_registrations` include the verifier above. Each takes
a 48-byte BLS key, its post-quantum material (the leanXMSS key) and a leanXMSS proof of
possession, charges a fee that rises with the requests of the block (EIP-8483's
`fake_exponential`), and queues a record; a system call from `SYSTEM_ADDRESS` dequeues up to 1024
records at the end of the block and updates the excess. The builder contract is the validator
contract with other constants: requests of 1978 bytes instead of 2014, four-word records instead
of five, and a target of 2 requests per block instead of 512.

**Provenance.** Both are hand-written Geas (`src/pq_validator_registrations/` and
`src/pq_builder_registrations/` of sys-asm#60 at `fa4dbd67`, with `src/common/fake_expo.eas` and
`src/common/leanxmss.eas`), assembled by geas v0.3.3. The runtime code is 1297 and 1275 bytes;
the creation code stores `EXCESS_PRE_FORK` and returns the runtime. The specifications
(`SpecSyntax.lean` in each directory) were written for these proofs, from EIP-8483 and sys-asm's
sizes; `SpecChecks.lean` checks that their copy of the verifier is the one of
`LeanXMSS/SpecSyntax.lean`, and that their computed constants are the numbers in the bytecode.

**The theorems** (in each directory's `Correct.lean`):

```lean
theorem pqValidatorRegistrationsCorrect :
    runtimeRefinementWithWF storageWF noGasBound config pqValidatorRegistrationsBytecode contract
theorem pqValidatorRegistrationsContractCorrect :
    contractRefinementWF storageWF noGasBound config pqValidatorRegistrationsCreationBytecode contract
```

and `pqBuilderRegistrationsCorrect`, `pqBuilderRegistrationsContractCorrect` for the builder. The
first is about every call of the deployed code, the second about deployment followed by every
call. Both are proved, with no `sorry` and on the axioms `propext`, `Classical.choice` and
`Quot.sound` only. They cover the four paths of the contract (the system call, a request, the
fee getter, any other calldata) and the constructor, including static calls (both sides halt at
the first storage write) and fee loops that do not end within the gas (the bytecode runs out of
gas, which the refinement allows).

**The storage precondition.** The refinement holds on storage where
`queueHead ≤ queueTail < 2^64` (`storageWF`, in each `Common.lean`). The bytecode computes the slot
of a queue item without a bound, and the specification's queue is an array of `2^64` items whose
index is checked; under the precondition the two agree. The deployed contract starts with both at
0 and only a request at a tail of `2^64 - 1` breaks it, which would take `2^64` requests
(`PQValidatorRegistrations/HANDOFF.md`, section 6). There is no bound on the starting gas
(`noGasBound`).

`PostState.lean` in each directory proves what a successful call leaves, on the bytecode (`Ξ`):
from storage with `storageWF`, `queueHead ≤ queueTail ≤ 2^64` afterwards
(`pqValidatorRegistrationsQueueOrdered`), and `storageWF` again unless the call was a request at a
tail of `2^64 - 1` (`pqValidatorRegistrationsStorageWF`); the same for the builder. By the
refinement, the specification's post-state is the same account map.

**How the proofs are built.** Unlike the verifier's, these proofs are not split into two
theorems through a model, and no `Boundary.lean` checks a separation. Each path is a bytecode
trace (`Trace*.lean`) and a run of the specification (`Source*.lean`) stated over shared
definitions (`FeeModel.lean`, `VerifyModel.lean`, `ReqModel.lean`, `SourceSystemModel.lean`) and
joined in `Path*.lean`; the verifier's part reuses the model of `LeanXMSS/` (`Model.accepts`).
Section 8 of each `HANDOFF.md` maps the files.

```sh
lake build LeanXMSS.PQValidatorRegistrations.Correct LeanXMSS.PQBuilderRegistrations.Correct
echo 'import LeanXMSS.PQValidatorRegistrations.Correct
import LeanXMSS.PQBuilderRegistrations.Correct
import LeanXMSS.PQValidatorRegistrations.PostState
import LeanXMSS.PQBuilderRegistrations.PostState
#print axioms LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCorrect
#print axioms LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsContractCorrect
#print axioms LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCorrect
#print axioms LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsContractCorrect
#print axioms LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsStorageWF
#print axioms LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsStorageWF' > /tmp/reg-axioms.lean && lake env lean /tmp/reg-axioms.lean
lake build LeanXMSS.PQValidatorRegistrations.SpecChecks LeanXMSS.PQBuilderRegistrations.SpecChecks

# the specifications against the bytecode: targeted cases, then the suite's generated ones
lake env lean --run LeanXMSS/RegistrationTest.lean 50

# proofs of possession for chain 1 (evmlean's CHAINID), for the run above
python3 -I LeanXMSS/vectors/pop/sign_pop.py > LeanXMSS/vectors/pop/requests.txt
```
