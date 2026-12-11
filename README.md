# leanXMSS verifier: refinement proof

A machine-checked proof that the Geas bytecode of the leanXMSS signature verifier of
[EIP-8483](https://github.com/ethereum/EIPs/pull/12609) refines a specification that follows the
Solidity reference `LeanXmssReference.sol` of `ethereum/leanxmss-evm-verifier`.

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

## Layout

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

## Build

Lean 4 (`lean-toolchain`) and [EquiVM](https://github.com/argotorg/EquiVM):

```sh
lake exe cache get                      # Mathlib's compiled files
lake build LeanXMSS.Correct
```

## Checks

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

## The registration contracts (scaffolds, not yet proved)

The two other contracts of the pull request include the same verifier:
`pq_validator_registrations` and `pq_builder_registrations` of sys-asm#60. Each takes a 48-byte
BLS key, its post-quantum material and a leanXMSS proof of possession, charges a fee, and queues a
record that a system call dequeues at the end of the block. Their scaffolds are under
`LeanXMSS/PQValidatorRegistrations/` and `LeanXMSS/PQBuilderRegistrations/`: the pinned Geas
sources and bytecode, a Stele specification, the generated bytecode files and block summaries,
and the proof skeleton. Each `HANDOFF.md` has the provenance, the audit and the plan.

There is no Solidity reference for these contracts. Each specification follows EIP-8483's
pseudocode with sys-asm's sizes, which the EIP text has not caught up with. It checks the proof
of possession with the `verify` of `LeanXMSS/SpecSyntax.lean`, copied without change
(`SpecChecks.lean` checks the copy). Storage is the EIP-7251 queue as solc storage: four words,
then an array of four- or five-word structs from slot 4. The refinement is stated under a storage
precondition on the queue indices, `queueHead ≤ queueTail < 2^64`:

```lean
theorem pqValidatorRegistrationsCorrect :
    runtimeRefinementWithWF storageWF noGasBound config pqValidatorRegistrationsBytecode contract
theorem pqValidatorRegistrationsContractCorrect :
    contractRefinementWF storageWF noGasBound config pqValidatorRegistrationsCreationBytecode contract
```

and the same for the builder. Both are composed from `sorry` stubs: one per path of the contract
(`Fallback.lean`: system call, request, fee getter, other sizes) and the constructor.

```sh
lake build LeanXMSS.PQValidatorRegistrations.Correct LeanXMSS.PQBuilderRegistrations.Correct
lake build LeanXMSS.PQValidatorRegistrations.SpecChecks LeanXMSS.PQBuilderRegistrations.SpecChecks

# the specifications against the bytecode: targeted cases, then the suite's generated ones
lake env lean --run LeanXMSS/RegistrationTest.lean 50

# proofs of possession for chain 1 (evmlean's CHAINID), for the run above
python3 -I LeanXMSS/vectors/pop/sign_pop.py > LeanXMSS/vectors/pop/requests.txt
```
