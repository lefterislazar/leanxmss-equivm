# leanXMSS verifier: refinement proof

A machine-checked proof that the Geas bytecode of the leanXMSS signature verifier of
[EIP-8483](https://github.com/ethereum/EIPs/pull/12609) refines a specification that follows the
Solidity reference `LeanXmssReference.sol` of `ethereum/leanxmss-evm-verifier`.

The theorem is `LeanXMSS.leanXmssVerifierCorrect` in `LeanXMSS/Correct.lean`:

```lean
theorem leanXmssVerifierCorrect : runtimeRefinement config leanXmssVerifierBytecode contract
```

- `leanXmssVerifierBytecode` (`LeanXMSS/Bytecode.lean`) is the 702-byte runtime code of the
  `leanxmss_test` wrapper of sys-asm, pinned in `LeanXMSS/runtime.hex`.
- `contract` (`LeanXMSS/SpecSyntax.lean`) is the specification, in Stele's Solidity notation.
- `runtimeRefinement` is defined in EquiVM's `Stele/Refine.lean`.

## Layout

| Path | Content |
|---|---|
| `LeanXMSS/SpecSyntax.lean`, `Spec.lean` | the specification |
| `LeanXMSS/Model.lean` | the verifier as functions on byte lists, which both sides are related to |
| `LeanXMSS/Source*.lean` | the specification computes the model |
| `LeanXMSS/RuntimeBlocks_*.lean`, `Trace*.lean`, `Swar.lean`, `Bytes.lean` | the bytecode computes the model |
| `LeanXMSS/Fallback.lean`, `Dispatch.lean`, `Correct.lean` | the two sides joined into the theorem |
| `LeanXMSS/contracts/` | the reference and the Geas sources, pinned by `LeanXMSS/sources.sha256` |
| `LeanXMSS/vectors/`, `VectorTest.lean` | test vectors run on the bytecode and on the specification |
| `LeanXMSS/HANDOFF.md` | provenance, the audit of the specification against the bytecode, and its differences from the reference |

## Build

Lean 4 (`lean-toolchain`) and [EquiVM](https://github.com/argotorg/EquiVM), which `lake`
fetches at the commit of `lake-manifest.json`:

```sh
lake exe cache get                      # Mathlib's compiled files
lake build LeanXMSS.Correct
```

## Checks

```sh
# the axioms of the theorem: propext, Classical.choice, Quot.sound
echo 'import LeanXMSS.Correct
#print axioms LeanXMSS.leanXmssVerifierCorrect' > /tmp/axioms.lean && lake env lean /tmp/axioms.lean

# the vectors, on the bytecode and on the specification
lake build LeanXMSS.VectorTest && lake env lean --run LeanXMSS/VectorTest.lean

# the pinned sources and the generated files
python3 .lake/packages/EquiVM/scripts/scaffold.py check \
  --dir LeanXMSS --contract LeanXmssVerifier --module LeanXMSS
```
