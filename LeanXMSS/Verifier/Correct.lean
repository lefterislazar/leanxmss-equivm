import LeanXMSS.Verifier.BytecodeModel
import LeanXMSS.Verifier.SpecModel
import Stele.Refine

/-!
# LeanXmssVerifier: the bytecode refines the specification

The refinement, through the model (`Model.lean`):

* `leanXmssVerifierBytecode_model` (`BytecodeModel.lean`): the bytecode returns `Model.one` or
  reverts, as `Model.verifies` says of the calldata;
* `leanXmssVerifierSpec_model` (`SpecModel.lean`): so does the specification.

Neither of the two imports the other's side, and this file is the only one that imports both.

There is no whole-contract theorem (`contractRefinement`): `ethereum/sys-asm` has no creation
code for the `leanxmss_test` wrapper (`bytecode/leanxmss_test/` holds `main.hex` only), so there
is no constructor to refine.  The specification's empty constructor is never run.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

namespace LeanXMSS

theorem leanXmssVerifierCorrect :
    runtimeRefinement config leanXmssVerifierBytecode contract := by
  refine ⟨fun fork _hfork σ σ₀ g A I hcode hsize ↦ ?_⟩
  obtain ⟨res, hexec, hres⟩ := leanXmssVerifierSpec_model (fork := fork) (σ := σ) (σ₀ := σ₀)
    (A := A) (I := I) (g := g)
  rcases leanXmssVerifierBytecode_model (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcode hsize with hoog | hevm
  · exact .outOfGas hoog
  · by_cases hv : Model.verifies I.calldata = true
    · rw [if_pos hv] at hevm hres
      obtain ⟨g', A', hxi⟩ := hevm
      obtain ⟨cs, rfl⟩ := hres
      exact .execution rfl hexec (by
        rw [hxi]
        exact .success rfl rfl (by simp [initState]) (returnDataEquiv.rawBytes rfl))
    · rw [if_neg hv] at hevm hres
      obtain ⟨g', o, hxi⟩ := hevm
      subst hres
      exact .execution rfl hexec (by rw [hxi]; exact .revert rfl rfl)

end LeanXMSS
