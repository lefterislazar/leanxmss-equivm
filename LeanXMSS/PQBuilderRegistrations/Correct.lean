import LeanXMSS.PQBuilderRegistrations.Constructor
import LeanXMSS.PQBuilderRegistrations.Fallback
import Stele.Refine

/-!
# PQBuilderRegistrations: the bytecode refines the specification

The runtime refinement is stated under the storage precondition `storageWF` (`Common.lean`) and
with no gas bound: it is the case split of the dispatch on the caller and on the calldata size,
over the four paths of `Fallback.lean`.  The whole-contract refinement adds the constructor
(`Constructor.lean`), which stores `EXCESS_PRE_FORK` and returns the runtime code.  The contract
has no immutables, so the deployed code is the constant runtime.

This file replaces the generated one, whose case split is over selectors, of which there are none.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanXMSS.PQBuilderRegistrations

theorem pqBuilderRegistrationsCorrect :
    runtimeRefinementWithWF storageWF noGasBound config pqBuilderRegistrationsBytecode contract := by
  refine ⟨fun fork _hfork σ σ₀ g A I hcode hsize hwf _hgas ↦ ?_⟩
  by_cases hsys : I.source = systemAddress
  · exact pqBuilderRegistrationsSystemCallBody hwf hcode hsize hsys
  · by_cases hreq : I.calldata.size = 1978
    · exact pqBuilderRegistrationsRequestBody hwf hcode hsize hsys hreq
    · by_cases hempty : I.calldata.size = 0
      · exact pqBuilderRegistrationsFeeGetterBody hwf hcode hsize hsys hempty
      · exact pqBuilderRegistrationsOtherSizeBody hwf hcode hsize hsys hreq hempty

theorem pqBuilderRegistrationsContractCorrect :
    contractRefinementWF storageWF noGasBound config pqBuilderRegistrationsCreationBytecode contract :=
  .of_runtime pqBuilderRegistrationsConstructorCorrect (fun _ _ => by
    rw [restrictImmutables_noImmutables (by rfl)]
    exact pqBuilderRegistrationsCorrect)

end LeanXMSS.PQBuilderRegistrations
