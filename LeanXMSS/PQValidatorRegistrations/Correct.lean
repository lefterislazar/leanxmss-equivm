import LeanXMSS.PQValidatorRegistrations.Constructor
import LeanXMSS.PQValidatorRegistrations.Fallback
import Stele.Refine

/-!
# PQValidatorRegistrations: the bytecode refines the specification

The runtime refinement is stated under the storage precondition `storageWF` (`Common.lean`) and
with no gas bound: it is the case split of the dispatch on the caller and on the calldata size,
over the four paths of `Fallback.lean`.  The whole-contract refinement adds the constructor
(`Constructor.lean`), which stores `EXCESS_PRE_FORK` and returns the runtime code.  The contract
has no immutables, so the deployed code is the constant runtime.

This file replaces the generated one, whose case split is over selectors, of which there are none.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanXMSS.PQValidatorRegistrations

theorem pqValidatorRegistrationsCorrect :
    runtimeRefinementWithWF storageWF noGasBound config pqValidatorRegistrationsBytecode contract := by
  refine ⟨fun fork _hfork σ σ₀ g A I hcode hsize hwf _hgas ↦ ?_⟩
  by_cases hsys : I.source = systemAddress
  · exact pqValidatorRegistrationsSystemCallBody hwf hcode hsize hsys
  · by_cases hreq : I.calldata.size = 2014
    · exact pqValidatorRegistrationsRequestBody hwf hcode hsize hsys hreq
    · by_cases hempty : I.calldata.size = 0
      · exact pqValidatorRegistrationsFeeGetterBody hwf hcode hsize hsys hempty
      · exact pqValidatorRegistrationsOtherSizeBody hwf hcode hsize hsys hreq hempty

theorem pqValidatorRegistrationsContractCorrect :
    contractRefinementWF storageWF noGasBound config pqValidatorRegistrationsCreationBytecode contract :=
  .of_runtime pqValidatorRegistrationsConstructorCorrect (fun _ _ => by
    rw [restrictImmutables_noImmutables (by rfl)]
    exact pqValidatorRegistrationsCorrect)

end LeanXMSS.PQValidatorRegistrations
