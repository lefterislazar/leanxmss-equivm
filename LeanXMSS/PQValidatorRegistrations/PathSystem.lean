import LeanXMSS.PQValidatorRegistrations.TraceSystem
import LeanXMSS.PQValidatorRegistrations.SourceSystem
import LeanXMSS.PQValidatorRegistrations.PathFee

/-!
# The path of a call from `SYSTEM_ADDRESS`

The bytecode's trace (`trace_sys`, `TraceSystem.lean`) and the specification's (`fb_system`,
`SourceSystem.lean`) return the same records and leave the same account map; with
`I.perm = false` both halt at the first store.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

/-- A call from `SYSTEM_ADDRESS`, with any calldata. -/
theorem systemCallPath {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}
    (hwf : storageWF σ I) (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsize : I.calldata.size < UInt256.size) (hsys : I.source = systemAddress) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := Sat256.ofUInt256 g) hcode
  obtain ⟨ht, hf⟩ := trace_sys h0 hsys
  obtain ⟨hst, hsf⟩ := fb_system (fork := fork) (evm := initState σ σ₀ (.ofUInt256 g) A I) rfl rfl hwf hsize hsys
  cases hp : I.perm
  · rcases hf hp with hoog | hstat
    · exact refine_oog hoog hcode
    · exact .execution rfl (steleExec_of_body (hsf hp))
        (by rw [Xi_error_of_X (by rw [hcode]; exact hstat)]; exact .staticHalt rfl rfl)
  · obtain ⟨s, evm', hb, hM⟩ := hst hp
    exact refine_ret hcode (ht hp) (steleExec_of_body hb) hM

end LeanXMSS.PQValidatorRegistrations
