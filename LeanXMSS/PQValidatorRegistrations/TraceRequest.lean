import LeanXMSS.PQValidatorRegistrations.TraceVPath
import LeanXMSS.PQValidatorRegistrations.TraceFee
import LeanXMSS.PQValidatorRegistrations.ReqModel
import LeanXMSS.PQValidatorRegistrations.ReqLeaf

/-!
# The EVM trace of a request (pc 189 onward, calldata of 2014 bytes)

After the fee (`TraceFee.lean`): the value check (block 214), the leaf check (block 221), the
verifier (`trace_verify`, pc 231 to 955), and the stores of the request (block 955), which leave
`reqMap` (`ReqModel.lean`), or the static-mode halt at its first `SSTORE`.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

/-- Block 955 in static mode: its first `SSTORE` halts. -/
theorem block_955_static {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024) (hperm : ee.perm = false)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 955) R mem aw rdata σ k C) :
    RDstatic fork pqValidatorRegistrationsBytecode g s0 := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 880) rfl).drop 54 955 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  exact RD.sstoreStatic r5 hperm d5.head (by evm_ov)

/-- The trace of a request, from pc 189 with the fee `f`. -/
theorem trace_request {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap} {k C : ℕ}
    {f : UInt256} (hsz : ee.calldata.size = 2014)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) [f]
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ k C) :
    (UInt256.lt ee.weiValue f ≠ UInt256.ofNat 0 → RDrev fork pqValidatorRegistrationsBytecode g s0) ∧
    (UInt256.lt ee.weiValue f = UInt256.ofNat 0 →
      (¬ leafZero ee.calldata → RDrev fork pqValidatorRegistrationsBytecode g s0) ∧
      (leafZero ee.calldata →
        (Model.accepts (vInput ee.calldata.toList) = false → RDrev fork pqValidatorRegistrationsBytecode g s0) ∧
        (Model.accepts (vInput ee.calldata.toList) = true →
          (ee.perm = true → RDret fork pqValidatorRegistrationsBytecode g s0 (reqMap σ ee) ByteArray.empty) ∧
          (ee.perm = false → RDstatic fork pqValidatorRegistrationsBytecode g s0)))) := by
  have h214 := pqValidatorRegistrations_block_189_taken (by simp)
    (ueq_ne_zero_iff.mpr (by rw [hsz])) h
  refine ⟨fun hv => pqValidatorRegistrations_block_1293 (by simp [pqValidatorRegistrations_block_214_taken_stack])
    (pqValidatorRegistrations_block_214_taken (R := []) (by simp) hv h214), fun hv => ?_⟩
  have h221 := pqValidatorRegistrations_block_214_fallthrough (R := []) (by simp) hv h214
  refine ⟨fun hl => pqValidatorRegistrations_block_1293 (by simp [pqValidatorRegistrations_block_214_fallthrough_stack])
    (pqValidatorRegistrations_block_221_taken (by simp [pqValidatorRegistrations_block_214_fallthrough_stack]) (fun h0 => hl ((leaf_evm _).mp h0)) h221),
    fun hl => ?_⟩
  have h231 := pqValidatorRegistrations_block_221_fallthrough (by simp [pqValidatorRegistrations_block_214_fallthrough_stack]) ((leaf_evm _).mpr hl) h221
  have hv := trace_verify (by decide) hsz h231
  refine ⟨hv.2, fun ha => ?_⟩
  obtain ⟨mem', aw', k', C', h955⟩ := hv.1 ha
  exact ⟨fun hp => pqValidatorRegistrations_block_955 (by simp [pqValidatorRegistrations_block_214_fallthrough_stack]) hp h955,
    fun hp => block_955_static (by simp [pqValidatorRegistrations_block_214_fallthrough_stack]) hp h955⟩

end LeanXMSS.PQValidatorRegistrations
