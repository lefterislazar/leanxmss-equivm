import LeanXMSS.PQBuilderRegistrations.TraceVPath
import LeanXMSS.PQBuilderRegistrations.TraceFee
import LeanXMSS.PQBuilderRegistrations.ReqModel
import LeanXMSS.PQBuilderRegistrations.ReqLeaf

/-!
# The EVM trace of a request (pc 187 onward, calldata of 1978 bytes)

After the fee (`TraceFee.lean`): the value check (block 212), the leaf check (block 219), the
verifier (`trace_verify`, pc 229 to 953), and the stores of the request (block 953), which leave
`reqMap` (`ReqModel.lean`), or the static-mode halt at its first `SSTORE`.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open pqBuilderRegistrationsBlocks

namespace LeanXMSS.PQBuilderRegistrations

variable {fork : Ethereum.Fork}

/-- Block 953 in static mode: its first `SSTORE` halts. -/
theorem block_953_static {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024) (hperm : ee.perm = false)
    (h : RD fork pqBuilderRegistrationsBytecode ee g s0 (UInt256.ofNat 953) R mem aw rdata σ k C) :
    RDstatic fork pqBuilderRegistrationsBytecode g s0 := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.Bytecode.decodes_code (t := 878) rfl).drop 54 953 rfl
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

/-- The trace of a request, from pc 187 with the fee `f`. -/
theorem trace_request {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap} {k C : ℕ}
    {f : UInt256} (hsz : ee.calldata.size = 1978)
    (h : RD fork pqBuilderRegistrationsBytecode ee g s0 (UInt256.ofNat 187) [f]
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ k C) :
    (UInt256.lt ee.weiValue f ≠ UInt256.ofNat 0 → RDrev fork pqBuilderRegistrationsBytecode g s0) ∧
    (UInt256.lt ee.weiValue f = UInt256.ofNat 0 →
      (¬ leafZero ee.calldata → RDrev fork pqBuilderRegistrationsBytecode g s0) ∧
      (leafZero ee.calldata →
        (Model.accepts (vInput ee.calldata.toList) = false → RDrev fork pqBuilderRegistrationsBytecode g s0) ∧
        (Model.accepts (vInput ee.calldata.toList) = true →
          (ee.perm = true → RDret fork pqBuilderRegistrationsBytecode g s0 (reqMap σ ee) ByteArray.empty) ∧
          (ee.perm = false → RDstatic fork pqBuilderRegistrationsBytecode g s0)))) := by
  have h212 := pqBuilderRegistrations_block_187_taken (by simp)
    (ueq_ne_zero_iff.mpr (by rw [hsz])) h
  refine ⟨fun hv => pqBuilderRegistrations_block_1271 (by simp [pqBuilderRegistrations_block_212_taken_stack])
    (pqBuilderRegistrations_block_212_taken (R := []) (by simp) hv h212), fun hv => ?_⟩
  have h219 := pqBuilderRegistrations_block_212_fallthrough (R := []) (by simp) hv h212
  refine ⟨fun hl => pqBuilderRegistrations_block_1271 (by simp [pqBuilderRegistrations_block_212_fallthrough_stack])
    (pqBuilderRegistrations_block_219_taken (by simp [pqBuilderRegistrations_block_212_fallthrough_stack]) (fun h0 => hl ((leaf_evm _).mp h0)) h219),
    fun hl => ?_⟩
  have h229 := pqBuilderRegistrations_block_219_fallthrough (by simp [pqBuilderRegistrations_block_212_fallthrough_stack]) ((leaf_evm _).mpr hl) h219
  have hv := trace_verify (by decide) hsz h229
  refine ⟨hv.2, fun ha => ?_⟩
  obtain ⟨mem', aw', k', C', h953⟩ := hv.1 ha
  exact ⟨fun hp => pqBuilderRegistrations_block_953 (by simp [pqBuilderRegistrations_block_212_fallthrough_stack]) hp h953,
    fun hp => block_953_static (by simp [pqBuilderRegistrations_block_212_fallthrough_stack]) hp h953⟩

end LeanXMSS.PQBuilderRegistrations
