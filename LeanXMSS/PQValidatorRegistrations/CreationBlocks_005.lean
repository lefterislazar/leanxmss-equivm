import Reasoning.Reach
import Reasoning.Initcode
import LeanXMSS.PQValidatorRegistrations.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqValidatorRegistrationsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 1107. -/
theorem pqValidatorRegistrationsCreation_block_1107_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1137) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1107) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1137) (x0 :: x1 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1107) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.eq d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1137) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 1137) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1107_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1137) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1107) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1137) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1107_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1107. -/
theorem pqValidatorRegistrationsCreation_block_1107_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1107) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1115) (x0 :: x1 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1107) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.eq d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1137) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1107_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1107) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1115) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1107_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1115`. -/
def pqValidatorRegistrationsCreation_block_1115_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: x1 :: x2 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_1115`. -/
def pqValidatorRegistrationsCreation_block_1115_memory {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x2 : UInt256} : ByteArray :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 4) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) (x0 + x2)))) (⟨0⟩ : UInt256))).toByteArray.write 0 ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 3) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) (x0 + x2)))) (⟨0⟩ : UInt256))).toByteArray.write 0 ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) (x0 + x2)))) (⟨0⟩ : UInt256))).toByteArray.write 0 ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) (x0 + x2)))) (⟨0⟩ : UInt256))).toByteArray.write 0 ((UInt256.shiftLeft (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) (x0 + x2))) (⟨0⟩ : UInt256))) (UInt256.ofNat 96)).toByteArray.write 0 mem (UInt256.mul (UInt256.ofNat 140) x0).toNat 32) ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0)).toNat 32) ((UInt256.ofNat 32) + ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0))).toNat 32) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0)))).toNat 32) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0))))).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1115. -/
theorem pqValidatorRegistrationsCreation_block_1115 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1062) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1115) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1062) (pqValidatorRegistrationsCreation_block_1115_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_1115_memory (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2)) (M (M (M (M (M aw (UInt256.mul (UInt256.ofNat 140) x0) (⟨32⟩ : UInt256)) ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0))) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0)))) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + ((UInt256.ofNat 20) + (UInt256.mul (UInt256.ofNat 140) x0))))) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1107) rfl).drop 6 1115 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 5) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mul d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 4) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 140) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  obtain ⟨_, _, r12⟩ := RD.sload r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 96) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.shl d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 20) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 1) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨_, _, r22⟩ := RD.sload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup2 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 32) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 2) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  obtain ⟨_, _, r30⟩ := RD.sload r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 32) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup2 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (UInt256.ofNat 3) d35.head (by evm_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.add d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  obtain ⟨_, _, r38⟩ := RD.sload r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMstore r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 32) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.add d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 4) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  obtain ⟨_, _, r46⟩ := RD.sload r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.swap1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genMstore r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 1) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.add d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push2 (UInt256.ofNat 1062) d50.head (by evm_ov)
  have d51 := d50.next 3 rfl
  have r52 := r51.jump d51.head (j tail (UInt256.ofNat 1062) hvalid) (by evm_ov)
  exact ⟨_, _, r52⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1115_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1062) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1115) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1062) (pqValidatorRegistrationsCreation_block_1115_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_1115_memory (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_1115 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1182_taken`. -/
def pqValidatorRegistrationsCreation_block_1182_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (x2 + x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1182. -/
theorem pqValidatorRegistrationsCreation_block_1182_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x3 (x2 + x1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1155) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1182) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1155) (pqValidatorRegistrationsCreation_block_1182_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1182) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.eq d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1155) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (j tail (UInt256.ofNat 1155) hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1182_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x3 (x2 + x1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1155) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1182) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1155) (pqValidatorRegistrationsCreation_block_1182_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1182_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1182_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_1182_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (x2 + x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1182. -/
theorem pqValidatorRegistrationsCreation_block_1182_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x3 (x2 + x1)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1182) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1192) (pqValidatorRegistrationsCreation_block_1182_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1182) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.eq d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1155) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1182_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq x3 (x2 + x1)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1182) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1192) (pqValidatorRegistrationsCreation_block_1182_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1182_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1192`. -/
def pqValidatorRegistrationsCreation_block_1192_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1192. -/
theorem pqValidatorRegistrationsCreation_block_1192 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1166) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1192) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1166) (pqValidatorRegistrationsCreation_block_1192_stack (x0 := x0) (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x1) k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1182) rfl).drop 8 1192 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1166) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (j tail (UInt256.ofNat 1166) hvalid) (by evm_ov)
  exact ⟨_, _, r5⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1192_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1166) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1192) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1166) (pqValidatorRegistrationsCreation_block_1192_stack (x0 := x0) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x1) k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_1192 hstack hperm hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1200`. -/
def pqValidatorRegistrationsCreation_block_1200_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem pqValidatorRegistrationsCreation_block_1200 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) (pqValidatorRegistrationsCreation_block_1200_stack (x0 := x0) (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) (⟨0⟩ : UInt256)) (UInt256.ofNat 3) (⟨0⟩ : UInt256)) k' C' := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1200) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 2) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 3) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  obtain ⟨_, _, r9⟩ := RD.sstore r8 hperm d8.head (by evm_ov)
  exact ⟨_, _, r9⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1200_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) (pqValidatorRegistrationsCreation_block_1200_stack (x0 := x0) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) (⟨0⟩ : UInt256)) (UInt256.ofNat 3) (⟨0⟩ : UInt256)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_1200 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1211. -/
theorem pqValidatorRegistrationsCreation_block_1211_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1247) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1247) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1211) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1247) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (j tail (UInt256.ofNat 1247) hvalid) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1211_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1247) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1247) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1211_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1211. -/
theorem pqValidatorRegistrationsCreation_block_1211_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1211) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1247) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1211_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1211_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1217_taken`. -/
def pqValidatorRegistrationsCreation_block_1217_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1217. -/
theorem pqValidatorRegistrationsCreation_block_1217_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1228) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1228) (pqValidatorRegistrationsCreation_block_1217_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1211) rfl).drop 4 1217 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 32) rfl
  have r7 := r6.gt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 1228) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (j tail (UInt256.ofNat 1228) hvalid) (by evm_ov)
  exact ⟨_, _, r10⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1217_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1228) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1228) (pqValidatorRegistrationsCreation_block_1217_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_1217_taken hstack hcond hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1217_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_1217_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1217. -/
theorem pqValidatorRegistrationsCreation_block_1217_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1262) (pqValidatorRegistrationsCreation_block_1217_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1211) rfl).drop 4 1217 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 32) rfl
  have r7 := r6.gt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 1228) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact ⟨_, _, r10⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1217_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1262) (pqValidatorRegistrationsCreation_block_1217_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_1217_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1262. -/
theorem pqValidatorRegistrationsCreation_block_1262_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (x0 + x1) (UInt256.ofNat 512)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1236) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1262) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1236) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1211) rfl).drop 14 1262 rfl
  have r1 := r0.push2 (UInt256.ofNat 512) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1236) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 1236) hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1262_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (x0 + x1) (UInt256.ofNat 512)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1236) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1262) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1236) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1262_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1262. -/
theorem pqValidatorRegistrationsCreation_block_1262_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (x0 + x1) (UInt256.ofNat 512)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1262) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1273) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1211) rfl).drop 14 1262 rfl
  have r1 := r0.push2 (UInt256.ofNat 512) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1236) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1262_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (x0 + x1) (UInt256.ofNat 512)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1262) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1273) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1262_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1273`. -/
def pqValidatorRegistrationsCreation_block_1273_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1273. -/
theorem pqValidatorRegistrationsCreation_block_1273 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1273) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1281) (pqValidatorRegistrationsCreation_block_1273_stack (R := R)) mem aw rdata σ (k + 6) (C + ((18))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1273) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1281) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (LeanXMSS.PQValidatorRegistrations.CreationBytecode.jumpdest_code tail (t := 1281) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1273_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1273) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1281) (pqValidatorRegistrationsCreation_block_1273_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1273 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1281`. -/
def pqValidatorRegistrationsCreation_block_1281_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (x0 + x1) (UInt256.ofNat 512)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1281. -/
theorem pqValidatorRegistrationsCreation_block_1281 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1281) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1281) (pqValidatorRegistrationsCreation_block_1281_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1281) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 512) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.sub d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1281) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (LeanXMSS.PQValidatorRegistrations.CreationBytecode.jumpdest_code tail (t := 1281) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1281_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1281) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1281) (pqValidatorRegistrationsCreation_block_1281_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1281 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1292`. -/
def pqValidatorRegistrationsCreation_block_1292_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1292. -/
theorem pqValidatorRegistrationsCreation_block_1292 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1292) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1326) (pqValidatorRegistrationsCreation_block_1292_stack (R := R)) mem aw rdata σ (k + 2) (C + ((4))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1292) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1292_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1292) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1326) (pqValidatorRegistrationsCreation_block_1292_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1292 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1326. -/
theorem pqValidatorRegistrationsCreation_block_1326 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1326) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RDret fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) x0) (UInt256.ofNat 1) (⟨0⟩ : UInt256)) (mem.readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.mul (UInt256.ofNat 140) x1).toNat) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1326) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 140) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mul d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRet r9 d9.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 1338. -/
theorem pqValidatorRegistrationsCreation_block_1338 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1338) R mem aw rdata σ k C)
    : RDrev fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1338) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

end pqValidatorRegistrationsCreationBlocks
