import Reasoning.Reach
import LeanXMSS.PQValidatorRegistrations.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqValidatorRegistrationsBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_605_taken`. -/
def pqValidatorRegistrations_block_605_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 160) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_605_taken`. -/
def pqValidatorRegistrations_block_605_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 280) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 605. -/
theorem pqValidatorRegistrations_block_605_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (pqValidatorRegistrations_block_605_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_605_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 605) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 280) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 160) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 16) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 681) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 681) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_605_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (pqValidatorRegistrations_block_605_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_605_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_605_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_605_fallthrough`. -/
def pqValidatorRegistrations_block_605_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 160) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_605_fallthrough`. -/
def pqValidatorRegistrations_block_605_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 280) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 605. -/
theorem pqValidatorRegistrations_block_605_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 628) (pqValidatorRegistrations_block_605_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_605_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 605) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 280) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 160) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 16) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 681) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_605_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 628) (pqValidatorRegistrations_block_605_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_605_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_605_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 628. -/
theorem pqValidatorRegistrations_block_628_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 669) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 605) rfl).drop 16 628 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 669) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 669) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_628_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 669) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_628_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 628. -/
theorem pqValidatorRegistrations_block_628_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 605) rfl).drop 16 628 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 669) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_628_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_628_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 636. -/
theorem pqValidatorRegistrations_block_636_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 656) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 605) rfl).drop 21 636 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 16) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 656) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 656) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_636_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 656) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_636_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 636. -/
theorem pqValidatorRegistrations_block_636_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 644) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 605) rfl).drop 21 636 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 16) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 656) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_636_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 644) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_636_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_644`. -/
def pqValidatorRegistrations_block_644_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_644`. -/
def pqValidatorRegistrations_block_644_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 644. -/
theorem pqValidatorRegistrations_block_644 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 644) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 656) (pqValidatorRegistrations_block_644_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_644_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 605) rfl).drop 26 644 rfl
  have r1 := r0.push1 (UInt256.ofNat 200) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 195) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore8 r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 58) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 160) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_644_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 644) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 656) (pqValidatorRegistrations_block_644_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_644_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_644 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_656`. -/
def pqValidatorRegistrations_block_656_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_656`. -/
def pqValidatorRegistrations_block_656_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 656. -/
theorem pqValidatorRegistrations_block_656 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 656) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 669) (pqValidatorRegistrations_block_656_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_656_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 656) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 120) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 115) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 80) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_656_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 656) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 669) (pqValidatorRegistrations_block_656_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_656_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_656 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_669`. -/
def pqValidatorRegistrations_block_669_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_669`. -/
def pqValidatorRegistrations_block_669_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 669. -/
theorem pqValidatorRegistrations_block_669 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 669) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (pqValidatorRegistrations_block_669_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_669_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 669) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 40) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_669_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 669) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (pqValidatorRegistrations_block_669_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_669_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_669 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_681_taken`. -/
def pqValidatorRegistrations_block_681_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 178) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_681_taken`. -/
def pqValidatorRegistrations_block_681_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 298) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 681. -/
theorem pqValidatorRegistrations_block_681_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (pqValidatorRegistrations_block_681_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_681_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 681) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 298) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 178) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 4) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 757) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 757) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_681_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (pqValidatorRegistrations_block_681_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_681_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_681_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_681_fallthrough`. -/
def pqValidatorRegistrations_block_681_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 178) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_681_fallthrough`. -/
def pqValidatorRegistrations_block_681_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 298) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 681. -/
theorem pqValidatorRegistrations_block_681_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 704) (pqValidatorRegistrations_block_681_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_681_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 681) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 298) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 178) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 4) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 757) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_681_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 681) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 704) (pqValidatorRegistrations_block_681_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_681_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_681_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 704. -/
theorem pqValidatorRegistrations_block_704_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 704) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 745) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 681) rfl).drop 16 704 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 8) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 745) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 745) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_704_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 704) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 745) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_704_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 704. -/
theorem pqValidatorRegistrations_block_704_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 704) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 681) rfl).drop 16 704 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 8) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 745) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_704_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 704) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_704_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 712. -/
theorem pqValidatorRegistrations_block_712_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 732) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 681) rfl).drop 21 712 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 4) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 732) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 732) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_712_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 732) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_712_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 712. -/
theorem pqValidatorRegistrations_block_712_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 720) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 681) rfl).drop 21 712 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 4) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 732) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_712_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 720) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_712_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_720`. -/
def pqValidatorRegistrations_block_720_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_720`. -/
def pqValidatorRegistrations_block_720_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 720. -/
theorem pqValidatorRegistrations_block_720 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 720) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 732) (pqValidatorRegistrations_block_720_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_720_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 681) rfl).drop 26 720 rfl
  have r1 := r0.push1 (UInt256.ofNat 200) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 195) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore8 r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 58) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 160) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_720_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 720) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 732) (pqValidatorRegistrations_block_720_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_720_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_720 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_732`. -/
def pqValidatorRegistrations_block_732_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_732`. -/
def pqValidatorRegistrations_block_732_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 732. -/
theorem pqValidatorRegistrations_block_732 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 732) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 745) (pqValidatorRegistrations_block_732_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_732_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 732) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 120) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 115) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 80) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_732_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 732) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 745) (pqValidatorRegistrations_block_732_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_732_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_732 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_745`. -/
def pqValidatorRegistrations_block_745_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_745`. -/
def pqValidatorRegistrations_block_745_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 745. -/
theorem pqValidatorRegistrations_block_745 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 745) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (pqValidatorRegistrations_block_745_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_745_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 745) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 40) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_745_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 745) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (pqValidatorRegistrations_block_745_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrations_block_745_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_745 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_757_taken`. -/
def pqValidatorRegistrations_block_757_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 196) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_757_taken`. -/
def pqValidatorRegistrations_block_757_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 316) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 757. -/
theorem pqValidatorRegistrations_block_757_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 833) (pqValidatorRegistrations_block_757_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_757_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 757) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 316) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 196) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 833) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 833) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_757_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 833) (pqValidatorRegistrations_block_757_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_757_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_757_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_757_fallthrough`. -/
def pqValidatorRegistrations_block_757_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 196) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrations_block_757_fallthrough`. -/
def pqValidatorRegistrations_block_757_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 316) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 757. -/
theorem pqValidatorRegistrations_block_757_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 780) (pqValidatorRegistrations_block_757_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_757_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 757) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 316) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 196) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 833) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_757_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 757) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 780) (pqValidatorRegistrations_block_757_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrations_block_757_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_757_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end pqValidatorRegistrationsBlocks
