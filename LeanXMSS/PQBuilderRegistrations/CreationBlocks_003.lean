import Reasoning.Reach
import Reasoning.Initcode
import LeanXMSS.PQBuilderRegistrations.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqBuilderRegistrationsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_636`. -/
def pqBuilderRegistrationsCreation_block_636_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_636`. -/
def pqBuilderRegistrationsCreation_block_636_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 636. -/
theorem pqBuilderRegistrationsCreation_block_636 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 648) (pqBuilderRegistrationsCreation_block_636_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_636_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 636) rfl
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
theorem pqBuilderRegistrationsCreation_block_636_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 636) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 648) (pqBuilderRegistrationsCreation_block_636_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_636_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_636 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_648_taken`. -/
def pqBuilderRegistrationsCreation_block_648_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 124) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_648_taken`. -/
def pqBuilderRegistrationsCreation_block_648_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 280) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 648. -/
theorem pqBuilderRegistrationsCreation_block_648_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 679) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 648) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (pqBuilderRegistrationsCreation_block_648_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_648_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 648) rfl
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
  have r9 := r8.push1 (UInt256.ofNat 124) d8.head (by evm_ov)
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
  have r15 := r14.push2 (UInt256.ofNat 679) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (j tail (UInt256.ofNat 679) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_648_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 679) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 648) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (pqBuilderRegistrationsCreation_block_648_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_648_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_648_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_648_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_648_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 124) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_648_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_648_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 280) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 648. -/
theorem pqBuilderRegistrationsCreation_block_648_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 648) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 671) (pqBuilderRegistrationsCreation_block_648_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_648_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 648) rfl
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
  have r9 := r8.push1 (UInt256.ofNat 124) d8.head (by evm_ov)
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
  have r15 := r14.push2 (UInt256.ofNat 679) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_648_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 648) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 671) (pqBuilderRegistrationsCreation_block_648_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_648_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_648_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 671. -/
theorem pqBuilderRegistrationsCreation_block_671_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 667) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 671) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 667) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 648) rfl).drop 16 671 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 667) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 667) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_671_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 667) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 671) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 667) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_671_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 671. -/
theorem pqBuilderRegistrationsCreation_block_671_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 671) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 648) rfl).drop 16 671 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 667) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_671_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 671) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_671_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 679. -/
theorem pqBuilderRegistrationsCreation_block_679_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 654) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 654) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 648) rfl).drop 21 679 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 16) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 654) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 654) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_679_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 654) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 654) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_679_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 679. -/
theorem pqBuilderRegistrationsCreation_block_679_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 648) rfl).drop 21 679 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 16) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 654) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_679_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 679) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_679_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_687`. -/
def pqBuilderRegistrationsCreation_block_687_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_687`. -/
def pqBuilderRegistrationsCreation_block_687_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 687. -/
theorem pqBuilderRegistrationsCreation_block_687 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 699) (pqBuilderRegistrationsCreation_block_687_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_687_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 648) rfl).drop 26 687 rfl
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
theorem pqBuilderRegistrationsCreation_block_687_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 687) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 699) (pqBuilderRegistrationsCreation_block_687_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_687_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_687 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_699`. -/
def pqBuilderRegistrationsCreation_block_699_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_699`. -/
def pqBuilderRegistrationsCreation_block_699_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 699. -/
theorem pqBuilderRegistrationsCreation_block_699 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 699) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 712) (pqBuilderRegistrationsCreation_block_699_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_699_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 699) rfl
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
theorem pqBuilderRegistrationsCreation_block_699_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 699) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 712) (pqBuilderRegistrationsCreation_block_699_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_699_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_699 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_712`. -/
def pqBuilderRegistrationsCreation_block_712_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_712`. -/
def pqBuilderRegistrationsCreation_block_712_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 712. -/
theorem pqBuilderRegistrationsCreation_block_712 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 724) (pqBuilderRegistrationsCreation_block_712_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_712_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 712) rfl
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
theorem pqBuilderRegistrationsCreation_block_712_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 712) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 724) (pqBuilderRegistrationsCreation_block_712_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_712_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_712 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_724_taken`. -/
def pqBuilderRegistrationsCreation_block_724_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 142) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_724_taken`. -/
def pqBuilderRegistrationsCreation_block_724_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 298) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 724. -/
theorem pqBuilderRegistrationsCreation_block_724_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 755) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 724) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (pqBuilderRegistrationsCreation_block_724_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_724_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 724) rfl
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
  have r9 := r8.push1 (UInt256.ofNat 142) d8.head (by evm_ov)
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
  have r15 := r14.push2 (UInt256.ofNat 755) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (j tail (UInt256.ofNat 755) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_724_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 755) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 724) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (pqBuilderRegistrationsCreation_block_724_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_724_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_724_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_724_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_724_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 142) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_724_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_724_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 298) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 724. -/
theorem pqBuilderRegistrationsCreation_block_724_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 724) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 747) (pqBuilderRegistrationsCreation_block_724_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_724_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 298) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 724) rfl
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
  have r9 := r8.push1 (UInt256.ofNat 142) d8.head (by evm_ov)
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
  have r15 := r14.push2 (UInt256.ofNat 755) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_724_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 724) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 747) (pqBuilderRegistrationsCreation_block_724_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_724_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_724_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 747. -/
theorem pqBuilderRegistrationsCreation_block_747_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 743) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 747) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 743) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 724) rfl).drop 16 747 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 8) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 743) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 743) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_747_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 743) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 747) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 743) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_747_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 747. -/
theorem pqBuilderRegistrationsCreation_block_747_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 747) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 724) rfl).drop 16 747 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 8) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 743) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_747_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 8) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 747) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_747_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 755. -/
theorem pqBuilderRegistrationsCreation_block_755_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 730) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 730) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 724) rfl).drop 21 755 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 4) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 730) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 730) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_755_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 730) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 730) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_755_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 755. -/
theorem pqBuilderRegistrationsCreation_block_755_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 763) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 724) rfl).drop 21 755 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 4) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 730) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_755_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 4) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 755) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 763) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_755_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_763`. -/
def pqBuilderRegistrationsCreation_block_763_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_763`. -/
def pqBuilderRegistrationsCreation_block_763_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 763. -/
theorem pqBuilderRegistrationsCreation_block_763 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 763) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 775) (pqBuilderRegistrationsCreation_block_763_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_763_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 724) rfl).drop 26 763 rfl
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
theorem pqBuilderRegistrationsCreation_block_763_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 763) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 775) (pqBuilderRegistrationsCreation_block_763_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_763_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_763 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_775`. -/
def pqBuilderRegistrationsCreation_block_775_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_775`. -/
def pqBuilderRegistrationsCreation_block_775_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 775. -/
theorem pqBuilderRegistrationsCreation_block_775 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 775) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 788) (pqBuilderRegistrationsCreation_block_775_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_775_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 775) rfl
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
theorem pqBuilderRegistrationsCreation_block_775_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 775) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 788) (pqBuilderRegistrationsCreation_block_775_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_775_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_775 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_788`. -/
def pqBuilderRegistrationsCreation_block_788_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_788`. -/
def pqBuilderRegistrationsCreation_block_788_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 788. -/
theorem pqBuilderRegistrationsCreation_block_788 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 788) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 800) (pqBuilderRegistrationsCreation_block_788_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_788_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 788) rfl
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
theorem pqBuilderRegistrationsCreation_block_788_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 788) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 800) (pqBuilderRegistrationsCreation_block_788_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_788_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_788 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_800_taken`. -/
def pqBuilderRegistrationsCreation_block_800_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 160) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_800_taken`. -/
def pqBuilderRegistrationsCreation_block_800_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 316) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 800. -/
theorem pqBuilderRegistrationsCreation_block_800_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 831) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 800) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (pqBuilderRegistrationsCreation_block_800_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_800_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 800) rfl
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
  have r9 := r8.push1 (UInt256.ofNat 160) d8.head (by evm_ov)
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
  have r15 := r14.push2 (UInt256.ofNat 831) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (j tail (UInt256.ofNat 831) hvalid) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_800_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 831) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 800) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (pqBuilderRegistrationsCreation_block_800_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_800_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_800_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

end pqBuilderRegistrationsCreationBlocks
