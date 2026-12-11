import Reasoning.Reach
import Reasoning.Initcode
import LeanXMSS.PQBuilderRegistrations.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqBuilderRegistrationsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_800_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_800_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 160) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_800_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_800_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 316) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 800. -/
theorem pqBuilderRegistrationsCreation_block_800_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 800) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 823) (pqBuilderRegistrationsCreation_block_800_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_800_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)))) := by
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
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_800_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 800) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 823) (pqBuilderRegistrationsCreation_block_800_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_800_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_800_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 823. -/
theorem pqBuilderRegistrationsCreation_block_823_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 819) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 823) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 819) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 800) rfl).drop 16 823 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 819) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 819) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_823_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 819) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 823) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 819) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_823_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 823. -/
theorem pqBuilderRegistrationsCreation_block_823_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 823) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 800) rfl).drop 16 823 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 819) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_823_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 823) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_823_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 831. -/
theorem pqBuilderRegistrationsCreation_block_831_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 806) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 806) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 800) rfl).drop 21 831 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 806) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 806) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_831_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 806) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 806) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_831_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 831. -/
theorem pqBuilderRegistrationsCreation_block_831_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 839) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 800) rfl).drop 21 831 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 806) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_831_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 831) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 839) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_831_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_839`. -/
def pqBuilderRegistrationsCreation_block_839_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_839`. -/
def pqBuilderRegistrationsCreation_block_839_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 839. -/
theorem pqBuilderRegistrationsCreation_block_839 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 839) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 851) (pqBuilderRegistrationsCreation_block_839_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_839_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 800) rfl).drop 26 839 rfl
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
theorem pqBuilderRegistrationsCreation_block_839_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 839) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 851) (pqBuilderRegistrationsCreation_block_839_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_839_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_839 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_851`. -/
def pqBuilderRegistrationsCreation_block_851_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_851`. -/
def pqBuilderRegistrationsCreation_block_851_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 851. -/
theorem pqBuilderRegistrationsCreation_block_851 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 851) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 864) (pqBuilderRegistrationsCreation_block_851_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_851_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 851) rfl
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
theorem pqBuilderRegistrationsCreation_block_851_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 851) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 864) (pqBuilderRegistrationsCreation_block_851_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_851_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_851 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_864`. -/
def pqBuilderRegistrationsCreation_block_864_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_864`. -/
def pqBuilderRegistrationsCreation_block_864_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 864. -/
theorem pqBuilderRegistrationsCreation_block_864 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 864) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 876) (pqBuilderRegistrationsCreation_block_864_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_864_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 864) rfl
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
theorem pqBuilderRegistrationsCreation_block_864_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 864) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 876) (pqBuilderRegistrationsCreation_block_864_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqBuilderRegistrationsCreation_block_864_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_864 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_876_taken`. -/
def pqBuilderRegistrationsCreation_block_876_taken_stack {x1 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x1) :: ((UInt256.ofNat 72) + x4) :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_876_taken`. -/
def pqBuilderRegistrationsCreation_block_876_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 334) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 876. -/
theorem pqBuilderRegistrationsCreation_block_876_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 523) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 876) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 523) (pqBuilderRegistrationsCreation_block_876_taken_stack (x1 := x1) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_876_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((60) + (memExpansionCost aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 876) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 334) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 72) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 72) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.xor d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 523) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (j tail (UInt256.ofNat 523) hvalid) (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_876_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 523) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 876) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 523) (pqBuilderRegistrationsCreation_block_876_taken_stack (x1 := x1) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_876_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_876_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_876_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_876_fallthrough_stack {x1 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x1) :: ((UInt256.ofNat 72) + x4) :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_876_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_876_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 334) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 876. -/
theorem pqBuilderRegistrationsCreation_block_876_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 876) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (pqBuilderRegistrationsCreation_block_876_fallthrough_stack (x1 := x1) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_876_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((60) + (memExpansionCost aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 876) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 334) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 72) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 72) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.xor d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 523) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_876_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 876) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (pqBuilderRegistrationsCreation_block_876_fallthrough_stack (x1 := x1) (x4 := x4) (R := R)) (pqBuilderRegistrationsCreation_block_876_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_876_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_902`. -/
def pqBuilderRegistrationsCreation_block_902_stack {mem : ByteArray} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1) :: x3 :: (keccakWord (UInt256.ofNat 240) (UInt256.ofNat 1336) mem) :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_902`. -/
def pqBuilderRegistrationsCreation_block_902_memory {mem : ByteArray} {x4 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.ofNat 8589934592) x4).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 902. -/
theorem pqBuilderRegistrationsCreation_block_902 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 923) (pqBuilderRegistrationsCreation_block_902_stack (mem := mem) (x3 := x3) (R := R)) (pqBuilderRegistrationsCreation_block_902_memory (mem := mem) (x4 := x4)) (M (M aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((29) + (memExpansionCost aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) + (30 + 6 * (((UInt256.ofNat 1336).toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 876) rfl).drop 19 902 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1336) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push1 (UInt256.ofNat 240) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genKeccak256 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 8589934592) (width := 5) (op := .PUSH5) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 5) rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_902_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 923) (pqBuilderRegistrationsCreation_block_902_stack (mem := mem) (x3 := x3) (R := R)) (pqBuilderRegistrationsCreation_block_902_memory (mem := mem) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_902 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_923_taken`. -/
def pqBuilderRegistrationsCreation_block_923_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: (UInt256.shiftRight x1 (UInt256.ofNat 1)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (ee.calldata.write ((UInt256.ofNat 1384) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)) :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_923_taken`. -/
def pqBuilderRegistrationsCreation_block_923_taken_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (ee.calldata.write ((UInt256.ofNat 1384) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)

/-- Automatically generated RD summary for bytecode block at pc 923. -/
theorem pqBuilderRegistrationsCreation_block_923_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 878) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 923) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (pqBuilderRegistrationsCreation_block_923_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqBuilderRegistrationsCreation_block_923_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 45) (C + ((137) + (memExpansionCost aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 923) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 192) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 224) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 18) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mul d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 40) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.xor d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 58) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.xor d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 18) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (UInt256.ofNat 1384) d29.head (by evm_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 18) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.swap2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genCalldatacopy r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 76) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.push0 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genKeccak256 r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 1) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 33) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.xor d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 878) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.jumpiT d44.head hcond (j tail (UInt256.ofNat 878) hvalid) (by evm_ov)
  exact RD.normalizeCounters r45 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_923_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 878) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 923) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (pqBuilderRegistrationsCreation_block_923_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqBuilderRegistrationsCreation_block_923_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_923_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_923_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_923_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: (UInt256.shiftRight x1 (UInt256.ofNat 1)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (ee.calldata.write ((UInt256.ofNat 1384) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)) :: R)

/-- Final memory for bytecode block summary `pqBuilderRegistrationsCreation_block_923_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_923_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (ee.calldata.write ((UInt256.ofNat 1384) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)

/-- Automatically generated RD summary for bytecode block at pc 923. -/
theorem pqBuilderRegistrationsCreation_block_923_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 923) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 985) (pqBuilderRegistrationsCreation_block_923_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqBuilderRegistrationsCreation_block_923_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 45) (C + ((137) + (memExpansionCost aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 923) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 192) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 224) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 18) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mul d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 40) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.xor d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 58) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.xor d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 18) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (UInt256.ofNat 1384) d29.head (by evm_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 18) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.swap2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genCalldatacopy r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 76) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.push0 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genKeccak256 r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 1) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 33) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.xor d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 878) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.jumpiNT d44.head hcond (by evm_ov)
  exact RD.normalizeCounters r45 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_923_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 923) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 985) (pqBuilderRegistrationsCreation_block_923_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqBuilderRegistrationsCreation_block_923_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_923_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_985_taken`. -/
def pqBuilderRegistrationsCreation_block_985_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 985. -/
theorem pqBuilderRegistrationsCreation_block_985_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1271) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 985) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1271) (pqBuilderRegistrationsCreation_block_985_taken_stack (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 923) rfl).drop 45 985 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 48) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.xor d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 112) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 1271) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (j tail (UInt256.ofNat 1271) hvalid) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_985_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1271) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 985) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1271) (pqBuilderRegistrationsCreation_block_985_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_985_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_985_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_985_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 985. -/
theorem pqBuilderRegistrationsCreation_block_985_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 985) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 998) (pqBuilderRegistrationsCreation_block_985_fallthrough_stack (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 923) rfl).drop 45 985 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 48) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.xor d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 112) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 1271) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_985_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 985) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 998) (pqBuilderRegistrationsCreation_block_985_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_985_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 998. -/
theorem pqBuilderRegistrationsCreation_block_998 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 998) R mem aw rdata σ k C)
    : RDret fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))) ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 4) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))) (UInt256.ofNat ee.source.val)) ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 4) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))))) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))) ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 4) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))))) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 32).toNat 32))) ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 4) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))))))) (UInt256.shiftLeft (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 64).toNat 32)) (UInt256.ofNat 96)) (UInt256.ofNat 96))) (UInt256.ofNat 3) ((UInt256.ofNat 1) + ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))) ByteArray.empty := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 923) rfl).drop 54 998 rfl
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
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 3) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  obtain ⟨_, _, r8⟩ := RD.sload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 4) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.mul d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 4) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.caller d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨_, _, r16⟩ := RD.sstore r15 hperm d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 1) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.calldataload d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨_, _, r22⟩ := RD.sstore r21 hperm d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 1) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 32) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.calldataload d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  obtain ⟨_, _, r28⟩ := RD.sstore r27 hperm d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 1) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.add d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 64) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.calldataload d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 96) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.shr d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 96) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.shl d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap1 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  obtain ⟨_, _, r38⟩ := RD.sstore r37 hperm d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.caller d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push1 (UInt256.ofNat 96) d39.head (by evm_ov)
  have d40 := d39.next 2 rfl
  have r41 := r40.shl d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push0 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMstore r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 84) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.push0 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push1 (UInt256.ofNat 20) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := RD.genCalldatacopy r46 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 104) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.push0 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genLog0 r49 d49.head hperm (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 1) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.add d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push1 (UInt256.ofNat 3) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  obtain ⟨_, _, r54⟩ := RD.sstore r53 hperm d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  exact r54.stop d54.head (by evm_ov)

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_1072_taken`. -/
def pqBuilderRegistrationsCreation_block_1072_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1072. -/
theorem pqBuilderRegistrationsCreation_block_1072_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1050) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1072) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1050) (pqBuilderRegistrationsCreation_block_1072_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 1072) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 3) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 2) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1024) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.gt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1050) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (j tail (UInt256.ofNat 1050) hvalid) (by evm_ov)
  exact ⟨_, _, r13⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_1072_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1050) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1072) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1050) (pqBuilderRegistrationsCreation_block_1072_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqBuilderRegistrationsCreation_block_1072_taken hstack hcond hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_1072_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_1072_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1072. -/
theorem pqBuilderRegistrationsCreation_block_1072_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1072) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1091) (pqBuilderRegistrationsCreation_block_1072_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 1072) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 3) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 2) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1024) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.gt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1050) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond (by evm_ov)
  exact ⟨_, _, r13⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_1072_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1072) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1091) (pqBuilderRegistrationsCreation_block_1072_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqBuilderRegistrationsCreation_block_1072_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_1091`. -/
def pqBuilderRegistrationsCreation_block_1091_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1024) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1091. -/
theorem pqBuilderRegistrationsCreation_block_1091 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1091) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1095) (pqBuilderRegistrationsCreation_block_1091_stack (R := R)) mem aw rdata σ (k + 2) (C + ((5))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 1072) rfl).drop 13 1091 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1024) d1.head (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_1091_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1091) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1095) (pqBuilderRegistrationsCreation_block_1091_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_1091 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_1095`. -/
def pqBuilderRegistrationsCreation_block_1095_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1095. -/
theorem pqBuilderRegistrationsCreation_block_1095 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1095) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1097) (pqBuilderRegistrationsCreation_block_1095_stack (R := R)) mem aw rdata σ (k + 2) (C + ((3))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 1095) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_1095_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1095) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1097) (pqBuilderRegistrationsCreation_block_1095_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_1095 hstack h)
  exact ⟨_, k', C', h'⟩

end pqBuilderRegistrationsCreationBlocks
