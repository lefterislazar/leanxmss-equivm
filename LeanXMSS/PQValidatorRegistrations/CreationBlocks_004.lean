import Reasoning.Reach
import Reasoning.Initcode
import LeanXMSS.PQValidatorRegistrations.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqValidatorRegistrationsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_802_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_802_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 196) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_802_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_802_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 316) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 802. -/
theorem pqValidatorRegistrationsCreation_block_802_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 802) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 825) (pqValidatorRegistrationsCreation_block_802_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrationsCreation_block_802_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 316) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 802) rfl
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
theorem pqValidatorRegistrationsCreation_block_802_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x3) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 802) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 825) (pqValidatorRegistrationsCreation_block_802_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (pqValidatorRegistrationsCreation_block_802_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_802_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 825. -/
theorem pqValidatorRegistrationsCreation_block_825_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 821) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 825) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 821) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 802) rfl).drop 16 825 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 821) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 821) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_825_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 821) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 825) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 821) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_825_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 825. -/
theorem pqValidatorRegistrationsCreation_block_825_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 825) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 833) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 802) rfl).drop 16 825 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 821) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_825_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 2) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 825) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 833) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_825_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 833. -/
theorem pqValidatorRegistrationsCreation_block_833_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 808) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 833) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 808) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 802) rfl).drop 21 833 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 808) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 808) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_833_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 808) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 833) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 808) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_833_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 833. -/
theorem pqValidatorRegistrationsCreation_block_833_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 833) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 841) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 802) rfl).drop 21 833 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 808) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_833_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 1) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 833) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 841) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_833_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_841`. -/
def pqValidatorRegistrationsCreation_block_841_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_841`. -/
def pqValidatorRegistrationsCreation_block_841_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 841. -/
theorem pqValidatorRegistrationsCreation_block_841 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 841) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 853) (pqValidatorRegistrationsCreation_block_841_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_841_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 802) rfl).drop 26 841 rfl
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
theorem pqValidatorRegistrationsCreation_block_841_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 841) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 853) (pqValidatorRegistrationsCreation_block_841_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_841_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_841 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_853`. -/
def pqValidatorRegistrationsCreation_block_853_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_853`. -/
def pqValidatorRegistrationsCreation_block_853_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 853. -/
theorem pqValidatorRegistrationsCreation_block_853 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 853) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 866) (pqValidatorRegistrationsCreation_block_853_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_853_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 853) rfl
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
theorem pqValidatorRegistrationsCreation_block_853_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 853) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 866) (pqValidatorRegistrationsCreation_block_853_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_853_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_853 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_866`. -/
def pqValidatorRegistrationsCreation_block_866_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_866`. -/
def pqValidatorRegistrationsCreation_block_866_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 866. -/
theorem pqValidatorRegistrationsCreation_block_866 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 866) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (pqValidatorRegistrationsCreation_block_866_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_866_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 866) rfl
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
theorem pqValidatorRegistrationsCreation_block_866_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 866) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (pqValidatorRegistrationsCreation_block_866_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_866_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_866 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_878_taken`. -/
def pqValidatorRegistrationsCreation_block_878_taken_stack {x1 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x1) :: ((UInt256.ofNat 72) + x4) :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_878_taken`. -/
def pqValidatorRegistrationsCreation_block_878_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 334) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 878. -/
theorem pqValidatorRegistrationsCreation_block_878_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 525) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 525) (pqValidatorRegistrationsCreation_block_878_taken_stack (x1 := x1) (x4 := x4) (R := R)) (pqValidatorRegistrationsCreation_block_878_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((60) + (memExpansionCost aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 878) rfl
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
  have r18 := r17.push2 (UInt256.ofNat 525) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (j tail (UInt256.ofNat 525) hvalid) (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_878_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 525) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 525) (pqValidatorRegistrationsCreation_block_878_taken_stack (x1 := x1) (x4 := x4) (R := R)) (pqValidatorRegistrationsCreation_block_878_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_878_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_878_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_878_fallthrough_stack {x1 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x1) :: ((UInt256.ofNat 72) + x4) :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_878_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_878_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 334) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 878. -/
theorem pqValidatorRegistrationsCreation_block_878_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 904) (pqValidatorRegistrationsCreation_block_878_fallthrough_stack (x1 := x1) (x4 := x4) (R := R)) (pqValidatorRegistrationsCreation_block_878_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((60) + (memExpansionCost aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 878) rfl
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
  have r18 := r17.push2 (UInt256.ofNat 525) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_878_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 878) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 904) (pqValidatorRegistrationsCreation_block_878_fallthrough_stack (x1 := x1) (x4 := x4) (R := R)) (pqValidatorRegistrationsCreation_block_878_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_878_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_904`. -/
def pqValidatorRegistrationsCreation_block_904_stack {mem : ByteArray} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1) :: x3 :: (keccakWord (UInt256.ofNat 240) (UInt256.ofNat 1336) mem) :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_904`. -/
def pqValidatorRegistrationsCreation_block_904_memory {mem : ByteArray} {x4 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.ofNat 8589934592) x4).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 904. -/
theorem pqValidatorRegistrationsCreation_block_904 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 904) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 925) (pqValidatorRegistrationsCreation_block_904_stack (mem := mem) (x3 := x3) (R := R)) (pqValidatorRegistrationsCreation_block_904_memory (mem := mem) (x4 := x4)) (M (M aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((29) + (memExpansionCost aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) + (30 + 6 * (((UInt256.ofNat 1336).toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 878) rfl).drop 19 904 rfl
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
theorem pqValidatorRegistrationsCreation_block_904_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 904) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 925) (pqValidatorRegistrationsCreation_block_904_stack (mem := mem) (x3 := x3) (R := R)) (pqValidatorRegistrationsCreation_block_904_memory (mem := mem) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_904 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_925_taken`. -/
def pqValidatorRegistrationsCreation_block_925_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: (UInt256.shiftRight x1 (UInt256.ofNat 1)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (ee.calldata.write ((UInt256.ofNat 1420) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)) :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_925_taken`. -/
def pqValidatorRegistrationsCreation_block_925_taken_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (ee.calldata.write ((UInt256.ofNat 1420) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)

/-- Automatically generated RD summary for bytecode block at pc 925. -/
theorem pqValidatorRegistrationsCreation_block_925_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 880) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 925) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 880) (pqValidatorRegistrationsCreation_block_925_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_925_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 45) (C + ((137) + (memExpansionCost aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 925) rfl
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
  have r30 := r29.push2 (UInt256.ofNat 1420) d29.head (by evm_ov)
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
  have r44 := r43.push2 (UInt256.ofNat 880) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.jumpiT d44.head hcond (j tail (UInt256.ofNat 880) hvalid) (by evm_ov)
  exact RD.normalizeCounters r45 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_925_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 880) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 925) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 880) (pqValidatorRegistrationsCreation_block_925_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_925_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_925_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_925_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_925_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: (UInt256.shiftRight x1 (UInt256.ofNat 1)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (ee.calldata.write ((UInt256.ofNat 1420) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)) :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_925_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_925_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (ee.calldata.write ((UInt256.ofNat 1420) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)

/-- Automatically generated RD summary for bytecode block at pc 925. -/
theorem pqValidatorRegistrationsCreation_block_925_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 925) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 987) (pqValidatorRegistrationsCreation_block_925_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_925_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 45) (C + ((137) + (memExpansionCost aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 925) rfl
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
  have r30 := r29.push2 (UInt256.ofNat 1420) d29.head (by evm_ov)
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
  have r44 := r43.push2 (UInt256.ofNat 880) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.jumpiNT d44.head hcond (by evm_ov)
  exact RD.normalizeCounters r45 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_925_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 925) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 987) (pqValidatorRegistrationsCreation_block_925_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_925_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_925_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_987_taken`. -/
def pqValidatorRegistrationsCreation_block_987_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 987. -/
theorem pqValidatorRegistrationsCreation_block_987_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 987) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_987_taken_stack (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 925) rfl).drop 45 987 rfl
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
  have r8 := r7.push2 (UInt256.ofNat 1293) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (j tail (UInt256.ofNat 1293) hvalid) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_987_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 987) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_987_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_987_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_987_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_987_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 987. -/
theorem pqValidatorRegistrationsCreation_block_987_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 987) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1000) (pqValidatorRegistrationsCreation_block_987_fallthrough_stack (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 925) rfl).drop 45 987 rfl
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
  have r8 := r7.push2 (UInt256.ofNat 1293) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_987_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)) x2) (UInt256.ofNat 112)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 987) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1000) (pqValidatorRegistrationsCreation_block_987_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_987_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1000. -/
theorem pqValidatorRegistrationsCreation_block_1000 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1000) R mem aw rdata σ k C)
    : RDret fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))) ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))) (UInt256.ofNat ee.source.val)) ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))))) (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))) ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))))) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 32).toNat 32))) ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))))))) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 64).toNat 32))) ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 1) + ((UInt256.ofNat 4) + (UInt256.mul (UInt256.ofNat 5) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))))))) (UInt256.shiftLeft (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 96).toNat 32)) (UInt256.ofNat 64)) (UInt256.ofNat 64))) (UInt256.ofNat 3) ((UInt256.ofNat 1) + ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat 1) + (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))))) ByteArray.empty := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 925) rfl).drop 54 1000 rfl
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
  have r10 := r9.push1 (UInt256.ofNat 5) d9.head (by evm_ov)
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
  have r33 := r32.dup2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  obtain ⟨_, _, r34⟩ := RD.sstore r33 hperm d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 1) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 96) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.calldataload d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 64) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.shr d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 64) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.shl d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  obtain ⟨_, _, r44⟩ := RD.sstore r43 hperm d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.caller d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push1 (UInt256.ofNat 96) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := r46.shl d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push0 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 120) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.push0 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 20) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := RD.genCalldatacopy r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push1 (UInt256.ofNat 140) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.push0 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := RD.genLog0 r55 d55.head hperm (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 1) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.add d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 3) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  obtain ⟨_, _, r60⟩ := RD.sstore r59 hperm d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  exact r60.stop d60.head (by evm_ov)

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1082_taken`. -/
def pqValidatorRegistrationsCreation_block_1082_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1082. -/
theorem pqValidatorRegistrationsCreation_block_1082_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1060) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1082) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1060) (pqValidatorRegistrationsCreation_block_1082_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1082) rfl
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
  have r12 := r11.push2 (UInt256.ofNat 1060) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (j tail (UInt256.ofNat 1060) hvalid) (by evm_ov)
  exact ⟨_, _, r13⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1082_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1060) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1082) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1060) (pqValidatorRegistrationsCreation_block_1082_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_1082_taken hstack hcond hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1082_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_1082_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1082. -/
theorem pqValidatorRegistrationsCreation_block_1082_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1082) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1101) (pqValidatorRegistrationsCreation_block_1082_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1082) rfl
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
  have r12 := r11.push2 (UInt256.ofNat 1060) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond (by evm_ov)
  exact ⟨_, _, r13⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1082_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1082) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1101) (pqValidatorRegistrationsCreation_block_1082_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_1082_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1101`. -/
def pqValidatorRegistrationsCreation_block_1101_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1024) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1101. -/
theorem pqValidatorRegistrationsCreation_block_1101 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1101) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1105) (pqValidatorRegistrationsCreation_block_1101_stack (R := R)) mem aw rdata σ (k + 2) (C + ((5))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1082) rfl).drop 13 1101 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1024) d1.head (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1101_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1101) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1105) (pqValidatorRegistrationsCreation_block_1101_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1101 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_1105`. -/
def pqValidatorRegistrationsCreation_block_1105_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1105. -/
theorem pqValidatorRegistrationsCreation_block_1105 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1105) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1107) (pqValidatorRegistrationsCreation_block_1105_stack (R := R)) mem aw rdata σ (k + 2) (C + ((3))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 1105) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_1105_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1105) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1107) (pqValidatorRegistrationsCreation_block_1105_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_1105 hstack h)
  exact ⟨_, k', C', h'⟩

end pqValidatorRegistrationsCreationBlocks
