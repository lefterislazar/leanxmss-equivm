import Reasoning.Reach
import Reasoning.Initcode
import LeanXMSS.PQValidatorRegistrations.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqValidatorRegistrationsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem pqValidatorRegistrationsCreation_block_0 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RDret fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934)) (((LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail).write (UInt256.ofNat 45).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1297).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1297).toNat) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1297) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 45) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genCodecopy r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRet r9 d9.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 45. -/
theorem pqValidatorRegistrationsCreation_block_45_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1037) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1037) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 10 45 rfl
  have r1 := r0.caller d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542974) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1037) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 1037) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_45_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1037) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1037) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_45_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 45. -/
theorem pqValidatorRegistrationsCreation_block_45_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 10 45 rfl
  have r1 := r0.caller d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542974) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1037) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_45_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_45_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_72_taken`. -/
def pqValidatorRegistrationsCreation_block_72_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 72. -/
theorem pqValidatorRegistrationsCreation_block_72_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_72_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 15 72 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.eq d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1293) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 1293) hvalid) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_72_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_72_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_72_taken hstack hcond hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_72_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_72_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 72. -/
theorem pqValidatorRegistrationsCreation_block_72_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (pqValidatorRegistrationsCreation_block_72_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 15 72 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 32) rfl
  have r5 := r4.eq d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1293) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_72_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (pqValidatorRegistrationsCreation_block_72_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_72_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 113. -/
theorem pqValidatorRegistrationsCreation_block_113_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 179) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 179) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 22 113 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 179) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 179) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_113_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 179) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 179) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_113_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 113. -/
theorem pqValidatorRegistrationsCreation_block_113_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 22 113 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 179) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_113_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_113_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_151_taken`. -/
def pqValidatorRegistrationsCreation_block_151_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 151. -/
theorem pqValidatorRegistrationsCreation_block_151_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 121) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 121) (pqValidatorRegistrationsCreation_block_151_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 27 151 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 512) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 121) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 121) hvalid) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_151_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 121) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 121) (pqValidatorRegistrationsCreation_block_151_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_151_taken hstack hcond hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_151_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_151_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 151. -/
theorem pqValidatorRegistrationsCreation_block_151_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 162) (pqValidatorRegistrationsCreation_block_151_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 27 151 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 512) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 121) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_151_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 162) (pqValidatorRegistrationsCreation_block_151_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrationsCreation_block_151_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_162`. -/
def pqValidatorRegistrationsCreation_block_162_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 162. -/
theorem pqValidatorRegistrationsCreation_block_162 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 128) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 162) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 128) (pqValidatorRegistrationsCreation_block_162_stack (R := R)) mem aw rdata σ (k + 3) (C + ((13))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 34 162 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 128) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.jump d2.head (j tail (UInt256.ofNat 128) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_162_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 128) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 162) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 128) (pqValidatorRegistrationsCreation_block_162_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_162 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_166`. -/
def pqValidatorRegistrationsCreation_block_166_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.sub x0 (UInt256.ofNat 512)) + x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 166. -/
theorem pqValidatorRegistrationsCreation_block_166 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 166) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 173) (pqValidatorRegistrationsCreation_block_166_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((13))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 166) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 512) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.sub d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_166_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 166) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 173) (pqValidatorRegistrationsCreation_block_166_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_166 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_173`. -/
def pqValidatorRegistrationsCreation_block_173_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (UInt256.mul (UInt256.ofNat 17) (UInt256.ofNat 1)) :: (UInt256.ofNat 1) :: x0 :: (UInt256.ofNat 17) :: R)

/-- Automatically generated RD summary for bytecode block at pc 173. -/
theorem pqValidatorRegistrationsCreation_block_173 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 173) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 185) (pqValidatorRegistrationsCreation_block_173_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 9) (C + ((26))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 173) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 17) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mul d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_173_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 173) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 185) (pqValidatorRegistrationsCreation_block_173_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_173 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 185. -/
theorem pqValidatorRegistrationsCreation_block_185_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 167) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 185) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 167) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 185) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 167) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 167) hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_185_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 167) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 185) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 167) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_185_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 185. -/
theorem pqValidatorRegistrationsCreation_block_185_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 185) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 193) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 185) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 167) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_185_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 185) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 193) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_185_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_193`. -/
def pqValidatorRegistrationsCreation_block_193_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + x0) :: (UInt256.div (UInt256.mul x3 x1) (UInt256.mul x2 x4)) :: ((UInt256.ofNat 1) + x2) :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 193. -/
theorem pqValidatorRegistrationsCreation_block_193 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 140) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 193) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 140) (pqValidatorRegistrationsCreation_block_193_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 17) (C + ((62))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 185) rfl).drop 7 193 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mul d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.div d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 140) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 140) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_193_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 140) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 193) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 140) (pqValidatorRegistrationsCreation_block_193_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_193 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_212`. -/
def pqValidatorRegistrationsCreation_block_212_stack {x0 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x0 x4) :: R)

/-- Automatically generated RD summary for bytecode block at pc 212. -/
theorem pqValidatorRegistrationsCreation_block_212 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 189) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 212) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 189) (pqValidatorRegistrationsCreation_block_212_stack (x0 := x0) (x4 := x4) (R := R)) mem aw rdata σ (k + 11) (C + ((35))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 212) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.div d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 189) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.jump d10.head (j tail (UInt256.ofNat 189) hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_212_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 189) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 212) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 189) (pqValidatorRegistrationsCreation_block_212_stack (x0 := x0) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_212 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_224`. -/
def pqValidatorRegistrationsCreation_block_224_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 500000000000000) :: R)

/-- Automatically generated RD summary for bytecode block at pc 224. -/
theorem pqValidatorRegistrationsCreation_block_224 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 224) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 234) (pqValidatorRegistrationsCreation_block_224_stack (R := R)) mem aw rdata σ (k + 3) (C + ((6))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 224) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 500000000000000) (width := 7) (op := .PUSH7) (by decide) d2.head (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_224_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 224) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 234) (pqValidatorRegistrationsCreation_block_224_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_224 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 234. -/
theorem pqValidatorRegistrationsCreation_block_234_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 214) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 234) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 214) R mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 234) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 2014) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.eq d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 214) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 214) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_234_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 214) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 234) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 214) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_234_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 234. -/
theorem pqValidatorRegistrationsCreation_block_234_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 234) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 243) R mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 234) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 2014) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.eq d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 214) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_234_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 234) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 243) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_234_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 243. -/
theorem pqValidatorRegistrationsCreation_block_243_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 243) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 234) rfl).drop 6 243 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1293) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 1293) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_243_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 243) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_243_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

end pqValidatorRegistrationsCreationBlocks
