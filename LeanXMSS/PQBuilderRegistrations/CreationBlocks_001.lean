import Reasoning.Reach
import Reasoning.Initcode
import LeanXMSS.PQBuilderRegistrations.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqBuilderRegistrationsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem pqBuilderRegistrationsCreation_block_0 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RDret fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934)) (((LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail).write (UInt256.ofNat 45).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1275).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1275).toNat) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1275) d3.head (by evm_ov)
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
theorem pqBuilderRegistrationsCreation_block_45_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1027) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1027) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 10 45 rfl
  have r1 := r0.caller d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542974) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1027) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 1027) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_45_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1027) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1027) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_45_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 45. -/
theorem pqBuilderRegistrationsCreation_block_45_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 10 45 rfl
  have r1 := r0.caller d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542974) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1027) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_45_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 45) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_45_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_72_taken`. -/
def pqBuilderRegistrationsCreation_block_72_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 72. -/
theorem pqBuilderRegistrationsCreation_block_72_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1271) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1271) (pqBuilderRegistrationsCreation_block_72_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 15 72 rfl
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
  have r6 := r5.push2 (UInt256.ofNat 1271) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 1271) hvalid) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_72_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1271) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1271) (pqBuilderRegistrationsCreation_block_72_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqBuilderRegistrationsCreation_block_72_taken hstack hcond hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_72_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_72_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 72. -/
theorem pqBuilderRegistrationsCreation_block_72_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (pqBuilderRegistrationsCreation_block_72_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 15 72 rfl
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
  have r6 := r5.push2 (UInt256.ofNat 1271) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_72_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 72) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (pqBuilderRegistrationsCreation_block_72_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqBuilderRegistrationsCreation_block_72_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 113. -/
theorem pqBuilderRegistrationsCreation_block_113_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 177) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 177) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 22 113 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 177) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 177) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_113_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 177) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 177) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_113_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 113. -/
theorem pqBuilderRegistrationsCreation_block_113_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 22 113 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 177) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_113_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 113) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_113_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_151_taken`. -/
def pqBuilderRegistrationsCreation_block_151_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 151. -/
theorem pqBuilderRegistrationsCreation_block_151_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 2)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 120) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 120) (pqBuilderRegistrationsCreation_block_151_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 27 151 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 2) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 120) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 120) hvalid) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_151_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 2)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 120) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 120) (pqBuilderRegistrationsCreation_block_151_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqBuilderRegistrationsCreation_block_151_taken hstack hcond hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_151_fallthrough`. -/
def pqBuilderRegistrationsCreation_block_151_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 151. -/
theorem pqBuilderRegistrationsCreation_block_151_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 2)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 161) (pqBuilderRegistrationsCreation_block_151_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 27 151 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 2) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 120) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_151_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 2)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 151) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 161) (pqBuilderRegistrationsCreation_block_151_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqBuilderRegistrationsCreation_block_151_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_161`. -/
def pqBuilderRegistrationsCreation_block_161_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 161. -/
theorem pqBuilderRegistrationsCreation_block_161 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 126) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 161) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 126) (pqBuilderRegistrationsCreation_block_161_stack (R := R)) mem aw rdata σ (k + 3) (C + ((13))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 0) rfl).drop 34 161 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 126) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.jump d2.head (j tail (UInt256.ofNat 126) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_161_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 126) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 161) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 126) (pqBuilderRegistrationsCreation_block_161_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_161 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_165`. -/
def pqBuilderRegistrationsCreation_block_165_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.sub x0 (UInt256.ofNat 2)) + x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 165. -/
theorem pqBuilderRegistrationsCreation_block_165 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (pqBuilderRegistrationsCreation_block_165_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((13))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 165) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.sub d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_165_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (pqBuilderRegistrationsCreation_block_165_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_165 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_171`. -/
def pqBuilderRegistrationsCreation_block_171_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (UInt256.mul (UInt256.ofNat 17) (UInt256.ofNat 1)) :: (UInt256.ofNat 1) :: x0 :: (UInt256.ofNat 17) :: R)

/-- Automatically generated RD summary for bytecode block at pc 171. -/
theorem pqBuilderRegistrationsCreation_block_171 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (pqBuilderRegistrationsCreation_block_171_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 9) (C + ((26))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 171) rfl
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
theorem pqBuilderRegistrationsCreation_block_171_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 171) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (pqBuilderRegistrationsCreation_block_171_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_171 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 183. -/
theorem pqBuilderRegistrationsCreation_block_183_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 183) rfl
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
  have r6 := r5.push1 (UInt256.ofNat 165) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (LeanXMSS.PQBuilderRegistrations.CreationBytecode.jumpdest_code tail (t := 165) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_183_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 165) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_183_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 183. -/
theorem pqBuilderRegistrationsCreation_block_183_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 191) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 183) rfl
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
  have r6 := r5.push1 (UInt256.ofNat 165) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_183_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 183) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 191) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_183_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_191`. -/
def pqBuilderRegistrationsCreation_block_191_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + x0) :: (UInt256.div (UInt256.mul x3 x1) (UInt256.mul x2 x4)) :: ((UInt256.ofNat 1) + x2) :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 191. -/
theorem pqBuilderRegistrationsCreation_block_191 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 138) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 191) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 138) (pqBuilderRegistrationsCreation_block_191_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 17) (C + ((62))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 183) rfl).drop 7 191 rfl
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
  have r16 := r15.push1 (UInt256.ofNat 138) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.jump d16.head (j tail (UInt256.ofNat 138) hvalid) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_191_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 138) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 191) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 138) (pqBuilderRegistrationsCreation_block_191_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_191 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_210`. -/
def pqBuilderRegistrationsCreation_block_210_stack {x0 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x0 x4) :: R)

/-- Automatically generated RD summary for bytecode block at pc 210. -/
theorem pqBuilderRegistrationsCreation_block_210 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 187) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 210) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 187) (pqBuilderRegistrationsCreation_block_210_stack (x0 := x0) (x4 := x4) (R := R)) mem aw rdata σ (k + 11) (C + ((35))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 210) rfl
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
  have r10 := r9.push1 (UInt256.ofNat 187) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.jump d10.head (j tail (UInt256.ofNat 187) hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_210_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 187) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 210) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 187) (pqBuilderRegistrationsCreation_block_210_stack (x0 := x0) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_210 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqBuilderRegistrationsCreation_block_222`. -/
def pqBuilderRegistrationsCreation_block_222_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 500000000000000) :: R)

/-- Automatically generated RD summary for bytecode block at pc 222. -/
theorem pqBuilderRegistrationsCreation_block_222 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 222) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 232) (pqBuilderRegistrationsCreation_block_222_stack (R := R)) mem aw rdata σ (k + 3) (C + ((6))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 222) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 500000000000000) (width := 7) (op := .PUSH7) (by decide) d2.head (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_222_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 222) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 232) (pqBuilderRegistrationsCreation_block_222_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_222 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 232. -/
theorem pqBuilderRegistrationsCreation_block_232_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1978) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 212) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 232) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 212) R mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 232) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1978) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.eq d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 212) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 212) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_232_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1978) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 212) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 232) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 212) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_232_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 232. -/
theorem pqBuilderRegistrationsCreation_block_232_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1978) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 232) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 241) R mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 232) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1978) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.eq d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 212) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_232_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1978) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 232) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 241) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_232_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 241. -/
theorem pqBuilderRegistrationsCreation_block_241_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1271) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 241) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1271) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQBuilderRegistrations.CreationBytecode.decodes_code tail (t := 232) rfl).drop 6 241 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1271) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 1271) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqBuilderRegistrationsCreation_block_241_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1271) = true)
    (h : RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 241) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQBuilderRegistrations.pqBuilderRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1271) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqBuilderRegistrationsCreation_block_241_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

end pqBuilderRegistrationsCreationBlocks
