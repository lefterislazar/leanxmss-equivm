import Reasoning.Reach
import LeanXMSS.PQValidatorRegistrations.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqValidatorRegistrationsBlocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem pqValidatorRegistrations_block_0_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1037) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.caller d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542974) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1037) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 1037) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_0_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1037) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem pqValidatorRegistrations_block_0_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 27) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl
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
theorem pqValidatorRegistrations_block_0_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 27) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_27_taken`. -/
def pqValidatorRegistrations_block_27_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 27. -/
theorem pqValidatorRegistrations_block_27_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 27) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrations_block_27_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl).drop 5 27 rfl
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
  have r7 := r6.jumpiT d6.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 1293) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_27_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 27) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrations_block_27_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrations_block_27_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_27_fallthrough`. -/
def pqValidatorRegistrations_block_27_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 27. -/
theorem pqValidatorRegistrations_block_27_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 27) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 68) (pqValidatorRegistrations_block_27_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl).drop 5 27 rfl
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
theorem pqValidatorRegistrations_block_27_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 27) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 68) (pqValidatorRegistrations_block_27_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrations_block_27_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 68. -/
theorem pqValidatorRegistrations_block_68_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 68) (x0 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 179) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl).drop 12 68 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 179) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 179) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_68_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 68) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 179) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_68_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 68. -/
theorem pqValidatorRegistrations_block_68_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 68) (x0 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 106) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl).drop 12 68 rfl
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
theorem pqValidatorRegistrations_block_68_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934) x0) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 68) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 106) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_68_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_106_taken`. -/
def pqValidatorRegistrations_block_106_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem pqValidatorRegistrations_block_106_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 106) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 121) (pqValidatorRegistrations_block_106_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl).drop 17 106 rfl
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
  have r7 := r6.jumpiT d6.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 121) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_106_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 106) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 121) (pqValidatorRegistrations_block_106_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrations_block_106_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_106_fallthrough`. -/
def pqValidatorRegistrations_block_106_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem pqValidatorRegistrations_block_106_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 106) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 117) (pqValidatorRegistrations_block_106_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl).drop 17 106 rfl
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
theorem pqValidatorRegistrations_block_106_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) (UInt256.ofNat 512)) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 106) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 117) (pqValidatorRegistrations_block_106_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := pqValidatorRegistrations_block_106_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_117`. -/
def pqValidatorRegistrations_block_117_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 117. -/
theorem pqValidatorRegistrations_block_117 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 117) (x0 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 128) (pqValidatorRegistrations_block_117_stack (R := R)) mem aw rdata σ (k + 3) (C + ((13))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 0) rfl).drop 24 117 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 128) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.jump d2.head (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 128) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_117_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 117) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 128) (pqValidatorRegistrations_block_117_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_117 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_121`. -/
def pqValidatorRegistrations_block_121_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.sub x0 (UInt256.ofNat 512)) + x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 121. -/
theorem pqValidatorRegistrations_block_121 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 121) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 128) (pqValidatorRegistrations_block_121_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((13))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 121) rfl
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
theorem pqValidatorRegistrations_block_121_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 121) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 128) (pqValidatorRegistrations_block_121_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_121 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_128`. -/
def pqValidatorRegistrations_block_128_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (UInt256.mul (UInt256.ofNat 17) (UInt256.ofNat 1)) :: (UInt256.ofNat 1) :: x0 :: (UInt256.ofNat 17) :: R)

/-- Automatically generated RD summary for bytecode block at pc 128. -/
theorem pqValidatorRegistrations_block_128 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 128) (x0 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (pqValidatorRegistrations_block_128_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 9) (C + ((26))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 128) rfl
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
theorem pqValidatorRegistrations_block_128_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 128) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (pqValidatorRegistrations_block_128_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_128 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 140. -/
theorem pqValidatorRegistrations_block_140_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 167) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 140) rfl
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
  have r7 := r6.jumpiT d6.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 167) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_140_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 167) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_140_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 140. -/
theorem pqValidatorRegistrations_block_140_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 148) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 140) rfl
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
theorem pqValidatorRegistrations_block_140_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 148) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_140_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_148`. -/
def pqValidatorRegistrations_block_148_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + x0) :: (UInt256.div (UInt256.mul x3 x1) (UInt256.mul x2 x4)) :: ((UInt256.ofNat 1) + x2) :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 148. -/
theorem pqValidatorRegistrations_block_148 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 148) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (pqValidatorRegistrations_block_148_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 17) (C + ((62))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 140) rfl).drop 7 148 rfl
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
  have r17 := r16.jump d16.head (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 140) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_148_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 148) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (pqValidatorRegistrations_block_148_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_148 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_167`. -/
def pqValidatorRegistrations_block_167_stack {x0 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x0 x4) :: R)

/-- Automatically generated RD summary for bytecode block at pc 167. -/
theorem pqValidatorRegistrations_block_167 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 167) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) (pqValidatorRegistrations_block_167_stack (x0 := x0) (x4 := x4) (R := R)) mem aw rdata σ (k + 11) (C + ((35))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 167) rfl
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
  have r11 := r10.jump d10.head (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 189) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_167_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 167) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) (pqValidatorRegistrations_block_167_stack (x0 := x0) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_167 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrations_block_179`. -/
def pqValidatorRegistrations_block_179_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 500000000000000) :: R)

/-- Automatically generated RD summary for bytecode block at pc 179. -/
theorem pqValidatorRegistrations_block_179 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 179) (x0 :: R) mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) (pqValidatorRegistrations_block_179_stack (R := R)) mem aw rdata σ (k + 3) (C + ((6))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 179) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 500000000000000) (width := 7) (op := .PUSH7) (by decide) d2.head (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_179_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 179) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) (pqValidatorRegistrations_block_179_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_179 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 189. -/
theorem pqValidatorRegistrations_block_189_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) R mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 214) R mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 189) rfl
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
  have r6 := r5.jumpiT d5.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 214) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_189_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 214) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_189_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 189. -/
theorem pqValidatorRegistrations_block_189_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) R mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 198) R mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 189) rfl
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
theorem pqValidatorRegistrations_block_189_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2014) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 198) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_189_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 198. -/
theorem pqValidatorRegistrations_block_198_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 198) R mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1293) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 189) rfl).drop 6 198 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1293) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (LeanXMSS.PQValidatorRegistrations.Bytecode.jumpdest_code (t := 1293) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_198_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) ≠ (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 198) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1293) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_198_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 198. -/
theorem pqValidatorRegistrations_block_198_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 198) R mem aw rdata σ k C)
    : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 203) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 189) rfl).drop 6 198 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1293) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrations_block_198_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) = (UInt256.ofNat 0))
    (h : RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 198) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 203) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrations_block_198_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end pqValidatorRegistrationsBlocks
