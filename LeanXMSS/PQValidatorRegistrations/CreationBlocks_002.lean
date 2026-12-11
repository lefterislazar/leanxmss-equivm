import Reasoning.Reach
import Reasoning.Initcode
import LeanXMSS.PQValidatorRegistrations.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace pqValidatorRegistrationsCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 243. -/
theorem pqValidatorRegistrationsCreation_block_243_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 243) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 248) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 234) rfl).drop 6 243 rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1293) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_243_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.ofNat ee.calldata.size) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 243) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 248) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_243_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 248. -/
theorem pqValidatorRegistrationsCreation_block_248_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 248) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 234) rfl).drop 9 248 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1293) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 1293) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_248_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 248) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_248_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 248. -/
theorem pqValidatorRegistrationsCreation_block_248_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 248) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 253) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 234) rfl).drop 9 248 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1293) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_248_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 248) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 253) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_248_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 253. -/
theorem pqValidatorRegistrationsCreation_block_253 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 253) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) g s0 σ ((x0.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 234) rfl).drop 12 253 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  exact RD.genRet r4 d4.head (by evm_ov)

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_259_taken`. -/
def pqValidatorRegistrationsCreation_block_259_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 259. -/
theorem pqValidatorRegistrationsCreation_block_259_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt ee.weiValue x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 259) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_259_taken_stack (R := R)) mem aw rdata σ (k + 5) (C + ((19))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1293) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 1293) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_259_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt ee.weiValue x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 259) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_259_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_259_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_259_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_259_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 259. -/
theorem pqValidatorRegistrationsCreation_block_259_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt ee.weiValue x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 259) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 266) (pqValidatorRegistrationsCreation_block_259_fallthrough_stack (R := R)) mem aw rdata σ (k + 5) (C + ((19))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1293) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_259_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt ee.weiValue x0) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 259) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 266) (pqValidatorRegistrationsCreation_block_259_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_259_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 266. -/
theorem pqValidatorRegistrationsCreation_block_266_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32)) (UInt256.ofNat 224)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 266) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) R mem aw rdata σ (k + 6) (C + ((25))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl).drop 5 266 rfl
  have r1 := r0.push1 (UInt256.ofNat 120) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1293) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 1293) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_266_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32)) (UInt256.ofNat 224)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 266) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_266_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 266. -/
theorem pqValidatorRegistrationsCreation_block_266_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32)) (UInt256.ofNat 224)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 266) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 276) R mem aw rdata σ (k + 6) (C + ((25))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl).drop 5 266 rfl
  have r1 := r0.push1 (UInt256.ofNat 120) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1293) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_266_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32)) (UInt256.ofNat 224)) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 266) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 276) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_266_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_276`. -/
def pqValidatorRegistrationsCreation_block_276_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 24))))) :: (UInt256.shiftLeft (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 52).toNat 32)) (UInt256.ofNat 112)) :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_276`. -/
def pqValidatorRegistrationsCreation_block_276_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 148) (ee.calldata.write (⟨0⟩ : UInt256).toNat ((UInt256.ofNat Ethereum.chainId).toByteArray.write 0 ((UInt256.ofNat 21657306918180900001620511064055223513029024957095620647678599556056777004183).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 64).toNat (UInt256.ofNat 84).toNat)).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 10869965307645108266049623980086834744854078498336239945937663031) (UInt256.ofNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 52).toNat 32)) (UInt256.ofNat 112)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 124).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (⟨0⟩ : UInt256) (UInt256.ofNat 224)).toByteArray.write 0 (ee.calldata.write (⟨0⟩ : UInt256).toNat ((UInt256.ofNat Ethereum.chainId).toByteArray.write 0 ((UInt256.ofNat 21657306918180900001620511064055223513029024957095620647678599556056777004183).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 64).toNat (UInt256.ofNat 84).toNat) (UInt256.ofNat 114).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 82).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 276. -/
theorem pqValidatorRegistrationsCreation_block_276 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 276) R mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 421) (pqValidatorRegistrationsCreation_block_276_stack (ee := ee) (R := R)) (pqValidatorRegistrationsCreation_block_276_memory (ee := ee) (mem := mem)) (M (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 82) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((179) + (memExpansionCost aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) + (3 + 3 * (((UInt256.ofNat 84).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) + (30 + 6 * (((UInt256.ofNat 148).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) (UInt256.ofNat 114) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (UInt256.ofNat 84)) (⟨0⟩ : UInt256) (UInt256.ofNat 148)) (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 82) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl).drop 11 276 rfl
  have r1 := r0.pushConst (UInt256.ofNat 21657306918180900001620511064055223513029024957095620647678599556056777004183) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.chainid d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 84) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 64) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genCalldatacopy r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 148) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genKeccak256 r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 224) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 114) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 124) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.calldataload d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push0 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 52) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.calldataload d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 112) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.shl d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 18) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 48) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.calldataload d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 36) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := RD.genMstore r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pushConst (UInt256.ofNat 10869965307645108266049623980086834744854078498336239945937663031) (width := 27) (op := .PUSH27) (by decide) d33.head (by evm_ov)
  have d34 := d33.next (Nat.succ 27) rfl
  have r35 := r34.push1 (UInt256.ofNat 32) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.shl d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 54) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := RD.genMstore r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap1 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push1 (UInt256.ofNat 82) d39.head (by evm_ov)
  have d40 := d39.next 2 rfl
  have r41 := RD.genMstore r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 120) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.calldataload d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup1 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 3) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.byte d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (UInt256.ofNat 24) d46.head (by evm_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.shl d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 2) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.byte d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 16) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := r52.shl d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.or d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup2 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (UInt256.ofNat 1) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.byte d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push1 (UInt256.ofNat 8) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := r58.shl d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.or d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.swap1 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push0 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.byte d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.or d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_276_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 276) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 421) (pqValidatorRegistrationsCreation_block_276_stack (ee := ee) (R := R)) (pqValidatorRegistrationsCreation_block_276_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_276 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_421_taken`. -/
def pqValidatorRegistrationsCreation_block_421_taken_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) :: x0 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_421_taken`. -/
def pqValidatorRegistrationsCreation_block_421_taken_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 421. -/
theorem pqValidatorRegistrationsCreation_block_421_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 421) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_421_taken_stack (mem := mem) (x0 := x0) (R := R)) (pqValidatorRegistrationsCreation_block_421_taken_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 118) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 122)) rdata σ (k + 34) (C + ((107) + (memExpansionCost aw (UInt256.ofNat 118) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 118) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 122)) + (30 + 6 * (((UInt256.ofNat 122).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl).drop 75 421 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 224) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.shl d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 118) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 122) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 112) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shr d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 4460149039706124628307143654529672301196083) (width := 18) (op := .PUSH18) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 18) rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 2) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shr d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 4) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.shr d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.pushConst (UInt256.ofNat 1311808541090036655384454016038138912116495) (width := 18) (op := .PUSH18) (by decide) d24.head (by evm_ov)
  have d25 := d24.next (Nat.succ 18) rfl
  have r26 := r25.and d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.pushConst (UInt256.ofNat 87453902739335777025630267735875927474433) (width := 18) (op := .PUSH18) (by decide) d26.head (by evm_ov)
  have d27 := d26.next (Nat.succ 18) rfl
  have r28 := r27.mul d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 14) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.byte d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 147) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.xor d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push2 (UInt256.ofNat 1293) d32.head (by evm_ov)
  have d33 := d32.next 3 rfl
  have r34 := r33.jumpiT d33.head hcond (j tail (UInt256.ofNat 1293) hvalid) (by evm_ov)
  exact RD.normalizeCounters r34 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_421_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 1293) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 421) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1293) (pqValidatorRegistrationsCreation_block_421_taken_stack (mem := mem) (x0 := x0) (R := R)) (pqValidatorRegistrationsCreation_block_421_taken_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_421_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_421_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_421_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) :: x0 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_421_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_421_fallthrough_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 421. -/
theorem pqValidatorRegistrationsCreation_block_421_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 421) (x0 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 519) (pqValidatorRegistrationsCreation_block_421_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) (pqValidatorRegistrationsCreation_block_421_fallthrough_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 118) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 122)) rdata σ (k + 34) (C + ((107) + (memExpansionCost aw (UInt256.ofNat 118) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 118) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 122)) + (30 + 6 * (((UInt256.ofNat 122).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl).drop 75 421 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 224) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.shl d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 118) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 122) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 112) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shr d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 4460149039706124628307143654529672301196083) (width := 18) (op := .PUSH18) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 18) rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 2) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shr d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 4) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.shr d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.pushConst (UInt256.ofNat 1311808541090036655384454016038138912116495) (width := 18) (op := .PUSH18) (by decide) d24.head (by evm_ov)
  have d25 := d24.next (Nat.succ 18) rfl
  have r26 := r25.and d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.pushConst (UInt256.ofNat 87453902739335777025630267735875927474433) (width := 18) (op := .PUSH18) (by decide) d26.head (by evm_ov)
  have d27 := d26.next (Nat.succ 18) rfl
  have r28 := r27.mul d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 14) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.byte d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 147) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.xor d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push2 (UInt256.ofNat 1293) d32.head (by evm_ov)
  have d33 := d32.next 3 rfl
  have r34 := r33.jumpiNT d33.head hcond (by evm_ov)
  exact RD.normalizeCounters r34 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_421_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft x0 (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 118).toNat 32)) (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 421) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 519) (pqValidatorRegistrationsCreation_block_421_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) (pqValidatorRegistrationsCreation_block_421_fallthrough_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_421_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_519`. -/
def pqValidatorRegistrationsCreation_block_519_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_519`. -/
def pqValidatorRegistrationsCreation_block_519_memory {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.lor (UInt256.ofNat 4294967296) (UInt256.lor x1 x2)).toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.lor x1 x2).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 192)).toByteArray.write 0 ((UInt256.lor x1 x2).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 2) (UInt256.ofNat 192)).toByteArray.write 0 ((UInt256.lor x1 x2).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 240).toNat 32) (UInt256.ofNat 272).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 519. -/
theorem pqValidatorRegistrationsCreation_block_519 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 519) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 570) (pqValidatorRegistrationsCreation_block_519_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_519_memory (mem := mem) (x1 := x1) (x2 := x2)) (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 240) (⟨32⟩ : UInt256)) (UInt256.ofNat 272) (⟨32⟩ : UInt256)) rdata σ (k + 34) (C + ((97) + (memExpansionCost aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 240) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 240) (⟨32⟩ : UInt256)) (UInt256.ofNat 272) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 259) rfl).drop 109 519 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.or d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 2) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 192) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shl d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 32) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 80) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push1 (UInt256.ofNat 192) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.shl d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 112) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 160) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push0 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 192) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.pushConst (UInt256.ofNat 4294967296) (width := 5) (op := .PUSH5) (by decide) d25.head (by evm_ov)
  have d26 := d25.next (Nat.succ 5) rfl
  have r27 := r26.or d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 240) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push0 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push2 (UInt256.ofNat 272) d30.head (by evm_ov)
  have d31 := d30.next 3 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push0 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push0 d33.head (by evm_ov)
  exact RD.normalizeCounters r34 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_519_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 519) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 570) (pqValidatorRegistrationsCreation_block_519_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (pqValidatorRegistrationsCreation_block_519_memory (mem := mem) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_519 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_570_taken`. -/
def pqValidatorRegistrationsCreation_block_570_taken_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 142) + x1).toNat 32)) :: x0 :: (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) :: (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1))) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 570. -/
theorem pqValidatorRegistrationsCreation_block_570_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 605) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 570) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (pqValidatorRegistrationsCreation_block_570_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 21) (C + ((68))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 570) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 2) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.byte d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shr d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 142) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.calldataload d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup4 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 605) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiT d20.head hcond (j tail (UInt256.ofNat 605) hvalid) (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_570_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 605) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 570) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (pqValidatorRegistrationsCreation_block_570_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_570_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_570_fallthrough`. -/
def pqValidatorRegistrationsCreation_block_570_fallthrough_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 142) + x1).toNat 32)) :: x0 :: (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) :: (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1))) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 570. -/
theorem pqValidatorRegistrationsCreation_block_570_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 570) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 597) (pqValidatorRegistrationsCreation_block_570_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 21) (C + ((68))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 570) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 2) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.byte d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shr d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 142) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.calldataload d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup4 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 605) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiNT d20.head hcond (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_570_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 570) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 597) (pqValidatorRegistrationsCreation_block_570_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_570_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 597. -/
theorem pqValidatorRegistrationsCreation_block_597_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 593) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 597) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 593) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 570) rfl).drop 21 597 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 128) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 593) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 593) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_597_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 593) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 597) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 593) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_597_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 597. -/
theorem pqValidatorRegistrationsCreation_block_597_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 597) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 570) rfl).drop 21 597 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 128) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 593) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_597_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 597) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_597_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 605. -/
theorem pqValidatorRegistrationsCreation_block_605_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 580) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 570) rfl).drop 26 605 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 580) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (j tail (UInt256.ofNat 580) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_605_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode 0).contains (UInt256.ofNat 580) = true)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_605_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 605. -/
theorem pqValidatorRegistrationsCreation_block_605_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 570) rfl).drop 26 605 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 580) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem pqValidatorRegistrationsCreation_block_605_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) = (UInt256.ofNat 0))
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 605) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_605_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_613`. -/
def pqValidatorRegistrationsCreation_block_613_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_613`. -/
def pqValidatorRegistrationsCreation_block_613_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 613. -/
theorem pqValidatorRegistrationsCreation_block_613 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 625) (pqValidatorRegistrationsCreation_block_613_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_613_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 570) rfl).drop 31 613 rfl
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
theorem pqValidatorRegistrationsCreation_block_613_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 625) (pqValidatorRegistrationsCreation_block_613_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_613_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_613 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `pqValidatorRegistrationsCreation_block_625`. -/
def pqValidatorRegistrationsCreation_block_625_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `pqValidatorRegistrationsCreation_block_625`. -/
def pqValidatorRegistrationsCreation_block_625_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 625. -/
theorem pqValidatorRegistrationsCreation_block_625 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 625) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 638) (pqValidatorRegistrationsCreation_block_625_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_625_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := LeanXMSS.PQValidatorRegistrations.CreationBytecode.decodes_code tail (t := 625) rfl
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
theorem pqValidatorRegistrationsCreation_block_625_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 625) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (LeanXMSS.PQValidatorRegistrations.pqValidatorRegistrationsCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 638) (pqValidatorRegistrationsCreation_block_625_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (pqValidatorRegistrationsCreation_block_625_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (pqValidatorRegistrationsCreation_block_625 hstack h)
  exact ⟨_, k', C', h'⟩

end pqValidatorRegistrationsCreationBlocks
