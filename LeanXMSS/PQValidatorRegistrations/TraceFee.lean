import LeanXMSS.PQValidatorRegistrations.Dispatch
import LeanXMSS.PQValidatorRegistrations.FeeModel

/-!
# The EVM trace of the fee (pc 0–188)

`fake_exponential(1, e, 17)` (pc 128–188) as the words the bytecode computes: `fiter e n` is the
loop's `(output, accum, i)` after `n` iterations of block 148.  The loop runs until `accum = 0`;
each iteration costs at least 87 gas, so a run with no zero `accum` among its first `g + 1`
iterations runs out of gas (`fee_loop_oog`).
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

/-- The stack of the loop head (pc 140) after `n` iterations. -/
abbrev fstk (e : UInt256) (n : Nat) (R : List UInt256) : List UInt256 :=
  (fiter e n).1 :: (fiter e n).2.1 :: (fiter e n).2.2 :: e :: UInt256.ofNat 17 :: R

theorem gt_zero_isZero {x : UInt256} :
    UInt256.isZero (UInt256.gt x (⟨0⟩ : UInt256)) = UInt256.ofNat 0 ↔ x ≠ ⟨0⟩ := by
  by_cases hx : x = ⟨0⟩
  · subst hx
    rw [ugt_zero (le_refl _)]
    simp only [ne_eq, not_true_eq_false, iff_false]
    decide
  · have hpos : (⟨0⟩ : UInt256).toNat < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
      · exact absurd (u256_inj (by rw [h0]; rfl)) hx
      · exact h0
    rw [ugt_one hpos]
    simp only [ne_eq, hx, not_false_eq_true, iff_true]
    decide

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem ueq_zero_iff {a b : UInt256} : UInt256.eq a b = UInt256.ofNat 0 ↔ a ≠ b := by
  constructor
  · intro h hab; subst hab; rw [u256_eq_refl] at h; exact absurd h (by decide)
  · intro h; rw [u256_eq_of_ne h]; rfl

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem ueq_ne_zero_iff {a b : UInt256} : UInt256.eq a b ≠ UInt256.ofNat 0 ↔ a = b := by
  rw [ne_eq, ueq_zero_iff, not_not]

/-- The same, of the storage: slots 0 and 1. -/
abbrev feeE (σ : AccountMap) (ee : ExecutionEnv) : UInt256 :=
  feeEW (solcSlotWord σ ee ⟨0⟩) (solcSlotWord σ ee (UInt256.ofNat 1))

/-- The dispatch of pc 0: `CALLER == SYSTEM_ADDRESS`. -/
theorem sys_cond (ee : ExecutionEnv) :
    UInt256.eq (UInt256.ofNat 1461501637330902918203684832716283019655932542974) (UInt256.ofNat ee.source.val)
      ≠ UInt256.ofNat 0 ↔ ee.source = systemAddress := by
  rw [ueq_ne_zero_iff]
  have hs := ee.source.isLt
  constructor
  · intro h
    have h' := congrArg UInt256.toNat h
    rw [ofNat_toNat_mod, ofNat_toNat_mod, Nat.mod_eq_of_lt (by unfold UInt256.size; norm_num),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hs (by unfold AccountAddress.size UInt256.size; norm_num))] at h'
    apply Fin.ext; rw [← h']; rfl
  · intro h; rw [h]; rfl

section
variable {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
  {rdata : ByteArray} {σ : AccountMap} {R : List UInt256}

/-- `n` iterations of the loop, none of them at `accum = 0`. -/
theorem fee_iter (e : UInt256) (hR : R.length ≤ 16) :
    ∀ n k C, (∀ m < n, (fiter e m).2.1 ≠ ⟨0⟩) →
      RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (fstk e 0 R) mem aw rdata σ k C →
      RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (fstk e n R) mem aw rdata σ
        (k + 24 * n) (C + 87 * n) := by
  intro n
  induction n with
  | zero => intro k C _ h; simpa using h
  | succ n ih =>
    intro k C hne h
    have h1 := ih k C (fun m hm => hne m (by omega)) h
    have h2 := pqValidatorRegistrations_block_140_fallthrough (by simp; omega)
      (gt_zero_isZero.mpr (hne n (by omega))) h1
    have h3 := pqValidatorRegistrations_block_148 (by simp; omega) h2
    exact RD.normalizeCounters h3 (by ring) (by ring)

/-- The loop stops after `n` iterations: the fee is on the stack at pc 189. -/
theorem fee_exit (e : UInt256) (hR : R.length ≤ 16) {n k C : Nat} (hz : (fiter e n).2.1 = ⟨0⟩)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (fstk e n R) mem aw rdata σ k C) :
    ∃ k' C', RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) (feeOf e n :: R) mem aw rdata σ
      k' C' := by
  have hc : UInt256.isZero (UInt256.gt (fiter e n).2.1 (⟨0⟩ : UInt256)) ≠ UInt256.ofNat 0 := by
    rw [ne_eq, gt_zero_isZero, not_not]; exact hz
  have h1 := pqValidatorRegistrations_block_140_taken (by simp; omega) hc h
  exact ⟨_, _, pqValidatorRegistrations_block_167 (by simp; omega) h1⟩

/-- No `accum = 0` among the first `g + 1` iterations: out of gas. -/
theorem fee_oog (e : UInt256) (hR : R.length ≤ 16) {k C : Nat}
    (hne : ∀ m ≤ g.toNat, (fiter e m).2.1 ≠ ⟨0⟩)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (fstk e 0 R) mem aw rdata σ k C) :
    X fork (g.toNat + 1) (D_J pqValidatorRegistrationsBytecode 0) s0 = .error .OutOfGass :=
  RD.oog_of_cost_gt (fee_iter e hR (g.toNat + 1) k C (fun m hm => hne m (by omega)) h) (by omega)

end

section
variable {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- **From pc 0, for a caller other than `SYSTEM_ADDRESS`**: revert on `EXCESS_INHIBITOR`, the
fixed fee on `EXCESS_PRE_FORK`, else the head of the loop. -/
theorem trace_fee_start
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 ⟨0⟩ [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hsys : ee.source ≠ systemAddress) :
    (solcSlotWord σ ee ⟨0⟩ = inhibitorW → RDrev fork pqValidatorRegistrationsBytecode g s0) ∧
    (solcSlotWord σ ee ⟨0⟩ = preForkW →
      ∃ k C, RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 189) [UInt256.ofNat 500000000000000]
        ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ k C) ∧
    (solcSlotWord σ ee ⟨0⟩ ≠ inhibitorW → solcSlotWord σ ee ⟨0⟩ ≠ preForkW →
      ∃ k C, RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 140) (fstk (feeE σ ee) 0 [])
        ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ k C) := by
  have h27 := pqValidatorRegistrations_block_0_fallthrough (by simp)
    (ueq_zero_iff.mpr (fun hh => hsys ((sys_cond ee).mp (by rw [hh]; exact (ueq_ne_zero_iff.mpr rfl))))) h
  refine ⟨fun hinh => ?_, fun hpre => ?_, fun hinh hpre => ?_⟩
  · obtain ⟨k, C, hr⟩ := pqValidatorRegistrations_block_27_taken (by simp)
      (ueq_ne_zero_iff.mpr hinh.symm) h27
    exact pqValidatorRegistrations_block_1293 (by simp [pqValidatorRegistrations_block_27_taken_stack]) hr
  · obtain ⟨k, C, hr⟩ := pqValidatorRegistrations_block_27_fallthrough (by simp)
      (ueq_zero_iff.mpr (fun hh => absurd (hh.trans hpre) (by decide))) h27
    have h1 := pqValidatorRegistrations_block_68_taken (by simp) (ueq_ne_zero_iff.mpr hpre.symm) hr
    exact ⟨_, _, pqValidatorRegistrations_block_179 (by simp) h1⟩
  · obtain ⟨k, C, hr⟩ := pqValidatorRegistrations_block_27_fallthrough (by simp)
      (ueq_zero_iff.mpr (fun hh => hinh hh.symm)) h27
    have h1 := pqValidatorRegistrations_block_68_fallthrough (by simp)
      (ueq_zero_iff.mpr (fun hh => hpre hh.symm)) hr
    by_cases hc : UInt256.gt (solcSlotWord σ ee (UInt256.ofNat 1)) (UInt256.ofNat 512) ≠ UInt256.ofNat 0
    · obtain ⟨k, C, h2⟩ := pqValidatorRegistrations_block_106_taken (by simp) hc h1
      have h3 := pqValidatorRegistrations_block_121 (by simp) h2
      have h4 := pqValidatorRegistrations_block_128 (by simp) h3
      refine ⟨k + 5 + 9, C + 13 + 26, ?_⟩
      unfold feeE feeEW; rw [if_pos hc]; exact h4
    · obtain ⟨k, C, h2⟩ := pqValidatorRegistrations_block_106_fallthrough (by simp) (not_not.mp hc) h1
      have h3 := pqValidatorRegistrations_block_117 (by simp) h2
      have h4 := pqValidatorRegistrations_block_128 (by simp) h3
      refine ⟨k + 3 + 9, C + 13 + 26, ?_⟩
      unfold feeE feeEW; rw [if_neg hc]; exact h4

end

end LeanXMSS.PQValidatorRegistrations
