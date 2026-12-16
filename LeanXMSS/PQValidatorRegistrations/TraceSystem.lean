import LeanXMSS.PQValidatorRegistrations.TraceFee
import LeanXMSS.PQValidatorRegistrations.SourceSystemModel
import LeanXMSS.Verifier.TraceMem

/-!
# The EVM trace of a call from `SYSTEM_ADDRESS` (pc 0, 1037–1292)

The records are copied to memory by the loop at pc 1062/1070, 140 bytes each (`sys_loop`, with
the memory invariant `syMI`), the head (and tail) stored at pc 1147/1155, the excess computed at
pc 1166–1247 and stored with the count at pc 1281, which returns the records.  With
`I.perm = false` the first `SSTORE` (pc 1150 or 1162) halts (`trace_sys`).
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

/-- The memory after `i` records: their bytes. -/
def syMI (σ : AccountMap) (I : ExecutionEnv) (h : UInt256) (i : Nat) (mem : ByteArray) : Prop :=
  ∀ j < 140 * i, mb mem j = (syReqs σ I h i).getD j 0

-- LIBRARY CANDIDATE
theorem take_getD (l : List UInt8) (n t : Nat) :
    (l.take n).getD t 0 = if t < n then l.getD t 0 else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_neg h]; rfl

theorem mul140_toNat (i : Nat) (hi : i ≤ 1024) :
    (UInt256.mul (UInt256.ofNat 140) (UInt256.ofNat i)).toNat = 140 * i := by
  rw [show UInt256.mul (UInt256.ofNat 140) (UInt256.ofNat i) = UInt256.ofNat 140 * UInt256.ofNat i from rfl,
    umul_toNat _ _ (by rw [ofNat_toNat_mod, ofNat_toNat_mod]; unfold UInt256.size; omega),
    ofNat_toNat_mod, ofNat_toNat_mod, Nat.mod_eq_of_lt (by unfold UInt256.size; omega),
    Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]

theorem syRec_getD (σ I x) (t : Nat) :
    (syRec σ I x).getD t 0 =
      if t < 20 then UInt8.ofNat (wbyte (UInt256.shiftLeft (syW σ I (syQ x)) (UInt256.ofNat 96)) t)
      else if t < 52 then UInt8.ofNat (wbyte (syW σ I (UInt256.ofNat 1 + syQ x)) (t - 20))
      else if t < 84 then UInt8.ofNat (wbyte (syW σ I (UInt256.ofNat 2 + syQ x)) (t - 52))
      else if t < 116 then UInt8.ofNat (wbyte (syW σ I (UInt256.ofNat 3 + syQ x)) (t - 84))
      else if t < 140 then UInt8.ofNat (wbyte (syW σ I (UInt256.ofNat 4 + syQ x)) (t - 116))
      else 0 := by
  unfold syRec
  simp only [getD_app, take_getD, wb_getD, List.length_take, wb_length]
  split_ifs <;> first | omega | rfl

theorem syMI_step (σ : AccountMap) (I : ExecutionEnv) (h : UInt256) (i : Nat) (hi : i < 1024)
    (mem : ByteArray) (hm : syMI σ I h i mem) :
    syMI σ I h (i + 1) (pqValidatorRegistrations_block_1070_memory (ee := I) (mem := mem) (σ := σ)
      (x0 := UInt256.ofNat i) (x2 := h)) := by
  intro j hj
  unfold pqValidatorRegistrations_block_1070_memory
  have e0 := mul140_toNat i (by omega)
  have e1 : (UInt256.ofNat 20 + UInt256.mul (UInt256.ofNat 140) (UInt256.ofNat i)).toNat = 20 + 140 * i := by
    rw [uadd_lit_toNat _ _ (by omega), e0]
  have e2 : (UInt256.ofNat 32 + (UInt256.ofNat 20 + UInt256.mul (UInt256.ofNat 140) (UInt256.ofNat i))).toNat = 52 + 140 * i := by
    rw [uadd_lit_toNat _ _ (by omega), e1]; omega
  have e3 : (UInt256.ofNat 32 + (UInt256.ofNat 32 + (UInt256.ofNat 20 + UInt256.mul (UInt256.ofNat 140) (UInt256.ofNat i)))).toNat = 84 + 140 * i := by
    rw [uadd_lit_toNat _ _ (by omega), e2]; omega
  have e4 : (UInt256.ofNat 32 + (UInt256.ofNat 32 + (UInt256.ofNat 32 + (UInt256.ofNat 20 + UInt256.mul (UInt256.ofNat 140) (UInt256.ofNat i))))).toNat = 116 + 140 * i := by
    rw [uadd_lit_toNat _ _ (by omega), e3]; omega
  simp only [mb_wword, e0, e1, e2, e3, e4]
  rw [syReqs, getD_app, syReqs_length, syRec_getD]
  have hm' := hm j
  simp only [syQ, syW, solcSlotWord]
  split_ifs <;> first | omega | (exact hm' (by omega)) | (congr 2 <;> omega)

-- LIBRARY CANDIDATE
theorem ofNat_ne_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 256) : UInt256.ofNat a ≠ UInt256.ofNat b := by
  intro hh
  have ht := congrArg UInt256.toNat hh
  rw [ofNat_toNat_mod, ofNat_toNat_mod, Nat.mod_eq_of_lt (by unfold UInt256.size; omega),
    Nat.mod_eq_of_lt (by unfold UInt256.size; omega)] at ht
  omega

theorem sys_loop {g : Sat256} {s0 : State} {rdata : ByteArray} (σ : AccountMap) (I : ExecutionEnv)
    (h t : UInt256) (n : Nat) (hn : n ≤ 1024) :
    ∀ d i mem aw k C, i + d = n → syMI σ I h i mem →
      RD fork pqValidatorRegistrationsBytecode I g s0 (UInt256.ofNat 1062)
        [UInt256.ofNat i, UInt256.ofNat n, h, t] mem aw rdata σ k C →
      ∃ mem' aw' k' C', syMI σ I h n mem' ∧
        RD fork pqValidatorRegistrationsBytecode I g s0 (UInt256.ofNat 1137)
          [UInt256.ofNat n, UInt256.ofNat n, h, t] mem' aw' rdata σ k' C'
  | 0, i, mem, aw, k, C, hi, hm, hr => by
    obtain rfl : i = n := by omega
    exact ⟨mem, aw, _, _, hm, pqValidatorRegistrations_block_1062_taken (by simp)
      (ueq_ne_zero_iff.mpr rfl) hr⟩
  | d + 1, i, mem, aw, k, C, hi, hm, hr => by
    have h1 := pqValidatorRegistrations_block_1062_fallthrough (by simp)
      (ueq_zero_iff.mpr (ofNat_ne_of_lt (by omega) (by omega))) hr
    obtain ⟨k', C', h2⟩ := pqValidatorRegistrations_block_1070 (by simp) h1
    have e : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
      apply u256_inj
      rw [uadd_lit_toNat _ _ (by rw [ofNat_toNat_mod, Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]; omega),
        ofNat_toNat_mod, ofNat_toNat_mod, Nat.mod_eq_of_lt (by unfold UInt256.size; omega),
        Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]
      omega
    simp only [pqValidatorRegistrations_block_1070_stack, e] at h2
    exact sys_loop σ I h t n hn d (i + 1) _ _ _ _ (by omega) (syMI_step σ I h i (by omega) mem hm) h2

/-! ## Static mode: the first `SSTORE` -/

theorem static_1147 {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {ee : ExecutionEnv} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024) (hperm : ee.perm = false)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1147) (x0 :: x1 :: R) mem aw rdata σ k C) :
    RDstatic fork pqValidatorRegistrationsBytecode g s0 := by
  have d0 := (LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 1137) rfl).drop 8 1147 rfl
  have r1 := h.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  exact RD.sstoreStatic r2 hperm d2.head (by simp; omega)

theorem static_1155 {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {ee : ExecutionEnv} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024) (hperm : ee.perm = false)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 1155) (x0 :: x1 :: R) mem aw rdata σ k C) :
    RDstatic fork pqValidatorRegistrationsBytecode g s0 := by
  have d0 := LeanXMSS.PQValidatorRegistrations.Bytecode.decodes_code (t := 1155) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 2) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  exact RD.sstoreStatic r5 hperm d5.head (by simp; omega)

/-! ## The excess, the count and the return (pc 1166–1292) -/

theorem sys_tail {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {M : AccountMap} {k C : ℕ} {I : ExecutionEnv} {x : UInt256} (hperm : I.perm = true)
    (h : RD fork pqValidatorRegistrationsBytecode I g s0 (UInt256.ofNat 1166) [x] mem aw rdata M k C) :
    RDret fork pqValidatorRegistrationsBytecode g s0
      (sstoreAccountMap I.codeOwner (sstoreAccountMap I.codeOwner M ⟨0⟩ (syExcess M I)) (UInt256.ofNat 1) ⟨0⟩)
      (mem.readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.mul (UInt256.ofNat 140) x).toNat) := by
  by_cases hs : UInt256.ofNat I.calldata.size ≠ UInt256.ofNat 0
  · have h1 := pqValidatorRegistrations_block_1247 (by simp)
      (pqValidatorRegistrations_block_1166_taken (by simp) hs h)
    have hz := pqValidatorRegistrations_block_1281 (by simp) hperm h1
    unfold syExcess; rw [if_pos hs]; exact hz
  have h1 := pqValidatorRegistrations_block_1166_fallthrough (by simp) (not_not.mp hs) h
  by_cases hp : UInt256.isZero (UInt256.gt preForkW (syW M I ⟨0⟩)) ≠ UInt256.ofNat 0
  · obtain ⟨_, _, h2⟩ := pqValidatorRegistrations_block_1172_taken (by simp) hp h1
    have hz := pqValidatorRegistrations_block_1281 (by simp) hperm
      (pqValidatorRegistrations_block_1228 (by simp) h2)
    unfold syExcess; rw [if_neg hs, if_pos hp]; exact hz
  obtain ⟨_, _, h2⟩ := pqValidatorRegistrations_block_1172_fallthrough (by simp) (not_not.mp hp) h1
  by_cases hg : UInt256.gt (syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩) (UInt256.ofNat 512) ≠ UInt256.ofNat 0
  · have hz := pqValidatorRegistrations_block_1281 (by simp) hperm
      (pqValidatorRegistrations_block_1236 (by simp) (pqValidatorRegistrations_block_1217_taken (by simp) hg h2))
    unfold syExcess; rw [if_neg hs, if_neg hp, if_pos hg]; exact hz
  · have hz := pqValidatorRegistrations_block_1281 (by simp) hperm
      (pqValidatorRegistrations_block_1228 (by simp)
        (pqValidatorRegistrations_block_1217_fallthrough (by simp) (not_not.mp hg) h2))
    unfold syExcess; rw [if_neg hs, if_neg hp, if_neg hg]; exact hz

/-! ## The whole trace -/

theorem syN_spec (σ : AccountMap) (I : ExecutionEnv) :
    (syN σ I).toNat ≤ 1024 ∧ syN σ I = UInt256.ofNat (syN σ I).toNat := by
  refine ⟨?_, (u256_ofNat_toNat _).symm⟩
  unfold syN
  split_ifs with hc
  · by_contra hlt
    exact hc (by rw [ugt_zero (by rw [ofNat_toNat_mod]; unfold UInt256.size; omega)]; rfl)
  · rfl

theorem sys_read {σ : AccountMap} {I : ExecutionEnv} {h : UInt256} {n : Nat} (hn : n ≤ 1024)
    {mem : ByteArray} (hm : syMI σ I h n mem) :
    mem.readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.mul (UInt256.ofNat 140) (UInt256.ofNat n)).toNat =
      Model.bs (syReqs σ I h n) := by
  rw [u256_zero_toNat', mul140_toNat n hn]
  exact read_eq_bs _ _ _ _ (syReqs_length σ I h n) (fun j hj => by rw [Nat.zero_add]; exact hm j hj)

/-- **The EVM side of a call from `SYSTEM_ADDRESS`.** -/
theorem trace_sys {g : Sat256} {s0 : State} {σ : AccountMap} {I : ExecutionEnv}
    (h0 : RD fork pqValidatorRegistrationsBytecode I g s0 ⟨0⟩ [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hsys : I.source = systemAddress) :
    (I.perm = true → RDret fork pqValidatorRegistrationsBytecode g s0 (sySysMap σ I)
      (Model.bs (syReqs σ I (syHead σ I) (syN σ I).toNat))) ∧
    (I.perm = false → RDstatic fork pqValidatorRegistrationsBytecode g s0) := by
  have h1 := pqValidatorRegistrations_block_0_taken (by simp) ((sys_cond I).mpr hsys) h0
  have h60 : ∃ k C, RD fork pqValidatorRegistrationsBytecode I g s0 (UInt256.ofNat 1060)
      [syN σ I, syHead σ I, syTail σ I] ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ k C := by
    by_cases hc : UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (syTail σ I) (syHead σ I)) ≠ UInt256.ofNat 0
    · obtain ⟨k, C, h⟩ := pqValidatorRegistrations_block_1037_taken (by simp) hc h1
      unfold syN; rw [if_pos hc]; exact ⟨k, C, h⟩
    · obtain ⟨k, C, h⟩ := pqValidatorRegistrations_block_1037_fallthrough (by simp) (not_not.mp hc) h1
      unfold syN; rw [if_neg hc]; exact ⟨_, _, pqValidatorRegistrations_block_1056 (by simp) h⟩
  obtain ⟨k, C, h60⟩ := h60
  have h62 := pqValidatorRegistrations_block_1060 (by simp) h60
  obtain ⟨hn, hN⟩ := syN_spec σ I
  generalize hnn : (syN σ I).toNat = n at hn hN ⊢
  rw [hN] at h62
  obtain ⟨mem', aw', k', C', hm, h137⟩ := sys_loop (fork := fork) σ I (syHead σ I) (syTail σ I) n hn n 0 _ _ _ _
    (by omega) (fun j hj => by omega) h62
  have hR := sys_read hn hm
  by_cases he : UInt256.eq (syTail σ I) (syHead σ I + UInt256.ofNat n) ≠ UInt256.ofNat 0
  · have h155 := pqValidatorRegistrations_block_1137_taken (by simp) he h137
    refine ⟨fun hp => ?_, fun hp => static_1155 (by simp) hp h155⟩
    obtain ⟨_, _, h66⟩ := pqValidatorRegistrations_block_1155 (by simp) hp h155
    have hz := sys_tail hp h66
    have hM : syMap2 σ I = sstoreAccountMap I.codeOwner (sstoreAccountMap I.codeOwner σ (UInt256.ofNat 2) ⟨0⟩)
        (UInt256.ofNat 3) ⟨0⟩ := by
      unfold syMap2; rw [hN, if_pos he]
    rw [← hM, hR] at hz
    exact hz
  · have h147 := pqValidatorRegistrations_block_1137_fallthrough (by simp) (not_not.mp he) h137
    refine ⟨fun hp => ?_, fun hp => static_1147 (by simp) hp h147⟩
    obtain ⟨_, _, h66⟩ := pqValidatorRegistrations_block_1147 (by simp) hp h147
    have hz := sys_tail hp h66
    have hM : syMap2 σ I = sstoreAccountMap I.codeOwner σ (UInt256.ofNat 2) (syHead σ I + UInt256.ofNat n) := by
      unfold syMap2; rw [hN, if_neg he]
    rw [← hM, hR] at hz
    exact hz

end LeanXMSS.PQValidatorRegistrations
