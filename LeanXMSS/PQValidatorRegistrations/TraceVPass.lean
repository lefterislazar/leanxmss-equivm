import LeanXMSS.PQValidatorRegistrations.TraceVDigest

/-!
# The verifier of `PQValidatorRegistrations`: the 18 passes of the chain loop (pc 525–858)

`TracePass.lean` with the input `vC ee` and the calldata loads at + 48: the chain values of
the signature are calldata `142 + 18 n` (`C[94 + 18 n]`), `P` is calldata `66 .. 83`.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach LeanXMSS.Model
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

abbrev vP (ee : ExecutionEnv) : Bytes := param (vC ee)
abbrev vE (ee : ExecutionEnv) : Nat := leafIdx (vC ee)
abbrev vD (ee : ExecutionEnv) : Bytes := dig (vC ee)
abbrev vV (ee : ExecutionEnv) : Bytes := sl (vC ee) 94 1390
abbrev vEnds (ee : ExecutionEnv) (n : Nat) : Bytes := ends (vP ee) (vE ee) (vD ee) (vV ee) n
/-- The end of chain `n`. -/
abbrev vEnd (ee : ExecutionEnv) (n : Nat) : Bytes :=
  chainFrom (vP ee) (vE ee) n (digit (vD ee) n) (sl (vV ee) (18 * n) (18 * n + 18))

theorem vP_len (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) : (vP ee).length = 18 :=
  param_length _ (vC_len ee hsz)

theorem vV_len (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) : (vV ee).length = 1296 := by
  rw [sl_length' _ _ _ (by rw [vC_len ee hsz]; omega)]

/-- Byte `t` of `P` is calldata byte `66 + t`. -/
theorem vP_getD (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (t : Nat) (ht : t < 18) :
    (vP ee).getD t 0 = ee.calldata.toList.getD (66 + t) 0 := by
  unfold vP param
  rw [getD_sl, if_pos (by omega), vIn_getD _ (cd_len ee hsz) _ (by omega) (by omega)]
  congr 1; omega

/-! ## The memory at the head of the loop -/

theorem w0_byteV (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (pos t : Nat) (ht : t < 32) :
    UInt8.ofNat (wbyte (UInt256.lor (eWV ee) (pWV ee)) t) = (vP ee ++ adrs 0 (vE ee) 0 pos).getD t 0 := by
  have he := leafIdx_lt (vC ee)
  rw [wbyte_lor, wbyte_ofNat _ _ (leafIdx_lt256 _), wbyte_shl _ 112 14 t rfl (by norm_num) ht,
    bufL_getD _ (vP_len ee hsz) _ _ _ _ _ (by omega), lit_toNat 52 (by norm_num)]
  by_cases h18 : t < 18
  · rw [if_pos (by omega), div_big _ _ he (by omega), if_pos h18, Nat.zero_mod, Nat.zero_or,
      u8_cdl _ _ _ (by omega), vP_getD ee hsz _ h18]
    congr 1; omega
  · rw [if_neg (by omega), if_neg h18, Nat.or_zero]
    by_cases h28 : t < 28
    · rw [div_big _ _ he (by omega), Nat.zero_mod]
      split_ifs <;> rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), u8_ofNat_mod]

theorem wleaf_byteV (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (t : Nat) (ht : t < 32) :
    UInt8.ofNat (wbyte (UInt256.lor (UInt256.ofNat 4294967296) (UInt256.lor (eWV ee) (pWV ee))) t)
      = (vP ee ++ adrs 1 (vE ee) 0 0).getD t 0 := by
  have h0 := w0_byteV ee hsz 0 t ht
  have k32 : ∀ t < 32, wbyte (UInt256.ofNat 4294967296) t = if t = 27 then 1 else 0 := by
    unfold wbyte; decide +kernel
  rw [wbyte_lor, k32 t ht]
  rw [bufL_getD _ (vP_len ee hsz) _ _ _ _ _ (by omega)] at h0 ⊢
  by_cases h27 : t = 27
  · subst h27
    simp only [if_true, show ¬ (27 < 18) by omega, show ¬ (27 < 27) by omega, if_false] at h0 ⊢
    have hb : wbyte (UInt256.lor (eWV ee) (pWV ee)) 27 = 0 := by
      rw [wbyte_lor, wbyte_ofNat _ _ (leafIdx_lt256 _), wbyte_shl _ 112 14 27 rfl (by norm_num) (by norm_num),
        div_big _ _ (leafIdx_lt _) (by norm_num), if_neg (by norm_num)]
      rfl
    rw [hb]; rfl
  · rw [if_neg h27, Nat.zero_or, h0]
    split_ifs <;> rfl

/-- **The invariant holds at the head of the loop**, with no ends written. -/
theorem inv_mem525 (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (mem : ByteArray) :
    Inv (vP ee) (vE ee) [] (mem525 ee mem) := by
  have hP := vP_len ee hsz
  obtain ⟨c2, c1, c0⟩ := wconst_bytes
  intro o ho
  simp only [prot, List.length_nil, Nat.add_zero] at ho
  unfold mem525 pqValidatorRegistrations_block_474_memory
  simp only [mb_wword, u256_zero_toNat', show (UInt256.ofNat 32).toNat = 32 from rfl,
    show (UInt256.ofNat 80).toNat = 80 from rfl, show (UInt256.ofNat 112).toNat = 112 from rfl,
    show (UInt256.ofNat 160).toNat = 160 from rfl, show (UInt256.ofNat 192).toNat = 192 from rfl,
    show (UInt256.ofNat 240).toNat = 240 from rfl, show (UInt256.ofNat 272).toNat = 272 from rfl,
    Nat.zero_add, Nat.sub_zero]
  unfold expB
  rcases ho with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
  · by_cases h32 : o < 32
    · simp (disch := omega) only [if_pos, if_neg]; exact w0_byteV ee hsz _ _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 0 _ 2 0 o (by omega) (by omega) (by norm_num) _ (fun t ht => by rw [c2 t ht]; rfl)
  · by_cases h32 : o < 112
    · simp (disch := omega) only [if_pos, if_neg]; exact w0_byteV ee hsz _ _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 0 _ 1 80 o (by omega) (by omega) (by norm_num) _ (fun t ht => by rw [c1 t ht]; rfl)
  · by_cases h32 : o < 192
    · simp (disch := omega) only [if_pos, if_neg]; exact w0_byteV ee hsz _ _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 0 _ 0 160 o (by omega) (by omega) (by norm_num) _ (fun t ht => by
        rw [c0 t (by omega)]; split_ifs <;> rfl)
  · by_cases h32 : o < 272
    · simp (disch := omega) only [if_pos, if_neg]; exact wleaf_byteV ee hsz _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 1 _ 0 240 o (by omega) (by omega) (by norm_num) _ (fun t ht => by
        rw [c0 t (by omega)]; split_ifs <;> rfl)

/-! ## The chain values -/

theorem hv_chainV (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (n : Nat) (hn : n < 72) :
    wtop (cdlw ee (142 + 18 * n)) (sl (vV ee) (18 * n) (18 * n + 18)) := by
  rw [sl_sl _ _ _ _ _ (by omega) (by omega), vIn_sl _ (cd_len ee hsz) _ _ (by omega) (by omega) (by omega),
    show 48 + (94 + 18 * n) = 142 + 18 * n by ring, show 48 + (94 + (18 * n + 18)) = 142 + 18 * n + 18 by ring]
  exact wtop_cdlw ee _

theorem hvl_chainV (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (n : Nat) (hn : n < 72) :
    (sl (vV ee) (18 * n) (18 * n + 18)).length = 18 := by
  rw [sl_length' _ _ _ (by rw [vV_len ee hsz]; omega)]; omega

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
  {rd : ByteArray}

local notation "VReach" => GReach pqValidatorRegistrationsBytecode fork ee g s0 σ rd

/-- **A head and the chain after it**: store end `n`, then chain `n + 1` (digit `j` of the byte). -/
theorem next_chainV (hsz : ee.calldata.size = 2014) {pcIn pT2 pT1 pZ pY pX pE off ld : Nat}
    (j : Nat) (hj : j < 4)
    (hH : GHeadBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd pcIn pE pT2 (64 >>> (2 * j)) off ld)
    (hT2 : GTestBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd pT2 pX pT1 (128 >>> (2 * j)))
    (hT1 : GTestBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd pT1 pY pZ (64 >>> (2 * j)))
    (hZ : GHashBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd pZ pY 160)
    (hY : GHashBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd pY pX 80)
    (hX : GHashBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd pX pE 0)
    (n ptr : Nat) (hn : n + 1 < 72) (hp : ptr < 2000) (hoff : off + ptr = 280 + 18 * n)
    (hld : ld + ptr = 142 + 18 * (n + 1)) (d th : UInt256) (hdl : d.toNat < 256)
    (hdig : digit (vD ee) (n + 1) = dq d.toNat j)
    (h3 : UInt256.land (UInt256.ofNat (64 >>> (2 * j))) th ≠ UInt256.ofNat 0 ↔ dq d.toNat j = 3)
    (R : List UInt256) (hR : R.length ≤ 10) (w : UInt256) (m : ByteArray)
    (hm : Inv (vP ee) (vE ee) (vEnds ee n) m) (hw : wtop w (vEnd ee n))
    (hr : VReach pcIn (w :: UInt256.ofNat n :: d :: th :: UInt256.ofNat ptr :: R) m) :
    ∃ w' m', VReach pE (w' :: UInt256.ofNat (n + 1) :: d :: th :: UInt256.ofNat ptr :: R) m' ∧
      Inv (vP ee) (vE ee) (vEnds ee (n + 1)) m' ∧ wtop w' (vEnd ee (n + 1)) := by
  have hP := vP_len ee hsz
  have hV := vV_len ee hsz
  have hm' := inv_next hV n (by omega) hm w hw
  obtain ⟨ht, hf⟩ := hH w n d th ptr R m (by omega) (by omega) hp hr
  rw [hoff, hld] at ht hf
  obtain ⟨w', m', r', i', t'⟩ := gchain_full (E := vEnds ee (n + 1)) j hj hT2 hT1 hZ hY hX hP d hdl (n + 1)
    (by omega) (th :: UInt256.ofNat ptr :: R) (by simp; omega) _ _ (hv_chainV ee hsz _ (by omega))
    (hvl_chainV ee hsz _ (by omega)) _ hm'
    ⟨fun hq => ht (h3.mpr hq), fun hq => hf (by by_contra hc; exact hq (h3.mp hc))⟩
  rw [← hdig] at t'
  exact ⟨w', m', r', i', t'⟩

/-- **One pass** of the chain loop, from pc 525 to the store of its last end (pc 833). -/
theorem passV (hsz : ee.calldata.size = 2014) (kw : UInt256) (hkw : wtop kw (vD ee)) (T : List UInt256)
    (hT : T.length ≤ 8) (p : Nat) (hp : p < 18) (m : ByteArray)
    (hm : Inv (vP ee) (vE ee) (vEnds ee (4 * p)) m)
    (hr : VReach 525 (UInt256.ofNat (4 * p) :: UInt256.ofNat (72 * p) :: kw :: T) m) :
    ∃ w d th m', VReach 833
        (w :: UInt256.ofNat (4 * p + 3) :: d :: th :: UInt256.ofNat (72 * p) :: kw :: T) m' ∧
      Inv (vP ee) (vE ee) (vEnds ee (4 * p + 3)) m' ∧ wtop w (vEnd ee (4 * p + 3)) := by
  have hP := vP_len ee hsz
  obtain ⟨aw, k, C0, h⟩ := hr
  set d := UInt256.byteAt (UInt256.shiftRight (UInt256.ofNat (4 * p)) (UInt256.ofNat 2)) kw with hd_def
  set th := UInt256.land d (UInt256.shiftRight d (UInt256.ofNat 1)) with hth_def
  have hdN : d.toNat = ((vD ee).getD p 0).toNat := by
    rw [hd_def, shr_four p (by omega), byteAt_toNat _ _ (by omega), hkw p hp]
  have hdl : d.toNat < 256 := by rw [hdN]; exact UInt8.toNat_lt _
  have hdig : ∀ j < 4, digit (vD ee) (4 * p + j) = dq d.toNat j := fun j hj => by
    rw [digit_four _ _ _ hj, hdN]
  have hthree : ∀ j < 4, (UInt256.land (UInt256.ofNat (64 >>> (2 * j))) th ≠ UInt256.ofNat 0 ↔
      dq d.toNat j = 3) := by
    intro j hj
    rw [land_ne_zero_iff _ (by have := Nat.shiftRight_le 64 (2 * j); omega), th_toNat]
    exact dt3 _ hdl j hj
  have hthree' : ∀ j < 4, (UInt256.land (UInt256.ofNat (64 >>> (2 * j))) th = UInt256.ofNat 0 ↔
      dq d.toNat j ≠ 3) := by
    intro j hj; have hh := hthree j hj; constructor
    · intro h0 h3; exact hh.mpr h3 h0
    · intro h3; by_contra hc; exact h3 (hh.mp hc)
  -- chain 0: the head is block 525
  have hh0 : (dq d.toNat 0 = 3 → VReach 605 (cdlw ee (142 + 18 * (4 * p)) :: UInt256.ofNat (4 * p) ::
        d :: th :: UInt256.ofNat (72 * p) :: kw :: T) m) ∧
      (dq d.toNat 0 ≠ 3 → VReach 552 (cdlw ee (142 + 18 * (4 * p)) :: UInt256.ofNat (4 * p) ::
        d :: th :: UInt256.ofNat (72 * p) :: kw :: T) m) := by
    have e1 : (UInt256.ofNat 142 + UInt256.ofNat (72 * p)).toNat = 142 + 18 * (4 * p) := by
      rw [add_lit _ _ (by omega), lit_toNat _ (by omega)]; ring
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨aw', k', C', h'⟩ :=
        pqValidatorRegistrations_block_525_taken_packed (by simp; omega) ((hthree 0 (by norm_num)).mpr h3) h
      unfold pqValidatorRegistrations_block_525_taken_stack at h'
      rw [e1] at h'
      exact ⟨aw', k', C', h'⟩
    · obtain ⟨aw', k', C', h'⟩ :=
        pqValidatorRegistrations_block_525_fallthrough_packed (by simp; omega) ((hthree' 0 (by norm_num)).mpr h3) h
      unfold pqValidatorRegistrations_block_525_fallthrough_stack at h'
      rw [e1] at h'
      exact ⟨aw', k', C', h'⟩
  obtain ⟨w0, m0, r0, i0, t0⟩ := gchain_full (E := vEnds ee (4 * p)) 0 (by norm_num) vtb552 vtb560 vhb568
    vhb580 vhb593 hP d hdl (4 * p) (by omega) _ (by simp; omega) _ _ (hv_chainV ee hsz _ (by omega))
    (hvl_chainV ee hsz _ (by omega)) m hm hh0
  rw [← hdig 0 (by norm_num), Nat.add_zero] at t0
  obtain ⟨w1, m1, r1, i1, t1⟩ := next_chainV hsz 1 (by norm_num) vhd605 vtb628 vtb636 vhb644 vhb656 vhb669
    (4 * p) (72 * p) (by omega) (by omega) (by omega) (by omega) d th hdl (hdig 1 (by norm_num))
    (hthree 1 (by norm_num)) _ (by simp; omega) w0 m0 i0 t0 r0
  obtain ⟨w2, m2, r2, i2, t2⟩ := next_chainV hsz 2 (by norm_num) vhd681 vtb704 vtb712 vhb720 vhb732 vhb745
    (4 * p + 1) (72 * p) (by omega) (by omega) (by omega) (by omega) d th hdl (hdig 2 (by norm_num))
    (hthree 2 (by norm_num)) _ (by simp; omega) w1 m1 i1 t1 r1
  obtain ⟨w3, m3, r3, i3, t3⟩ := next_chainV hsz 3 (by norm_num) vhd757 vtb780 vtb788 vhb796 vhb808 vhb821
    (4 * p + 2) (72 * p) (by omega) (by omega) (by omega) (by omega) d th hdl (hdig 3 (by norm_num))
    (hthree 3 (by norm_num)) _ (by simp; omega) w2 m2 i2 t2 r2
  exact ⟨w3, d, th, m3, r3, i3, t3⟩

/-- The passes `0 .. p - 1` of the chain loop: pc 525 at pass `p < 18`, or pc 859 after the last. -/
theorem loopV (hsz : ee.calldata.size = 2014) (kw : UInt256) (hkw : wtop kw (vD ee)) (T : List UInt256)
    (hT : T.length ≤ 8) (m0 : ByteArray) (hm0 : Inv (vP ee) (vE ee) [] m0)
    (h0 : VReach 525 (UInt256.ofNat 0 :: UInt256.ofNat 0 :: kw :: T) m0)
    (p : Nat) (hp : p ≤ 18) :
    (p < 18 → ∃ m, Inv (vP ee) (vE ee) (vEnds ee (4 * p)) m ∧
      VReach 525 (UInt256.ofNat (4 * p) :: UInt256.ofNat (72 * p) :: kw :: T) m) ∧
    (p = 18 → ∃ m, Inv (vP ee) (vE ee) (vEnds ee 72) m ∧
      VReach 859 (UInt256.ofNat 72 :: UInt256.ofNat 1296 :: kw :: T) m) := by
  induction p with
  | zero => exact ⟨fun _ => ⟨m0, hm0, h0⟩, fun h => by omega⟩
  | succ p ih =>
    obtain ⟨m, hm, hr⟩ := (ih (by omega)).1 (by omega)
    obtain ⟨w, d, th, m', ⟨aw, k, C, h⟩, hi, hw⟩ := passV hsz kw hkw T hT p (by omega) m hm hr
    have hV := vV_len ee hsz
    have hinv := inv_next hV (4 * p + 3) (by omega) hi w hw
    have e1 : UInt256.ofNat 1 + UInt256.ofNat (4 * p + 3) = UInt256.ofNat (4 * (p + 1)) := by
      rw [add_lit _ _ (by omega)]; congr 1; ring
    have e2 : UInt256.ofNat 72 + UInt256.ofNat (72 * p) = UInt256.ofNat (72 * (p + 1)) := by
      rw [add_lit _ _ (by omega)]; congr 1; ring
    have e3 : (UInt256.ofNat 334 + UInt256.ofNat (72 * p)).toNat = 280 + 18 * (4 * p + 3) := by
      rw [add_lit _ _ (by omega), lit_toNat _ (by omega)]; ring
    have hE : 4 * p + 3 + 1 = 4 * (p + 1) := by ring
    rw [hE] at hinv
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have hc : UInt256.xor (UInt256.ofNat 72) (UInt256.ofNat 1 + UInt256.ofNat (4 * p + 3)) ≠ UInt256.ofNat 0 := by
        intro hx
        have hh := congrArg UInt256.toNat (u256_xor_eq_zero hx)
        rw [e1, lit_toNat _ (by omega), lit_toNat _ (by omega)] at hh; omega
      obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_833_taken_packed (by simp; omega) hc h
      unfold pqValidatorRegistrations_block_833_taken_stack pqValidatorRegistrations_block_833_taken_memory at h'
      rw [e1, e2, e3] at h'
      exact ⟨_, hinv, aw', k', C', h'⟩
    · obtain rfl : p = 17 := by omega
      have hc : UInt256.xor (UInt256.ofNat 72) (UInt256.ofNat 1 + UInt256.ofNat (4 * 17 + 3)) = UInt256.ofNat 0 := by
        rw [e1]; exact u256_xor_self _
      obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_833_fallthrough_packed (by simp; omega) hc h
      unfold pqValidatorRegistrations_block_833_fallthrough_stack
        pqValidatorRegistrations_block_833_fallthrough_memory at h'
      rw [e1, e2, e3] at h'
      exact ⟨_, hinv, aw', k', C', h'⟩

end

end LeanXMSS.PQValidatorRegistrations
