import LeanXMSS.PQValidatorRegistrations.TraceVPass

/-!
# The verifier of `PQValidatorRegistrations`: the leaf, the authentication path, the root check
(pc 859–954), and the whole verifier (`trace_verify`)

`TracePath.lean` with the input `vC ee`: the siblings of the path are calldata `1438 + 18 lvl`
(`C[1390 + 18 lvl]`), the root of the key calldata `48 .. 65` (`C[0 : 18]`).  The verifier
accepts at pc 955 (where the contract goes on to its storage writes) and rejects at the revert of
pc 1293.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach LeanXMSS.Model
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

theorem hdr859 (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (mem : ByteArray) :
    Hdr (vP ee) (pqValidatorRegistrations_block_859_memory (mem := mem) (x4 := pWV ee)) := by
  have k33 : ∀ t < 32, wbyte (UInt256.ofNat 8589934592) t = if t = 27 then 2 else 0 := by
    unfold wbyte; decide +kernel
  intro t ht
  unfold pqValidatorRegistrations_block_859_memory
  rw [mb_wword, u256_zero_toNat', if_pos (by omega), Nat.sub_zero, wbyte_lor, k33 t ht,
    wbyte_shl _ 112 14 t rfl (by norm_num) ht, bufL_getD _ (vP_len ee hsz) _ _ _ _ _ (by omega),
    lit_toNat 52 (by norm_num)]
  by_cases h18 : t < 18
  · rw [if_neg (by omega), if_pos (by omega), if_pos h18, Nat.zero_or, u8_cdl _ _ _ (by omega),
      vP_getD ee hsz _ h18]
    congr 1; omega
  · rw [if_neg (show ¬ t + 14 < 32 by omega), if_neg h18, Nat.or_zero]
    by_cases h27 : t = 27
    · subst h27; rfl
    · rw [if_neg h27]
      split_ifs <;> first | rfl | omega | simp

/-- The sibling at level `lvl` is calldata `1438 + 18 lvl`. -/
theorem pathSib_vC (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) (lvl : Nat) (hlvl : lvl < 32) :
    pathSib (vC ee) lvl = sl ee.calldata.toList (1438 + 18 * lvl) (1438 + 18 * lvl + 18) := by
  rw [pathSib, vIn_sl _ (cd_len ee hsz) _ _ (by omega) (by omega) (by omega)]
  congr 1 <;> ring

/-- **The read of a path round** (pc 880) and the header it keeps. -/
theorem path_readV (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) {P : Bytes} (hP : P.length = 18)
    {m : ByteArray} (hm : Hdr P m) (lvl n : Nat) (hlvl : lvl < 32) (hn : n < 2 ^ 32) (node : UInt256)
    (nt : Bytes) (hv : wtop node nt) (hvl : nt.length = 18) :
    (pqValidatorRegistrations_block_880_taken_memory (ee := ee) (mem := m) (x0 := UInt256.ofNat (lvl + 1))
        (x1 := UInt256.ofNat n) (x2 := node)).readWithPadding 0 76 =
      bs (P ++ adrs 2 0 (lvl + 1) (n / 2) ++ kids n nt (pathSib (vC ee) lvl)) ∧
    Hdr P (pqValidatorRegistrations_block_880_taken_memory (ee := ee) (mem := m) (x0 := UInt256.ofNat (lvl + 1))
        (x1 := UInt256.ofNat n) (x2 := node)) := by
  have hl := cd_len ee hsz
  have hA : (UInt256.ofNat 1420 + UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat (lvl + 1))).toNat =
      1438 + 18 * lvl := by
    rw [mul_lit _ _ (by omega) (by omega) (by omega), add_lit _ _ (by omega), lit_toNat _ (by omega)]; ring
  have hsrc : 1438 + 18 * lvl + 18 ≤ ee.calldata.size := by omega
  have hw1 : ∀ t < 8, UInt8.ofNat (wbyte (UInt256.lor (UInt256.shiftLeft (UInt256.ofNat (lvl + 1)) (UInt256.ofNat 224))
      (UInt256.shiftLeft (UInt256.shiftRight (UInt256.ofNat n) (UInt256.ofNat 1)) (UInt256.ofNat 192))) t) =
      (P ++ adrs 2 0 (lvl + 1) (n / 2)).getD (32 + t) 0 := by
    intro t ht; rw [shr1_lit _ hn]; exact w1_byte P hP _ _ t (by omega) (by omega) ht
  have hlen : (adrs 2 0 (lvl + 1) (n / 2)).length = 22 := by simp [adrs, be_length]
  have hsl : (pathSib (vC ee) lvl).length = 18 := by
    rw [pathSib_vC ee hsz lvl hlvl, sl_length' _ _ _ (by omega)]; omega
  have hsib : ∀ j < 18, mb ee.calldata (1438 + 18 * lvl + j) = (pathSib (vC ee) lvl).getD j 0 := by
    intro j hj; rw [pathSib_vC ee hsz lvl hlvl, getD_sl, if_pos (by omega), mb_eq_getD]
  have hhdr : ∀ o < 32, (P ++ adrs 2 0 (lvl + 1) (n / 2)).getD o 0 = (P ++ adrs 2 0 0 0).getD o 0 := by
    intro o ho
    rw [bufL_getD _ hP _ _ _ _ _ (by omega), bufL_getD _ hP _ _ _ _ _ (by omega)]
    split_ifs <;> rfl
  unfold pqValidatorRegistrations_block_880_taken_memory
  rw [land1_lit _ hn]
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · rw [hpar, show (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 0))).toNat = 40
        from rfl, show (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 0))).toNat = 58
        from rfl, hA, show (UInt256.ofNat 32).toNat = 32 from rfl, show (UInt256.ofNat 18).toNat = 18 from rfl]
    refine ⟨?_, ?_⟩
    · apply read_eq_bs _ _ _ _ (by simp [hP, hlen, hvl, hsl, kids, hpar])
      intro o ho
      simp only [kids, hpar, show ¬ (0 : Nat) = 1 by omega, if_false]
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword, Nat.zero_add,
        ← List.append_assoc, getD_app, List.length_append, List.length_append, hP, hlen, hvl, getD_app,
        List.length_append, hP, hlen]
      by_cases h58 : 58 ≤ o
      · simp (disch := omega) only [if_pos, if_neg]
        rw [hsib _ (by omega)]
      · by_cases h40 : 40 ≤ o
        · simp (disch := omega) only [if_pos, if_neg]
          rw [wtop_u8 hv _ (by omega)]
        · by_cases h32 : 32 ≤ o
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hw1 (o - 32) (by omega), show 32 + (o - 32) = o by omega]
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hm o (by omega), hhdr o (by omega)]
    · intro o ho
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword]
      simp (disch := omega) only [if_neg]
      exact hm o ho
  · rw [hpar, show (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 1))).toNat = 58
        from rfl, show (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 1))).toNat = 40
        from rfl, hA, show (UInt256.ofNat 32).toNat = 32 from rfl, show (UInt256.ofNat 18).toNat = 18 from rfl]
    refine ⟨?_, ?_⟩
    · apply read_eq_bs _ _ _ _ (by simp [hP, hlen, hvl, hsl, kids, hpar])
      intro o ho
      simp only [kids, hpar, if_true]
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword, Nat.zero_add,
        ← List.append_assoc, getD_app, List.length_append, List.length_append, hP, hlen, hsl, getD_app,
        List.length_append, hP, hlen]
      by_cases h58 : 58 ≤ o
      · simp (disch := omega) only [if_pos, if_neg]
        rw [wtop_u8 hv _ (by omega)]
      · by_cases h40 : 40 ≤ o
        · simp (disch := omega) only [if_pos, if_neg]
          rw [hsib _ (by omega)]
        · by_cases h32 : 32 ≤ o
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hw1 (o - 32) (by omega), show 32 + (o - 32) = o by omega]
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hm o (by omega), hhdr o (by omega)]
    · intro o ho
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword]
      simp (disch := omega) only [if_neg]
      exact hm o ho

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
  {rd : ByteArray}

local notation "VReach" => GReach pqValidatorRegistrationsBytecode fork ee g s0 σ rd

/-- The authentication path (pc 880), after `lvl` of its 32 rounds. -/
theorem path_loopV (hsz : ee.calldata.size = 2014) {m0 : ByteArray} {node0 : UInt256} (R : List UInt256)
    (hR : R.length ≤ 8) (hm0 : Hdr (vP ee) m0) (hn0 : wtop node0 (theLeaf (vC ee)))
    (h0 : VReach 880 (UInt256.ofNat 1 :: eWV ee :: node0 :: R) m0) (lvl : Nat) (hlvl : lvl ≤ 32) :
    (lvl < 32 → ∃ m node, Hdr (vP ee) m ∧
      wtop node (fold (vP ee) (vE ee) (theLeaf (vC ee)) (sl (vC ee) 1390 1966) lvl) ∧
      VReach 880 (UInt256.ofNat (lvl + 1) :: UInt256.ofNat (vE ee / 2 ^ lvl) :: node :: R) m) ∧
    (lvl = 32 → ∃ m node, wtop node (reached (vC ee)) ∧
      VReach 942 (UInt256.ofNat 33 :: UInt256.ofNat (vE ee / 2 ^ 32) :: node :: R) m) := by
  have hP := vP_len ee hsz
  have he := leafIdx_lt (vC ee)
  induction lvl with
  | zero =>
    refine ⟨fun _ => ⟨m0, node0, hm0, hn0, ?_⟩, fun h => by omega⟩
    simpa only [Nat.zero_add, pow_zero, Nat.div_one] using h0
  | succ lvl ih =>
    obtain ⟨m, node, hm, hw, aw, k, C0, h⟩ := (ih (by omega)).1 (by omega)
    have hn : vE ee / 2 ^ lvl < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) he
    obtain ⟨pr, hdr⟩ := path_readV ee hsz hP hm lvl _ (by omega) hn node _ hw
      (fold_length _ _ _ _ (theLeaf_length _) _)
    have hk := wtop_kec (a := (⟨0⟩ : UInt256)) (n := UInt256.ofNat 76) pr
    rw [← fold_succ_eq _ lvl (by omega)] at hk
    have e1 : UInt256.ofNat 1 + UInt256.ofNat (lvl + 1) = UInt256.ofNat (lvl + 1 + 1) := by
      rw [add_lit _ _ (by omega)]; congr 1; ring
    have e2 : UInt256.shiftRight (UInt256.ofNat (vE ee / 2 ^ lvl)) (UInt256.ofNat 1) =
        UInt256.ofNat (vE ee / 2 ^ (lvl + 1)) := by
      rw [shr1_lit _ hn, Nat.div_div_eq_div_mul, ← pow_succ]
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have hc : UInt256.xor (UInt256.ofNat 33) (UInt256.ofNat 1 + UInt256.ofNat (lvl + 1)) ≠ UInt256.ofNat 0 := by
        intro hx
        have hh := congrArg UInt256.toNat (u256_xor_eq_zero hx)
        rw [e1, lit_toNat _ (by omega), lit_toNat _ (by omega)] at hh; omega
      obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_880_taken_packed (by simp; omega) hc h
      have hst : pqValidatorRegistrations_block_880_taken_stack (ee := ee) (mem := m) (x0 := UInt256.ofNat (lvl + 1))
          (x1 := UInt256.ofNat (vE ee / 2 ^ lvl)) (x2 := node) (R := R) =
          UInt256.ofNat (lvl + 1 + 1) :: UInt256.ofNat (vE ee / 2 ^ (lvl + 1)) ::
            keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (pqValidatorRegistrations_block_880_taken_memory (ee := ee)
              (mem := m) (x0 := UInt256.ofNat (lvl + 1)) (x1 := UInt256.ofNat (vE ee / 2 ^ lvl)) (x2 := node)) :: R := by
        unfold pqValidatorRegistrations_block_880_taken_stack
        exact congrArg₂ List.cons e1 (congrArg₂ List.cons e2 rfl)
      rw [hst] at h'
      exact ⟨_, _, hdr, hk, aw', k', C', h'⟩
    · obtain rfl : lvl = 31 := by omega
      have hc : UInt256.xor (UInt256.ofNat 33) (UInt256.ofNat 1 + UInt256.ofNat (31 + 1)) = UInt256.ofNat 0 := by
        rw [e1]; exact u256_xor_self _
      obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_880_fallthrough_packed (by simp; omega) hc h
      have hst : pqValidatorRegistrations_block_880_fallthrough_stack (ee := ee) (mem := m) (x0 := UInt256.ofNat (31 + 1))
          (x1 := UInt256.ofNat (vE ee / 2 ^ 31)) (x2 := node) (R := R) =
          UInt256.ofNat 33 :: UInt256.ofNat (vE ee / 2 ^ 32) ::
            keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (pqValidatorRegistrations_block_880_taken_memory (ee := ee)
              (mem := m) (x0 := UInt256.ofNat (31 + 1)) (x1 := UInt256.ofNat (vE ee / 2 ^ 31)) (x2 := node)) :: R := by
        unfold pqValidatorRegistrations_block_880_fallthrough_stack
        exact congrArg₂ List.cons e1 (congrArg₂ List.cons e2 rfl)
      rw [hst] at h'
      exact ⟨_, _, hk, aw', k', C', h'⟩

/-- **The tail of the verifier**, from the end of the chain loop (pc 859): on to pc 955 when the
path reaches the root of the key, revert otherwise. -/
theorem trace_tailV (hsz : ee.calldata.size = 2014) {m : ByteArray} (kw : UInt256) (R : List UInt256)
    (hR : R.length ≤ 4) (hm : Inv (vP ee) (vE ee) (vEnds ee 72) m)
    (hr : VReach 859 (UInt256.ofNat 72 :: UInt256.ofNat 1296 :: kw :: eWV ee :: pWV ee :: R) m) :
    (reached (vC ee) = pkRoot (vC ee) → ∃ m', VReach 955 R m') ∧
    (reached (vC ee) ≠ pkRoot (vC ee) → RDrev fork pqValidatorRegistrationsBytecode g s0) := by
  have hP := vP_len ee hsz
  obtain ⟨aw, k, C0, h⟩ := hr
  obtain ⟨aw1, k1, C1, h1⟩ := pqValidatorRegistrations_block_859_packed (by simp; omega) h
  unfold pqValidatorRegistrations_block_859_stack at h1
  have hleaf : wtop (keccakWord (UInt256.ofNat 240) (UInt256.ofNat 1336) m) (theLeaf (vC ee)) :=
    wtop_kec (by rw [lit_toNat _ (by norm_num), lit_toNat _ (by norm_num)]
                 exact read_leaf hm hP (ends_length _ _ _ _ (vV_len ee hsz) 72 le_rfl))
  obtain ⟨m', node, hw, aw2, k2, C2, h2⟩ :=
    (path_loopV hsz R (by omega) (hdr859 ee hsz m) hleaf ⟨aw1, k1, C1, h1⟩ 32 le_rfl).2 rfl
  have hroot : wtop (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 48).toNat 32))
      (pkRoot (vC ee)) := by
    rw [lit_toNat 48 (by norm_num), pkRoot, vIn_sl _ (cd_len ee hsz) _ _ (by omega) (by omega) (by omega)]
    exact wtop_cdlw ee 48
  have hiff := shr_xor_zero_iff hroot hw (sl_length' _ _ _ (by rw [vC_len ee hsz]; omega)) (th_length _ _ _)
  refine ⟨fun hacc => ?_, fun hrej => ?_⟩
  · obtain ⟨aw3, k3, C3, h3⟩ := pqValidatorRegistrations_block_942_fallthrough_packed (by simp; omega)
      (hiff.mpr hacc.symm) h2
    exact ⟨_, aw3, k3, C3, h3⟩
  · obtain ⟨aw3, k3, C3, h3⟩ := pqValidatorRegistrations_block_942_taken_packed (by simp; omega)
      (fun hc => hrej (hiff.mp hc).symm) h2
    exact pqValidatorRegistrations_block_1293 (by simp [pqValidatorRegistrations_block_942_taken_stack]; omega) h3

end

/-! ## The verifier -/

/-- **The verifier of the registration contract follows the model**: from pc 231, with any
memory and a stack tail `R`, it reaches pc 955 with the same tail when `Model.accepts` holds of
`vInput` of the calldata, and reverts when it does not. -/
theorem trace_verify {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ} {R : List UInt256}
    (hR : R.length ≤ 4) (hsz : ee.calldata.size = 2014)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 231) R mem aw rdata σ k C) :
    (Model.accepts (vInput ee.calldata.toList) = true →
      ∃ mem' aw' k' C', RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 955) R mem' aw' rdata σ k' C') ∧
    (Model.accepts (vInput ee.calldata.toList) = false → RDrev fork pqValidatorRegistrationsBytecode g s0) := by
  obtain ⟨aw1, k1, C1, h376⟩ := trace_msg hR hsz h
  by_cases hd : digitSum (dig (vC ee)) = 147
  · obtain ⟨aw2, k2, C2, h525⟩ := trace_to_loopV hR hsz h376 hd
    obtain ⟨m, hm, hr⟩ := (loopV hsz (kwV ee mem) (wtop_digestV ee mem hsz) (eWV ee :: pWV ee :: R)
      (by simp; omega) (mem525 ee mem) (inv_mem525 ee hsz mem) ⟨aw2, k2, C2, h525⟩ 18 le_rfl).2 rfl
    obtain ⟨tacc, trej⟩ := trace_tailV hsz (kwV ee mem) R hR hm hr
    by_cases hroot : reached (vC ee) = pkRoot (vC ee)
    · refine ⟨fun _ => ?_, fun hf => ?_⟩
      · obtain ⟨m', aw', k', C', h'⟩ := tacc hroot
        exact ⟨m', aw', k', C', h'⟩
      · exfalso
        have : Model.accepts (vInput ee.calldata.toList) = true := by
          simp [Model.accepts, vC] at hd hroot ⊢; exact ⟨hd, hroot⟩
        rw [hf] at this; exact Bool.false_ne_true this
    · refine ⟨fun ht => ?_, fun _ => trej hroot⟩
      exfalso
      simp [Model.accepts, vC] at ht hroot; exact hroot ht.2
  · refine ⟨fun ht => ?_, fun _ => trace_codeword_failV hR hsz h376 hd⟩
    exfalso
    simp [Model.accepts, vC] at ht hd; exact hd ht.1

end LeanXMSS.PQValidatorRegistrations
