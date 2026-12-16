import LeanXMSS.Verifier.TracePath
import LeanXMSS.PQValidatorRegistrations.VerifyModel
import LeanXMSS.PQValidatorRegistrations.RuntimeBlocks_002
import LeanXMSS.PQValidatorRegistrations.RuntimeBlocks_003
import LeanXMSS.PQValidatorRegistrations.RuntimeBlocks_004
import LeanXMSS.PQValidatorRegistrations.RuntimeBlocks_005

/-!
# The verifier of `PQValidatorRegistrations`: the blocks of the chain loop (pc 525–858)

The verifier of this bytecode is the one of `LeanXMSS/Verifier/` from its pc 210 on, at pc + 264, with
its calldata loads at + 48.  `TraceChain.lean` states its chain lemmas over the parent bytecode;
here they are restated over any bytecode `code` and any return data `rd` (`GReach`, `GHashBlock`,
`GTestBlock`, `GHeadBlock`: LIBRARY CANDIDATE, they are contract-independent), and instantiated with
the block summaries of `RuntimeBlocks_*.lean` of this directory.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach LeanXMSS.Model
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

section
variable (code : ByteArray) (fork : Ethereum.Fork) (ee : ExecutionEnv) (g : Sat256) (s0 : State)
  (σ : AccountMap) (rd : ByteArray)

-- LIBRARY CANDIDATE
/-- A cursor of `code` at `pc`, with any gas counters and active words. -/
def GReach (pc : Nat) (stk : List UInt256) (m : ByteArray) : Prop :=
  ∃ aw k C, RD fork code ee g s0 (UInt256.ofNat pc) stk m aw rd σ k C

-- LIBRARY CANDIDATE
/-- A hash block from `pcIn` to `pcOut` on the buffer at `B`. -/
def GHashBlock (pcIn pcOut B : Nat) : Prop :=
  ∀ (v x : UInt256) (R : List UInt256) (m : ByteArray), R.length ≤ 16 →
    GReach code fork ee g s0 σ rd pcIn (v :: x :: R) m →
    GReach code fork ee g s0 σ rd pcOut
      (keccakWord (UInt256.ofNat B) (UInt256.ofNat 58) (hmem m v x B) :: x :: R) (hmem m v x B)

-- LIBRARY CANDIDATE
/-- A test block from `pcIn`: to `pcT` when `c & x2 ≠ 0`, else to `pcF`. -/
def GTestBlock (pcIn pcT pcF c : Nat) : Prop :=
  ∀ (x0 x1 x2 : UInt256) (R : List UInt256) (m : ByteArray), R.length ≤ 16 →
    GReach code fork ee g s0 σ rd pcIn (x0 :: x1 :: x2 :: R) m →
    (UInt256.land (UInt256.ofNat c) x2 ≠ UInt256.ofNat 0 →
      GReach code fork ee g s0 σ rd pcT (x0 :: x1 :: x2 :: R) m) ∧
    (UInt256.land (UInt256.ofNat c) x2 = UInt256.ofNat 0 →
      GReach code fork ee g s0 σ rd pcF (x0 :: x1 :: x2 :: R) m)

-- LIBRARY CANDIDATE
/-- A chain head from `pcIn`: store the end `w` at `off + ptr`, load the value at `ld + ptr`,
count, and go to `pcT` when the next digit is 3, else to `pcF`. -/
def GHeadBlock (pcIn pcT pcF c3 off ld : Nat) : Prop :=
  ∀ (w : UInt256) (i : Nat) (d th : UInt256) (ptr : Nat) (R : List UInt256) (m : ByteArray),
    R.length ≤ 16 → i < 100 → ptr < 2000 →
    GReach code fork ee g s0 σ rd pcIn (w :: UInt256.ofNat i :: d :: th :: UInt256.ofNat ptr :: R) m →
    (UInt256.land (UInt256.ofNat c3) th ≠ UInt256.ofNat 0 →
      GReach code fork ee g s0 σ rd pcT
        (cdlw ee (ld + ptr) :: UInt256.ofNat (i + 1) :: d :: th :: UInt256.ofNat ptr :: R)
        (w.toByteArray.write 0 m (off + ptr) 32)) ∧
    (UInt256.land (UInt256.ofNat c3) th = UInt256.ofNat 0 →
      GReach code fork ee g s0 σ rd pcF
        (cdlw ee (ld + ptr) :: UInt256.ofNat (i + 1) :: d :: th :: UInt256.ofNat ptr :: R)
        (w.toByteArray.write 0 m (off + ptr) 32))

end

section
variable {code : ByteArray} {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
  {σ : AccountMap} {rd : ByteArray}
variable {P : Bytes} {e : Nat} {E : Bytes}

-- LIBRARY CANDIDATE
/-- The hash path of a chain from position `q < 3` (`walk` of `TraceChain.lean`). -/
theorem gwalk {pZ pY pX pE : Nat} (hZ : GHashBlock code fork ee g s0 σ rd pZ pY 160)
    (hY : GHashBlock code fork ee g s0 σ rd pY pX 80) (hX : GHashBlock code fork ee g s0 σ rd pX pE 0)
    (hP : P.length = 18) (q : Nat) (hq : q < 3) (i : Nat) (hi : i < 256) (R : List UInt256)
    (hR : R.length ≤ 16) (v : UInt256) (vt : Bytes) (hv : wtop v vt) (hvl : vt.length = 18)
    (m : ByteArray) (hm : Inv P e E m)
    (hr : GReach code fork ee g s0 σ rd (if q = 0 then pZ else if q = 1 then pY else pX)
      (v :: UInt256.ofNat i :: R) m) :
    ∃ w m', GReach code fork ee g s0 σ rd pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
      wtop w (chainFrom P e i q vt) := by
  have sX : ∀ v vt m, wtop v vt → vt.length = 18 → Inv P e E m →
      GReach code fork ee g s0 σ rd pX (v :: UInt256.ofNat i :: R) m →
      ∃ w m', GReach code fork ee g s0 σ rd pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
        wtop w (chainFrom P e i 2 vt) := by
    intro v vt m hv hvl hm hr
    obtain ⟨h1, h2⟩ := hash_mem hm hP 0 2 (by omega) i hi v vt hv hvl
    refine ⟨_, _, hX v _ R m hR hr, h1, ?_⟩
    rw [chainFrom_lt _ _ _ _ _ (by omega), chainFrom_three]; exact h2
  have sY : ∀ v vt m, wtop v vt → vt.length = 18 → Inv P e E m →
      GReach code fork ee g s0 σ rd pY (v :: UInt256.ofNat i :: R) m →
      ∃ w m', GReach code fork ee g s0 σ rd pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
        wtop w (chainFrom P e i 1 vt) := by
    intro v vt m hv hvl hm hr
    obtain ⟨h1, h2⟩ := hash_mem hm hP 80 1 (by omega) i hi v vt hv hvl
    rw [chainFrom_lt _ _ _ _ _ (by omega)]
    exact sX _ _ _ h2 (th_length _ _ _) h1 (hY v _ R m hR hr)
  have sZ : ∀ v vt m, wtop v vt → vt.length = 18 → Inv P e E m →
      GReach code fork ee g s0 σ rd pZ (v :: UInt256.ofNat i :: R) m →
      ∃ w m', GReach code fork ee g s0 σ rd pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
        wtop w (chainFrom P e i 0 vt) := by
    intro v vt m hv hvl hm hr
    obtain ⟨h1, h2⟩ := hash_mem hm hP 160 0 (by omega) i hi v vt hv hvl
    rw [chainFrom_lt _ _ _ _ _ (by omega)]
    exact sY _ _ _ h2 (th_length _ _ _) h1 (hZ v _ R m hR hr)
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · exact sZ v vt m hv hvl hm (by simpa using hr)
  · exact sY v vt m hv hvl hm (by simpa using hr)
  · exact sX v vt m hv hvl hm (by simpa using hr)

-- LIBRARY CANDIDATE
/-- A chain whose digit is not 3 (`chain_core` of `TraceChain.lean`). -/
theorem gchain_core {pT2 pT1 pZ pY pX pE c2 c1 : Nat}
    (hT2 : GTestBlock code fork ee g s0 σ rd pT2 pX pT1 c2)
    (hT1 : GTestBlock code fork ee g s0 σ rd pT1 pY pZ c1)
    (hZ : GHashBlock code fork ee g s0 σ rd pZ pY 160) (hY : GHashBlock code fork ee g s0 σ rd pY pX 80)
    (hX : GHashBlock code fork ee g s0 σ rd pX pE 0) (hc2 : c2 < 256) (hc1 : c1 < 256)
    (hP : P.length = 18) (q : Nat) (hq : q < 3) (d : UInt256)
    (hd2 : c2 &&& d.toNat ≠ 0 ↔ q = 2) (hd1 : q ≠ 2 → (c1 &&& d.toNat ≠ 0 ↔ q = 1))
    (i : Nat) (hi : i < 256) (R : List UInt256) (hR : R.length ≤ 15) (v : UInt256) (vt : Bytes)
    (hv : wtop v vt) (hvl : vt.length = 18) (m : ByteArray) (hm : Inv P e E m)
    (hr : GReach code fork ee g s0 σ rd pT2 (v :: UInt256.ofNat i :: d :: R) m) :
    ∃ w m', GReach code fork ee g s0 σ rd pE (w :: UInt256.ofNat i :: d :: R) m' ∧ Inv P e E m' ∧
      wtop w (chainFrom P e i q vt) := by
  have hR' : (d :: R).length ≤ 16 := by simp; omega
  have go := gwalk hZ hY hX hP q hq i hi (d :: R) hR' v vt hv hvl m hm
  obtain ⟨t2, f2⟩ := hT2 v (UInt256.ofNat i) d R m (by omega) hr
  by_cases h2 : q = 2
  · refine go ?_
    rw [if_neg (by omega), if_neg (by omega)]
    exact t2 ((land_ne_zero_iff _ hc2 _).mpr (hd2.mpr h2))
  · have r1 := f2 (by
      by_contra hc; exact h2 (hd2.mp ((land_ne_zero_iff _ hc2 _).mp hc)))
    obtain ⟨t1, f1⟩ := hT1 v (UInt256.ofNat i) d R m (by omega) r1
    by_cases h1 : q = 1
    · refine go ?_
      rw [if_neg (by omega), if_pos h1]
      exact t1 ((land_ne_zero_iff _ hc1 _).mpr ((hd1 h2).mpr h1))
    · refine go ?_
      rw [if_pos (by omega)]
      exact f1 (by by_contra hc; exact h1 ((hd1 h2).mp ((land_ne_zero_iff _ hc1 _).mp hc)))

-- LIBRARY CANDIDATE
/-- A chain of a pass (`chain_full` of `TracePass.lean`). -/
theorem gchain_full {pT2 pT1 pZ pY pX pE : Nat} (j : Nat) (hj : j < 4)
    (hT2 : GTestBlock code fork ee g s0 σ rd pT2 pX pT1 (128 >>> (2 * j)))
    (hT1 : GTestBlock code fork ee g s0 σ rd pT1 pY pZ (64 >>> (2 * j)))
    (hZ : GHashBlock code fork ee g s0 σ rd pZ pY 160) (hY : GHashBlock code fork ee g s0 σ rd pY pX 80)
    (hX : GHashBlock code fork ee g s0 σ rd pX pE 0)
    (hP : P.length = 18) (d : UInt256) (hd : d.toNat < 256) (i : Nat) (hi : i < 256)
    (R : List UInt256) (hR : R.length ≤ 15) (v : UInt256) (vt : Bytes) (hv : wtop v vt)
    (hvl : vt.length = 18) (m : ByteArray) (hm : Inv P e E m)
    (hhead : (dq d.toNat j = 3 → GReach code fork ee g s0 σ rd pE (v :: UInt256.ofNat i :: d :: R) m) ∧
      (dq d.toNat j ≠ 3 → GReach code fork ee g s0 σ rd pT2 (v :: UInt256.ofNat i :: d :: R) m)) :
    ∃ w m', GReach code fork ee g s0 σ rd pE (w :: UInt256.ofNat i :: d :: R) m' ∧ Inv P e E m' ∧
      wtop w (chainFrom P e i (dq d.toNat j) vt) := by
  by_cases h3 : dq d.toNat j = 3
  · refine ⟨v, m, hhead.1 h3, hm, ?_⟩
    rw [h3, chainFrom_three]; exact hv
  · have hq := dq_lt d.toNat j
    exact gchain_core hT2 hT1 hZ hY hX (by have := Nat.shiftRight_le 128 (2 * j); omega)
      (by have := Nat.shiftRight_le 64 (2 * j); omega) hP (dq d.toNat j) (by omega) d
      (dt2 _ hd j hj h3) (fun h2 => dt1 _ hd j hj h3 h2) i hi R hR v vt hv hvl m hm (hhead.2 h3)

end

/-! ## The blocks of this bytecode -/

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
  {rd : ByteArray}

local notation "VHash" => GHashBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd
local notation "VTest" => GTestBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd
local notation "VHead" => GHeadBlock pqValidatorRegistrationsBytecode fork ee g s0 σ rd

theorem vhb568 : VHash 568 580 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_568_packed (by simp; omega) h

theorem vhb580 : VHash 580 593 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_580_packed (by simp; omega) h

theorem vhb593 : VHash 593 605 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_593_packed (by simp; omega) h

theorem vhb644 : VHash 644 656 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_644_packed (by simp; omega) h

theorem vhb656 : VHash 656 669 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_656_packed (by simp; omega) h

theorem vhb669 : VHash 669 681 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_669_packed (by simp; omega) h

theorem vhb720 : VHash 720 732 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_720_packed (by simp; omega) h

theorem vhb732 : VHash 732 745 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_732_packed (by simp; omega) h

theorem vhb745 : VHash 745 757 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_745_packed (by simp; omega) h

theorem vhb796 : VHash 796 808 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_796_packed (by simp; omega) h

theorem vhb808 : VHash 808 821 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_808_packed (by simp; omega) h

theorem vhb821 : VHash 821 833 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqValidatorRegistrations_block_821_packed (by simp; omega) h

theorem vtb552 : VTest 552 593 560 128 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_552_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_552_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb560 : VTest 560 580 568 64 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_560_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_560_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb628 : VTest 628 669 636 32 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_628_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_628_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb636 : VTest 636 656 644 16 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_636_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_636_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb704 : VTest 704 745 712 8 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_704_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_704_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb712 : VTest 712 732 720 4 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_712_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_712_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb780 : VTest 780 821 788 2 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_780_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_780_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb788 : VTest 788 808 796 1 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqValidatorRegistrations_block_788_taken_packed (by simp; omega) hc h,
    fun hc => pqValidatorRegistrations_block_788_fallthrough_packed (by simp; omega) hc h⟩

theorem vhd605 : VHead 605 681 628 16 280 160 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 160 + UInt256.ofNat ptr = UInt256.ofNat (160 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 280 + UInt256.ofNat ptr = UInt256.ofNat (280 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_605_taken_packed (by simp; omega) hc h
    unfold pqValidatorRegistrations_block_605_taken_stack pqValidatorRegistrations_block_605_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_605_fallthrough_packed (by simp; omega) hc h
    unfold pqValidatorRegistrations_block_605_fallthrough_stack
      pqValidatorRegistrations_block_605_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

theorem vhd681 : VHead 681 757 704 4 298 178 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 178 + UInt256.ofNat ptr = UInt256.ofNat (178 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 298 + UInt256.ofNat ptr = UInt256.ofNat (298 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_681_taken_packed (by simp; omega) hc h
    unfold pqValidatorRegistrations_block_681_taken_stack pqValidatorRegistrations_block_681_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_681_fallthrough_packed (by simp; omega) hc h
    unfold pqValidatorRegistrations_block_681_fallthrough_stack
      pqValidatorRegistrations_block_681_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

theorem vhd757 : VHead 757 833 780 1 316 196 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 196 + UInt256.ofNat ptr = UInt256.ofNat (196 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 316 + UInt256.ofNat ptr = UInt256.ofNat (316 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_757_taken_packed (by simp; omega) hc h
    unfold pqValidatorRegistrations_block_757_taken_stack pqValidatorRegistrations_block_757_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := pqValidatorRegistrations_block_757_fallthrough_packed (by simp; omega) hc h
    unfold pqValidatorRegistrations_block_757_fallthrough_stack
      pqValidatorRegistrations_block_757_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

end

end LeanXMSS.PQValidatorRegistrations
