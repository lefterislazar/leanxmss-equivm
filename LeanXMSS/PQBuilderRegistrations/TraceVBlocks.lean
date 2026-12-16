import LeanXMSS.Verifier.TracePath
import LeanXMSS.PQBuilderRegistrations.VerifyModel
import LeanXMSS.PQBuilderRegistrations.RuntimeBlocks_002
import LeanXMSS.PQBuilderRegistrations.RuntimeBlocks_003
import LeanXMSS.PQBuilderRegistrations.RuntimeBlocks_004
import LeanXMSS.PQBuilderRegistrations.RuntimeBlocks_005

/-!
# The verifier of `PQBuilderRegistrations`: the blocks of the chain loop (pc 523–856)

The verifier of this bytecode is the one of `LeanXMSS/Verifier/` from its pc 210 on, at pc + 262, with
its calldata loads of the signature at + 12.  `TraceChain.lean` states its chain lemmas over the parent bytecode;
here they are restated over any bytecode `code` and any return data `rd` (`GReach`, `GHashBlock`,
`GTestBlock`, `GHeadBlock`: LIBRARY CANDIDATE, they are contract-independent), and instantiated with
the block summaries of `RuntimeBlocks_*.lean` of this directory.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach LeanXMSS.Model
open pqBuilderRegistrationsBlocks

namespace LeanXMSS.PQBuilderRegistrations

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

local notation "VHash" => GHashBlock pqBuilderRegistrationsBytecode fork ee g s0 σ rd
local notation "VTest" => GTestBlock pqBuilderRegistrationsBytecode fork ee g s0 σ rd
local notation "VHead" => GHeadBlock pqBuilderRegistrationsBytecode fork ee g s0 σ rd

theorem vhb566 : VHash 566 578 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_566_packed (by simp; omega) h

theorem vhb578 : VHash 578 591 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_578_packed (by simp; omega) h

theorem vhb591 : VHash 591 603 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_591_packed (by simp; omega) h

theorem vhb642 : VHash 642 654 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_642_packed (by simp; omega) h

theorem vhb654 : VHash 654 667 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_654_packed (by simp; omega) h

theorem vhb667 : VHash 667 679 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_667_packed (by simp; omega) h

theorem vhb718 : VHash 718 730 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_718_packed (by simp; omega) h

theorem vhb730 : VHash 730 743 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_730_packed (by simp; omega) h

theorem vhb743 : VHash 743 755 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_743_packed (by simp; omega) h

theorem vhb794 : VHash 794 806 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_794_packed (by simp; omega) h

theorem vhb806 : VHash 806 819 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_806_packed (by simp; omega) h

theorem vhb819 : VHash 819 831 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  exact pqBuilderRegistrations_block_819_packed (by simp; omega) h

theorem vtb550 : VTest 550 591 558 128 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_550_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_550_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb558 : VTest 558 578 566 64 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_558_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_558_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb626 : VTest 626 667 634 32 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_626_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_626_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb634 : VTest 634 654 642 16 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_634_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_634_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb702 : VTest 702 743 710 8 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_702_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_702_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb710 : VTest 710 730 718 4 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_710_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_710_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb778 : VTest 778 819 786 2 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_778_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_778_fallthrough_packed (by simp; omega) hc h⟩

theorem vtb786 : VTest 786 806 794 1 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => pqBuilderRegistrations_block_786_taken_packed (by simp; omega) hc h,
    fun hc => pqBuilderRegistrations_block_786_fallthrough_packed (by simp; omega) hc h⟩

theorem vhd603 : VHead 603 679 626 16 280 124 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 124 + UInt256.ofNat ptr = UInt256.ofNat (124 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 280 + UInt256.ofNat ptr = UInt256.ofNat (280 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := pqBuilderRegistrations_block_603_taken_packed (by simp; omega) hc h
    unfold pqBuilderRegistrations_block_603_taken_stack pqBuilderRegistrations_block_603_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := pqBuilderRegistrations_block_603_fallthrough_packed (by simp; omega) hc h
    unfold pqBuilderRegistrations_block_603_fallthrough_stack
      pqBuilderRegistrations_block_603_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

theorem vhd679 : VHead 679 755 702 4 298 142 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 142 + UInt256.ofNat ptr = UInt256.ofNat (142 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 298 + UInt256.ofNat ptr = UInt256.ofNat (298 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := pqBuilderRegistrations_block_679_taken_packed (by simp; omega) hc h
    unfold pqBuilderRegistrations_block_679_taken_stack pqBuilderRegistrations_block_679_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := pqBuilderRegistrations_block_679_fallthrough_packed (by simp; omega) hc h
    unfold pqBuilderRegistrations_block_679_fallthrough_stack
      pqBuilderRegistrations_block_679_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

theorem vhd755 : VHead 755 831 778 1 316 160 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 160 + UInt256.ofNat ptr = UInt256.ofNat (160 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 316 + UInt256.ofNat ptr = UInt256.ofNat (316 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := pqBuilderRegistrations_block_755_taken_packed (by simp; omega) hc h
    unfold pqBuilderRegistrations_block_755_taken_stack pqBuilderRegistrations_block_755_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := pqBuilderRegistrations_block_755_fallthrough_packed (by simp; omega) hc h
    unfold pqBuilderRegistrations_block_755_fallthrough_stack
      pqBuilderRegistrations_block_755_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

end

end LeanXMSS.PQBuilderRegistrations
