import LeanXMSS.PQValidatorRegistrations.SourceStorage
import LeanXMSS.PQValidatorRegistrations.FeeModel
import Reasoning.Storage

/-!
# The specification: `fakeExponential` and `getFee`

`fakeExponential(1, e, 17)` returns `feeOf e n` when its loop stops after `n` iterations, that is
when `n` is the first iteration with `accum = 0` (`fakeExp_body`).  Its integers are the `toNat`
of the words of `fiter` (`FeeModel.lean`): every operation that wraps in the bytecode is written
`uint256(…)` in the source.  A loop that never stops has no derivation; the bytecode then runs
out of gas (`TraceFee.lean`).
-/

open Stele ABI Ethereum Reasoning.Theory LeanXMSS.Model

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

/-! ## Evaluation -/

section Eval
variable {cfg : Config} {st : Frame} {evm : EVM.State}

-- LIBRARY CANDIDATE: with the `evx_*` of `LeanXMSS/Verifier/SourceBasic.lean`
@[leanxmss_ev] theorem evx_gt (a b : Expr) :
    evalExpr? cfg st evm (.binary .gt a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .gt x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

-- LIBRARY CANDIDATE
@[leanxmss_ev] theorem evx_ge (a b : Expr) :
    evalExpr? cfg st evm (.binary .ge a b) =
      bind (evalExpr? cfg st evm a) (fun x => bind (evalExpr? cfg st evm b) (fun y => evalBinaryOp? .ge x y)) := by
  rw [evalExpr?] <;> first | rfl | simp

-- LIBRARY CANDIDATE
@[leanxmss_ev] theorem bo_gt (x y : Int) :
    evalBinaryOp? .gt (.int x) (.int y) = .ok (.bool (decide (x > y))) := rfl

-- LIBRARY CANDIDATE
@[leanxmss_ev] theorem bo_ge (x y : Int) :
    evalBinaryOp? .ge (.int x) (.int y) = .ok (.bool (decide (x ≥ y))) := rfl

end Eval

/-! ## The constants -/

@[leanxmss_ev] theorem const_EXCESS_INHIBITOR :
    constantValue? contract "EXCESS_INHIBITOR" = .ok (.int (2 ^ 256 - 1)) := rfl
@[leanxmss_ev] theorem const_EXCESS_PRE_FORK :
    constantValue? contract "EXCESS_PRE_FORK" = .ok (.int (2 ^ 256 - 2)) := rfl
@[leanxmss_ev] theorem const_PRE_FORK_FEE :
    constantValue? contract "PRE_FORK_FEE" = .ok (.int 500000000000000) := rfl
@[leanxmss_ev] theorem const_MIN_FEE : constantValue? contract "MIN_FEE" = .ok (.int 1) := rfl
@[leanxmss_ev] theorem const_TARGET_PER_BLOCK :
    constantValue? contract "TARGET_PER_BLOCK" = .ok (.int 512) := rfl
@[leanxmss_ev] theorem const_FEE_UPDATE_FRACTION :
    constantValue? contract "FEE_UPDATE_FRACTION" = .ok (.int 17) := rfl

/-! ## `while`, over a fixed EVM state -/

section Blocks
variable {cfg : Config} {L imms : Store} {evm : EVM.State} {r : ExecResult} {rest : List Stmt}

/-- A `while` loop that runs `N` times, with the invariant `Q k` after `k` iterations. -/
theorem bl_while {body : List Stmt} {cond : Expr} (N : Nat) (Q : Nat → Store → Prop) (h0 : Q 0 L)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L → ∃ L1,
      ExecBlock fork cfg (fr L imms) evm body (.ok (fr L1 imms) evm) ∧ Q (k + 1) L1)
    (k : ∀ L', Q N L' → ExecBlock fork cfg (fr L' imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.while cond body :: rest) r := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execWhile_var (fork := fork) (C := contract) (imms := imms)
    (evm := evm) (cond := cond) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, hq1⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L ⟨le_rfl, by simpa using h0⟩
  exact .consNormal hl (k L' (by simpa using hq))

theorem br_while {body : List Stmt} {cond : Expr} {vs : List Value} (N : Nat) (Q : Nat → Store → Prop)
    (h0 : Q 0 L)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L → ∃ L1,
      ExecBlock fork cfg (fr L imms) evm body (.ok (fr L1 imms) evm) ∧ Q (k + 1) L1)
    (k : ∀ L', Q N L' → BRet fork cfg L' imms evm rest vs) :
    BRet fork cfg L imms evm (.while cond body :: rest) vs := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execWhile_var (fork := fork) (C := contract) (imms := imms)
    (evm := evm) (cond := cond) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, hq1⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L ⟨le_rfl, by simpa using h0⟩
  obtain ⟨s, hs⟩ := k L' (by simpa using hq)
  exact ⟨s, .consNormal hl hs⟩

end Blocks

/-! ## `fakeExponential` -/

theorem fiter_i (e : UInt256) (m : Nat) (hm : m + 1 < 2 ^ 256) : ((fiter e m).2.2).toNat = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (UInt256.ofNat 1 + (fiter e m).2.2).toNat = m + 1 + 1
    rw [uadd_toNat, ih (by omega), show (UInt256.ofNat 1).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]
    ring

-- LIBRARY CANDIDATE
theorem mul_mod_ne_zero (c i N : Nat) (hc : Nat.Coprime N c) (h0 : 0 < i) (hi : i < N) : c * i % N ≠ 0 := by
  intro h
  exact absurd (Nat.le_of_dvd h0 (hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h))) (Nat.not_le.mpr hi)

/-- `17 i` does not wrap to `0` before `i` does. -/
theorem den_ne_zero (i : Nat) (h0 : 0 < i) (hi : i < 2 ^ 256) : 17 * i % 2 ^ 256 ≠ 0 :=
  mul_mod_ne_zero 17 i _ (Nat.Coprime.pow_left 256 (by decide)) h0 hi

theorem lookup_fakeExp : lookupCallable? contract "fakeExponential" = some
    { params := [⟨"factor", .elem (.int (.uint ⟨256, by decide⟩))⟩,
        ⟨"numerator", .elem (.int (.uint ⟨256, by decide⟩))⟩,
        ⟨"denominator", .elem (.int (.uint ⟨256, by decide⟩))⟩],
      returnType := [.elem (.int (.uint ⟨256, by decide⟩))], body := fnBody "fakeExponential" } := rfl

/-- The locals of the loop after `m` iterations. -/
def FQ (e : UInt256) (m : Nat) (L : Store) : Prop :=
  L["i"]? = some (.int ((fiter e m).2.2.toNat : Int)) ∧
  L["output"]? = some (.int ((fiter e m).1.toNat : Int)) ∧
  L["accum"]? = some (.int ((fiter e m).2.1.toNat : Int)) ∧
  L["numerator"]? = some (.int (e.toNat : Int)) ∧ L["denominator"]? = some (.int 17)

theorem u256_ne_zero_iff (x : UInt256) : x ≠ ⟨0⟩ ↔ 0 < x.toNat := by
  constructor
  · intro h; rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
    · exact absurd (u256_inj (by rw [h0]; rfl)) h
    · exact h0
  · intro h h0; subst h0; exact absurd h (by decide)

theorem fakeExp_body {L imms : Store} {evm : EVM.State} (e : UInt256) (n : Nat) (hn : n < 2 ^ 256)
    (hz : (fiter e n).2.1 = ⟨0⟩) (hnz : ∀ m < n, (fiter e m).2.1 ≠ ⟨0⟩)
    (hF : L["factor"]? = some (.int 1)) (hN : L["numerator"]? = some (.int (e.toNat : Int)))
    (hD : L["denominator"]? = some (.int 17)) :
    ∃ s, ExecFuncBody fork config (fr L imms) evm (fnBody "fakeExponential")
      (.returned s evm (some [.int ((feeOf e n).toNat : Int)])) := by
  refine fb_of_br (br_let (ev_intLit 1) (br_let (ev_intLit 0) (br_let (v := .int 17) ?_ (br_while n (FQ e) ?_ ?_ ?_ ?_))))
  · evd [hF, hD]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> lk <;> first | rfl | assumption
  · rintro k L' hk ⟨-, -, hA, -, -⟩
    simp only [leanxmss_ev, hA]
    congr 2
    apply decide_eq_decide.mpr
    rcases Nat.lt_or_ge k n with hlt | hge
    · have := (u256_ne_zero_iff _).mp (hnz k hlt); simp only [hlt, iff_true]; omega
    · obtain rfl : k = n := by omega
      rw [hz]; simp
  · rintro k L' hk ⟨hI, hO, hA, hN', hD'⟩
    refine ⟨_, bl_assign (v := .int ((fiter e (k + 1)).1.toNat : Int)) hO ?_
      (bl_assign (v := .int ((fiter e (k + 1)).2.1.toNat : Int)) (by lk; exact hA) ?_
      (bl_assign (v := .int ((fiter e (k + 1)).2.2.toNat : Int)) (by lk; exact hI) ?_ bl_nil)), ?_⟩
    · evd [hO, hA]
      rw [← Nat.cast_add, ← Int.natCast_mod]
      congr 3
      show _ = ((fiter e k).2.1 + (fiter e k).1).toNat
      rw [uadd_toNat, Nat.add_comm]; rfl
    · have ha : evalExpr? config (fr (L'.insert "output" (.int ((fiter e (k + 1)).1.toNat : Int))) imms) evm (.cast (.binary .mul (.var "accum") (.var "numerator"))
          (.elem (.int (.uint ⟨256, by decide⟩)))) = .ok (.int ((((fiter e k).2.1.toNat * e.toNat) % 2 ^ 256 : Nat) : Int)) := by
        evd [hA, hN']
        rw [← Nat.cast_mul, ← Int.natCast_mod]
      have hb : evalExpr? config (fr (L'.insert "output" (.int ((fiter e (k + 1)).1.toNat : Int))) imms) evm (.cast (.binary .mul (.var "denominator") (.var "i"))
          (.elem (.int (.uint ⟨256, by decide⟩)))) = .ok (.int (((17 * (k + 1)) % 2 ^ 256 : Nat) : Int)) := by
        evd [hD', hI]
        rw [fiter_i e k (by omega)]
        push_cast; rfl
      have hne : (((17 * (k + 1)) % 2 ^ 256 : Nat) : Int) ≠ 0 := by
        exact_mod_cast den_ne_zero (k + 1) (by omega) (by omega)
      rw [ev_binary (op := .div) (by decide) (by decide) ha hb, bo_div _ _ hne, ← Int.natCast_div]
      congr 3
      show _ = (UInt256.div (UInt256.mul e (fiter e k).2.1) (UInt256.mul (fiter e k).2.2 (UInt256.ofNat 17))).toNat
      rw [udiv_toNat, u256_mul_toNat, u256_mul_toNat, fiter_i e k (by omega), Nat.mul_comm e.toNat,
        Nat.mul_comm (k + 1)]
      rfl
    · evd [hI]
      show _ = EvalResult.ok (Value.int (((UInt256.ofNat 1 + (fiter e k).2.2).toNat : Nat) : Int))
      rw [uadd_toNat, fiter_i e k (by omega), show (UInt256.ofNat 1).toNat = 1 from rfl, Int.natCast_mod]
      congr 3
      push_cast; ring
    · exact ⟨by lk, by lk, by lk, by lk; exact hN', by lk; exact hD'⟩
  · rintro L' ⟨-, hO, -, -, hD'⟩
    refine br_return ?_
    evd [hO, hD']
    congr 3

/-! ## `getFee` -/

theorem lookup_getFee : lookupCallable? contract "getFee" = some
    { params := [], returnType := [.elem (.int (.uint ⟨256, by decide⟩))], body := fnBody "getFee" } := rfl

section
variable {cfg : Config} {L imms : Store} {evm : EVM.State} {rest : List Stmt} {vs : List Value}

theorem br_ite_ok {c : Expr} {thenB : List Stmt} {L' : Store}
    (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool true))
    (hb : ExecBlock fork cfg (fr L imms) evm thenB (.ok (fr L' imms) evm))
    (k : BRet fork cfg L' imms evm rest vs) : BRet fork cfg L imms evm (.ite c thenB [] :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, .consNormal (ExecStmt.iteTrue h hb) hk⟩

theorem br_ite_ret {c : Expr} {thenB elseB : List Stmt}
    (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool true))
    (k : BRet fork cfg L imms evm thenB vs) : BRet fork cfg L imms evm (.ite c thenB elseB :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, .consReturn (ExecStmt.iteTrue h hk)⟩

end

theorem toNat_ne_iff (w v : UInt256) : w.toNat ≠ v.toNat ↔ w ≠ v :=
  ⟨fun h hw => h (hw ▸ rfl), fun h hw => h (u256_inj hw)⟩

theorem getFee_inh {imms : Store} {evm : EVM.State}
    (h0 : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 0) = inhibitorW) :
    ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee") .reverted := by
  refine .execBlockRevert (bl_let (v := .int (inhibitorW.toNat : Int)) (by rw [ev_excess (by simp), h0])
    (bl_require_false ?_))
  evd

theorem getFee_pre {imms : Store} {evm : EVM.State}
    (h0 : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 0) = preForkW) :
    ∃ s, ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee")
      (.returned s evm (some [.int 500000000000000])) := by
  refine fb_of_br (br_let (v := .int (preForkW.toNat : Int)) (by rw [ev_excess (by simp), h0])
    (br_require ?_ (br_ite_ret ?_ (br_return ?_))))
  · evd
  · evd
  · evd

theorem getFee_body {imms : Store} {evm : EVM.State} {w0 w1 : UInt256}
    (h0 : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 0) = w0)
    (h1 : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 1) = w1)
    (hinh : w0 ≠ inhibitorW) (hpre : w0 ≠ preForkW) (n : Nat) (hn : n < 2 ^ 256)
    (hz : (fiter (feeEW w0 w1) n).2.1 = ⟨0⟩) (hnz : ∀ m < n, (fiter (feeEW w0 w1) m).2.1 ≠ ⟨0⟩) :
    ∃ s, ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee")
      (.returned s evm (some [.int ((feeOf (feeEW w0 w1) n).toNat : Int)])) := by
  have hw0 : (w0.toNat : Int) ≠ 2 ^ 256 - 1 := by
    have hne := (toNat_ne_iff w0 inhibitorW).mpr hinh
    rw [show inhibitorW.toNat = 2 ^ 256 - 1 from rfl] at hne
    omega
  have hw0' : (w0.toNat : Int) ≠ 2 ^ 256 - 2 := by
    have hne := (toNat_ne_iff w0 preForkW).mpr hpre
    rw [show preForkW.toNat = 2 ^ 256 - 2 from rfl] at hne
    omega
  refine fb_of_br (br_let (v := .int (w0.toNat : Int)) (by rw [ev_excess (by simp), h0])
    (br_require ?_ (br_ite_false ?_ (br_let (v := .int (w1.toNat : Int)) (by rw [ev_count (by simp), h1]) ?_))))
  · evd; simp; norm_num at hw0; exact hw0
  · evd; simp; norm_num at hw0'; exact hw0'
  · by_cases hc : 512 < w1.toNat
    · have hg : UInt256.gt w1 (UInt256.ofNat 512) ≠ UInt256.ofNat 0 := by
        rw [ugt_one (by exact hc)]; decide
      have hfe : (feeEW w0 w1).toNat = (w1.toNat - 512 + w0.toNat) % 2 ^ 256 := by
        unfold feeEW; rw [if_pos hg, uadd_toNat, usub_toNat (by exact le_of_lt hc)]; rfl
      refine br_ite_ok ?_ (bl_assign (v := .int ((feeEW w0 w1).toNat : Int)) (old := .int (w0.toNat : Int)) (by lk) ?_ bl_nil) ?_
      · evd; rw [decide_eq_true (by omega)]
      · evd
        have hs : ((w0.toNat : Int) + ((w1.toNat : Int) - 512)) = ((w1.toNat - 512 + w0.toNat : Nat) : Int) := by
          omega
        rw [hs, ← Int.natCast_mod, hfe]
      · refine br_call (argVals := [.int 1, .int ((feeEW w0 w1).toNat : Int), .int 17]) ?_ lookup_fakeExp rfl
          (fakeExp_body _ n hn hz hnz (by lk) (by lk) (by lk)) (br_return ?_)
        · evd
        · evd
    · have hg : ¬ UInt256.gt w1 (UInt256.ofNat 512) ≠ UInt256.ofNat 0 := by
        rw [ugt_zero (by exact Nat.le_of_not_lt hc)]; decide
      have hfe : feeEW w0 w1 = w0 := by unfold feeEW; rw [if_neg hg]
      rw [hfe] at hz hnz ⊢
      refine br_ite_false ?_ ?_
      · evd; rw [decide_eq_false (by omega)]
      · refine br_call (argVals := [.int 1, .int (w0.toNat : Int), .int 17]) ?_ lookup_fakeExp rfl
          (fakeExp_body _ n hn hz hnz (by lk) (by lk) (by lk)) (br_return ?_)
        · evd
        · evd

end LeanXMSS.PQValidatorRegistrations
