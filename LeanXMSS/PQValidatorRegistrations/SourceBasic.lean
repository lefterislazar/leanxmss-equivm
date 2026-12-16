import LeanXMSS.Verifier.SourceVerify
import LeanXMSS.PQValidatorRegistrations.Spec

/-!
# PQValidatorRegistrations: Stele evaluation helpers over frames of `contract`

The statement-by-statement rules (`bl_*`, `br_*`, `bo_*`) and the internal-call rule of
`LeanXMSS/Verifier/SourceBasic.lean`, over a frame of this contract instead of the verifier's.  The
contract-independent evaluation facts (`ev_*`, `evx_*`, `bo_*` on values, `enc_*`, `cast_*`, the
`lk`, `lkx` and `evd` tactics) are the ones of `LeanXMSS/Verifier/SourceBasic.lean`, imported.

The rules below differ from those of `LeanXMSS/Verifier/SourceBasic.lean` only in the contract of the
frame (`fr`), and their proofs are the same.  -- LIBRARY CANDIDATE: `Reasoning.SteleBody`, stated
over a frame `{ contract := C, … }` for any `C` (it would then serve both files).
-/

open Stele ABI Ethereum
open LeanXMSS.Model

variable {fork : Ethereum.Fork}

namespace LeanXMSS.PQValidatorRegistrations

/-- The body of the specification function `name`. -/
def fnBody (name : Ident) : List Stmt := ((lookupCallable? contract name).map (·.body)).getD []

/-- The frame of `contract` with locals `L`. -/
abbrev fr (L : Store) (imms : Store) : Frame := { contract := contract, locals := L, immutables := imms }

theorem ev_var {cfg : Config} {L imms : Store} {evm : EVM.State} {x : Ident} {v : Value}
    (h : L[x]? = some v) : evalExpr? cfg (fr L imms) evm (.var x) = .ok v := by
  simp [evalExpr?, h, EvalResult.ofOption]

theorem ev_const {cfg : Config} {L imms : Store} {evm : EVM.State} {name : Ident} {v : Value}
    (h : constantValue? contract name = .ok v) :
    evalExpr? cfg (fr L imms) evm (.const name) = .ok v := by rw [evalExpr?]; exact h

/-! ## The constants -/

@[leanxmss_ev] theorem const_CHAINS : constantValue? contract "CHAINS" = .ok (.int 72) := rfl
@[leanxmss_ev] theorem const_TARGET_SUM : constantValue? contract "TARGET_SUM" = .ok (.int 147) := rfl
@[leanxmss_ev] theorem const_HEIGHT : constantValue? contract "HEIGHT" = .ok (.int 32) := rfl
@[leanxmss_ev] theorem const_KEY_LENGTH : constantValue? contract "KEY_LENGTH" = .ok (.int 36) := rfl
@[leanxmss_ev] theorem const_MESSAGE_LENGTH :
    constantValue? contract "MESSAGE_LENGTH" = .ok (.int 36) := rfl
@[leanxmss_ev] theorem const_SIGNATURE_LENGTH :
    constantValue? contract "SIGNATURE_LENGTH" = .ok (.int 1894) := rfl
@[leanxmss_ev] theorem const_ADRS_CHAIN : constantValue? contract "ADRS_CHAIN" = .ok (.int 0) := rfl
@[leanxmss_ev] theorem const_ADRS_WOTS_PK :
    constantValue? contract "ADRS_WOTS_PK" = .ok (.int 1) := rfl
@[leanxmss_ev] theorem const_ADRS_TREE : constantValue? contract "ADRS_TREE" = .ok (.int 2) := rfl
@[leanxmss_ev] theorem const_FRAME : constantValue? contract "FRAME" = .ok (.fixedBytes ⟨27, by decide⟩
    [0, 26, 108, 101, 97, 110, 88, 77, 83, 83, 58, 110, 49, 56, 58, 104, 51, 50, 58, 119, 52, 118,
      55, 50, 84, 49, 52, 55]) := rfl

/-! ## Function bodies and internal calls -/

theorem fbody_return {cfg : Config} {L imms : Store} {evm : EVM.State} {es : List Expr}
    {vs : List Value} (h : evalExprs? cfg (fr L imms) evm es = .ok vs) :
    ExecFuncBody fork cfg (fr L imms) evm [.return es] (.returned (fr L imms) evm (some vs)) :=
  .execBlockRet (.consReturn (.return h))

/-- An internal call to a specification function whose body returns `vs`. -/
theorem call_ret {cfg : Config} {L imms : Store} {evm : EVM.State} {name retVar : Ident}
    {args : List Expr} {argVals : List Value} {callee : CallableDecl} {locals : Store} {s : Frame}
    {vs : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some vs))) :
    ExecStmt fork cfg (fr L imms) evm (.internalCall name args retVar)
      (.ok (fr (L.insert retVar (collapseReturns vs)) imms) evm) :=
  ExecStmt.internalCallReturn hargs hl hb hbody
/-! ## Blocks, statement by statement -/

section Blocks
variable {cfg : Config} {L imms : Store} {evm : EVM.State} {r : ExecResult} {rest : List Stmt}

theorem bl_let {x : Ident} {ty : Option ABIType} {e : Expr} {v : Value}
    (h : evalExpr? cfg (fr L imms) evm e = .ok v)
    (k : ExecBlock fork cfg (fr (L.insert x v) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.letDecl x ty e :: rest) r :=
  .consNormal (ExecStmt.letDecl h) k

theorem bl_assign {x : Ident} {e : Expr} {v old : Value} (hx : L[x]? = some old)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v)
    (k : ExecBlock fork cfg (fr (L.insert x v) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.assign .localVar { base := x, steps := [] } e :: rest) r :=
  .consNormal (ExecStmt.assign (Or.inl rfl) h
    (by simp [assignStorageRef?, Std.HashMap.get?_eq_getElem?, hx, updateLocalPath?])) k

theorem bl_require {c : Expr} (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool true))
    (k : ExecBlock fork cfg (fr L imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.require c :: rest) r :=
  .consNormal (ExecStmt.requireTrue h) k

theorem bl_require_false {c : Expr} (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool false)) :
    ExecBlock fork cfg (fr L imms) evm (.require c :: rest) .reverted :=
  .consRevert (ExecStmt.requireFalse h)

theorem bl_return {es : List Expr} {vs : List Value}
    (h : evalExprs? cfg (fr L imms) evm es = .ok vs) :
    ExecBlock fork cfg (fr L imms) evm (.return es :: rest) (.returned (fr L imms) evm (some vs)) :=
  .consReturn (ExecStmt.return h)

theorem bl_ite_false {c : Expr} {thenB : List Stmt}
    (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool false))
    (k : ExecBlock fork cfg (fr L imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.ite c thenB [] :: rest) r :=
  .consNormal (ExecStmt.iteFalse h .nil) k

theorem bl_nil : ExecBlock fork cfg (fr L imms) evm [] (.ok (fr L imms) evm) := .nil

/-- An internal call whose callee returns `vs`, followed by the rest of the block. -/
theorem bl_call {name retVar : Ident} {args : List Expr} {argVals : List Value}
    {callee : CallableDecl} {locals : Store} {s : Frame} {vs : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some vs)))
    (k : ExecBlock fork cfg (fr (L.insert retVar (collapseReturns vs)) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.internalCall name args retVar :: rest) r :=
  .consNormal (call_ret hargs hl hb hbody) k

/-- A `for` loop that runs `N` times, with the invariant `Q k` after `k` iterations. -/
theorem bl_for {init post body : List Stmt} {cond : Expr} {L0 : Store} (N : Nat)
    (Q : Nat → Store → Prop)
    (hinit : ExecBlock fork cfg (fr L imms) evm init (.ok (fr L0 imms) evm)) (h0 : Q 0 L0)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L → ∃ L1,
      ExecBlock fork cfg (fr L imms) evm body (.ok (fr L1 imms) evm) ∧ ∃ L2,
      ExecBlock fork cfg (fr L1 imms) evm post (.ok (fr L2 imms) evm) ∧ Q (k + 1) L2)
    (k : ∀ L', Q N L' → ExecBlock fork cfg (fr L' imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm (.for init cond post body :: rest) r := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execFor_var (fork := fork) (C := contract) (imms := imms) (evm := evm)
    (condExpr := cond) (post := post) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, L2, hp, hq2⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, L2, hp, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L0 ⟨le_rfl, by simpa using h0⟩
  exact .consNormal (ExecStmt.for hinit hl) (k L' (by simpa using hq))

/-! ### Blocks that return `vs`, from some final frame -/

/-- The block `stmts` returns `vs` from the frame with locals `L`. -/
def BRet (fork : Ethereum.Fork) (cfg : Config) (L imms : Store) (evm : EVM.State) (stmts : List Stmt)
    (vs : List Value) : Prop :=
  ∃ s, ExecBlock fork cfg (fr L imms) evm stmts (.returned s evm (some vs))

variable {vs : List Value}

theorem br_let {x : Ident} {ty : Option ABIType} {e : Expr} {v : Value}
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BRet fork cfg (L.insert x v) imms evm rest vs) :
    BRet fork cfg L imms evm (.letDecl x ty e :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_let h hk⟩

theorem br_assign {x : Ident} {e : Expr} {v old : Value} (hx : L[x]? = some old)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BRet fork cfg (L.insert x v) imms evm rest vs) :
    BRet fork cfg L imms evm (.assign .localVar { base := x, steps := [] } e :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_assign hx h hk⟩

theorem br_require {c : Expr} (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool true))
    (k : BRet fork cfg L imms evm rest vs) : BRet fork cfg L imms evm (.require c :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_require h hk⟩

theorem br_return {es : List Expr} (h : evalExprs? cfg (fr L imms) evm es = .ok vs) :
    BRet fork cfg L imms evm (.return es :: rest) vs := ⟨_, bl_return h⟩

theorem br_ite_false {c : Expr} {thenB : List Stmt}
    (h : evalExpr? cfg (fr L imms) evm c = .ok (.bool false)) (k : BRet fork cfg L imms evm rest vs) :
    BRet fork cfg L imms evm (.ite c thenB [] :: rest) vs :=
  let ⟨_, hk⟩ := k; ⟨_, bl_ite_false h hk⟩

theorem br_call {name retVar : Ident} {args : List Expr} {argVals : List Value}
    {callee : CallableDecl} {locals : Store} {rv : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ∃ s, ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some rv)))
    (k : BRet fork cfg (L.insert retVar (collapseReturns rv)) imms evm rest vs) :
    BRet fork cfg L imms evm (.internalCall name args retVar :: rest) vs :=
  let ⟨_, hk⟩ := k; let ⟨_, hbd⟩ := hbody; ⟨_, bl_call hargs hl hb hbd hk⟩

theorem br_for {init post body : List Stmt} {cond : Expr} {L0 : Store} (N : Nat)
    (Q : Nat → Store → Prop)
    (hinit : ExecBlock fork cfg (fr L imms) evm init (.ok (fr L0 imms) evm)) (h0 : Q 0 L0)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L → ∃ L1,
      ExecBlock fork cfg (fr L imms) evm body (.ok (fr L1 imms) evm) ∧ ∃ L2,
      ExecBlock fork cfg (fr L1 imms) evm post (.ok (fr L2 imms) evm) ∧ Q (k + 1) L2)
    (k : ∀ L', Q N L' → BRet fork cfg L' imms evm rest vs) :
    BRet fork cfg L imms evm (.for init cond post body :: rest) vs := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execFor_var (fork := fork) (C := contract) (imms := imms)
    (evm := evm) (condExpr := cond) (post := post) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, L2, hp, hq2⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, L2, hp, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L0 ⟨le_rfl, by simpa using h0⟩
  obtain ⟨s, hk⟩ := k L' (by simpa using hq)
  exact ⟨s, .consNormal (ExecStmt.for hinit hl) hk⟩

theorem fb_of_br {body : List Stmt} (h : BRet fork cfg L imms evm body vs) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm body (.returned s evm (some vs)) :=
  let ⟨_, hb⟩ := h; ⟨_, .execBlockRet hb⟩

theorem bl_assign_idx {x iv : Ident} {e : Expr} {v : Value} {elems : List Value} {i : Nat}
    (hx : L[x]? = some (.array elems)) (hi : L[iv]? = some (.int (i : Int))) (hlt : i < elems.length)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v)
    (k : ExecBlock fork cfg (fr (L.insert x (.array (elems.set i v))) imms) evm rest r) :
    ExecBlock fork cfg (fr L imms) evm
      (.assign .localVar { base := x, steps := [.aindex (.var iv)] } e :: rest) r := by
  refine .consNormal (ExecStmt.assign (Or.inl rfl) h ?_) k
  simp [assignStorageRef?, Std.HashMap.get?_eq_getElem?, hx, updateLocalPath?, evalExpr?, hi,
    hlt, lookupIndex?, updateIndex?, intToNat?, lookupNth?_eq]
  rw [if_neg (by omega)]
  simp [updateNth?_eq _ _ _ hlt, List.getElem?_eq_getElem hlt]

/-! ### Blocks that finish normally, with a postcondition on the final locals -/

/-- The block `stmts` finishes normally from locals `L`, in locals satisfying `Post`. -/
def BOk (fork : Ethereum.Fork) (cfg : Config) (L imms : Store) (evm : EVM.State) (stmts : List Stmt)
    (Post : Store → Prop) : Prop :=
  ∃ L', ExecBlock fork cfg (fr L imms) evm stmts (.ok (fr L' imms) evm) ∧ Post L'

variable {Post : Store → Prop}

theorem bo_nil (h : Post L) : BOk fork cfg L imms evm [] Post := ⟨L, .nil, h⟩

theorem bo_let {x : Ident} {ty : Option ABIType} {e : Expr} {v : Value}
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BOk fork cfg (L.insert x v) imms evm rest Post) :
    BOk fork cfg L imms evm (.letDecl x ty e :: rest) Post :=
  let ⟨_, hk, hp⟩ := k; ⟨_, bl_let h hk, hp⟩

theorem bo_assign {x : Ident} {e : Expr} {v old : Value} (hx : L[x]? = some old)
    (h : evalExpr? cfg (fr L imms) evm e = .ok v) (k : BOk fork cfg (L.insert x v) imms evm rest Post) :
    BOk fork cfg L imms evm (.assign .localVar { base := x, steps := [] } e :: rest) Post :=
  let ⟨_, hk, hp⟩ := k; ⟨_, bl_assign hx h hk, hp⟩

theorem bo_call {name retVar : Ident} {args : List Expr} {argVals : List Value}
    {callee : CallableDecl} {locals : Store} {rv : List Value}
    (hargs : evalExprs? cfg (fr L imms) evm args = .ok argVals)
    (hl : lookupCallable? contract name = some callee)
    (hb : bindParams? callee.params argVals = some locals)
    (hbody : ∃ s, ExecFuncBody fork cfg (fr locals imms) evm callee.body (.returned s evm (some rv)))
    (k : BOk fork cfg (L.insert retVar (collapseReturns rv)) imms evm rest Post) :
    BOk fork cfg L imms evm (.internalCall name args retVar :: rest) Post :=
  let ⟨_, hk, hp⟩ := k; let ⟨_, hbd⟩ := hbody; ⟨_, bl_call hargs hl hb hbd hk, hp⟩

theorem bo_for {init post body : List Stmt} {cond : Expr} {L0 : Store} (N : Nat)
    (Q : Nat → Store → Prop)
    (hinit : ExecBlock fork cfg (fr L imms) evm init (.ok (fr L0 imms) evm)) (h0 : Q 0 L0)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L →
      BOk fork cfg L imms evm body (fun L1 => BOk fork cfg L1 imms evm post (Q (k + 1))))
    (k : ∀ L', Q N L' → BOk fork cfg L' imms evm rest Post) :
    BOk fork cfg L imms evm (.for init cond post body :: rest) Post := by
  obtain ⟨L', hl, -, hq⟩ := Reasoning.Theory.execFor_var (fork := fork) (C := contract) (imms := imms)
    (evm := evm) (condExpr := cond) (post := post) (body := body)
    (fun v L => v ≤ N ∧ Q (N - v) L)
    (fun L ⟨_, hq⟩ => by
      have h := hcond N L le_rfl (by simpa using hq); simpa using h)
    (fun v L ⟨hv, hq⟩ => by
      rw [hcond (N - (v + 1)) L (by omega) hq]; congr; simp; omega)
    (fun v L ⟨hv, hq⟩ => by
      obtain ⟨L1, hb, L2, hp, hq2⟩ := hstep (N - (v + 1)) L (by omega) hq
      exact ⟨L1, hb, L2, hp, by omega, by rwa [show N - v = N - (v + 1) + 1 by omega]⟩)
    N L0 ⟨le_rfl, by simpa using h0⟩
  obtain ⟨L'', hk, hp⟩ := k L' (by simpa using hq)
  exact ⟨L'', .consNormal (ExecStmt.for hinit hl) hk, hp⟩

end Blocks

/-! ## `th` -/

theorem th_eval {cfg : Config} {L imms : Store} {evm : EVM.State} {P a x : Bytes}
    (hPl : P.length = 18) (hal : a.length = 22)
    (hP : L["parameter"]? = some (.fixedBytes n18 P)) (ha : L["a"]? = some (.fixedBytes n22 a))
    (hx : L["payload"]? = some (.bytes (bs x))) :
    evalExprs? cfg (fr L imms) evm
      [.cast (.keccak256 (.abiEncodePacked
        [(.bytes, .var "parameter"), (.bytes, .var "a"),
          (.bytes, .var "payload")])) (.elem (.bytes n18))] = .ok [.fixedBytes n18 (th P a x)] := by
  refine evs_cons (ev_cast (ev_keccak (ev_packed (pk_cons (ev_var' hP) (enc_cat _ _ hPl)
    (pk_cons (ev_var' ha) (enc_cat _ _ hal) (pk_cons (ev_var' hx) (enc_bytes _) pk_nil))))) ?_)
    evs_nil
  rw [cast_kec_18]
  simp [th, kec, List.append_assoc]

theorem lookup_th : lookupCallable? contract "th" = some
    { params := [⟨"parameter", .elem (.bytes n18)⟩, ⟨"a", .elem (.bytes n22)⟩, ⟨"payload", .bytes⟩],
      returnType := [.elem (.bytes n18)], body := fnBody "th" } := rfl

theorem th_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P a x : Bytes}
    (hPl : P.length = 18) (hal : a.length = 22)
    (hP : L["parameter"]? = some (.fixedBytes n18 P)) (ha : L["a"]? = some (.fixedBytes n22 a))
    (hx : L["payload"]? = some (.bytes (bs x))) :
    ExecFuncBody fork cfg (fr L imms) evm (fnBody "th")
      (.returned (fr L imms) evm (some [.fixedBytes n18 (th P a x)])) :=
  fbody_return (th_eval hPl hal hP ha hx)

/-- `var next = th(P, a, x)`. -/
theorem call_th {cfg : Config} {L imms : Store} {evm : EVM.State} {args : List Expr} {retVar : Ident}
    {P a x : Bytes} (hPl : P.length = 18) (hal : a.length = 22)
    (hargs : evalExprs? cfg (fr L imms) evm args =
      .ok [.fixedBytes n18 P, .fixedBytes n22 a, .bytes (bs x)]) :
    ExecStmt fork cfg (fr L imms) evm (.internalCall "th" args retVar)
      (.ok (fr (L.insert retVar (.fixedBytes n18 (th P a x))) imms) evm) :=
  call_ret hargs lookup_th rfl (th_body hPl hal (by lk) (by lk) (by lk))


end LeanXMSS.PQValidatorRegistrations
