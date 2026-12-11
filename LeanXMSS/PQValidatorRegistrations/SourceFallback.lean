import LeanXMSS.PQValidatorRegistrations.SourceFee
import LeanXMSS.PQValidatorRegistrations.Common

/-!
# The specification: the `fallback`, on the paths of a caller other than `SYSTEM_ADDRESS`

Every message runs the `fallback` on the raw calldata (there is no selector).  A caller other
than `SYSTEM_ADDRESS` gets the fee first; then a request is added (`SourceRequest.lean`), or the
fee is returned (empty calldata, no value), or the call reverts.
-/

open Stele ABI Ethereum Reasoning.Theory LeanXMSS.Model

variable {fork : Ethereum.Fork}

namespace LeanXMSS.PQValidatorRegistrations

/-- The `fallback`, the contract's only entry point. -/
def fallbackTransition : TransitionDecl := contract.fallback.getD default

theorem fallback_eq : contract.fallback = some fallbackTransition := by rfl

theorem selectorDispatch_none (cd : ByteArray) : selectorDispatchMsg contract cd = none := by rfl

theorem receiveDispatch_none (cd : ByteArray) : receiveDispatchMsg contract cd = none := by
  simp [receiveDispatchMsg, contract, Syntax.contractSyntax]

/-- The `fallback` takes the whole calldata as `input`. -/
abbrev fbLocals (cd : ByteArray) : Store := (∅ : Store).insert "input" (.bytes cd)

theorem fallbackCallargs_eq (cd : ByteArray) :
    fallbackCallargs cd fallbackTransition.params = some (fbLocals cd) := by
  rfl

theorem fallbackReturnConvention_eq :
    fallbackReturnConvention fallbackTransition = some .rawBytes := by rfl

/-- The body of the `fallback`. -/
abbrev fbBody : List Stmt := fallbackTransition.body

/-- Every message runs the `fallback`. -/
theorem steleExec_of_body {σ σ₀ A I} {g : UInt256} {res : ExecResult}
    (h : ExecTransitionBody fork config contract (initState σ σ₀ (.ofUInt256 g) A I)
      (fbLocals I.calldata) fbBody res ∅) :
    steleExec fork config contract ∅ σ σ₀ g A I res .rawBytes :=
  steleExec.fallback (selectorDispatch_none _) (receiveDispatch_none _) fallback_eq
    (fallbackCallargs_eq _) fallbackReturnConvention_eq rfl h

/-! ## Evaluation -/

@[leanxmss_ev] theorem const_SYSTEM_ADDRESS :
    constantValue? contract "SYSTEM_ADDRESS" = .ok (.address systemAddress) := rfl
@[leanxmss_ev] theorem const_REQUEST_SIZE : constantValue? contract "REQUEST_SIZE" = .ok (.int 2014) := rfl

theorem ev_isSys {cfg : Config} {L imms : Store} {evm : EVM.State} :
    evalExpr? cfg (fr L imms) evm (.binary .eq (.env .caller) (.const "SYSTEM_ADDRESS")) =
      .ok (.bool (decide (evm.executionEnv.source = systemAddress))) := by
  rw [ev_binary (va := .address evm.executionEnv.source) (vb := .address systemAddress) (by decide) (by decide)
    (by simp [evalExpr?, envValue]) (by evd)]
  rw [bo_eq _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  by_cases h : evm.executionEnv.source = systemAddress
  · simp [h]
  · simp [h]

theorem ev_len_input {cfg : Config} {L imms : Store} {evm : EVM.State} {cd : ByteArray}
    (h : L["input"]? = some (.bytes cd)) :
    evalExpr? cfg (fr L imms) evm (.arrayLength .localVar { base := "input", steps := [] }) =
      .ok (.int cd.size) := ev_len_local h

theorem ev_len_eq {cfg : Config} {L imms : Store} {evm : EVM.State} {cd : ByteArray} {e : Expr} {k : Int}
    (h : L["input"]? = some (.bytes cd)) (he : evalExpr? cfg (fr L imms) evm e = .ok (.int k)) :
    evalExpr? cfg (fr L imms) evm (.binary .eq (.arrayLength .localVar { base := "input", steps := [] }) e) =
      .ok (.bool (decide ((cd.size : Int) = k))) := by
  rw [ev_binary (by decide) (by decide) (ev_len_input h) he, bo_eq_int]

theorem enc_u256 (f : Nat) (hf : f < 2 ^ 256) :
    encodePackedValue? (.elem (.int (.uint ⟨256, by decide⟩))) (.int (f : Int)) = some (be 32 f) :=
  encodePacked_uintN 256 f (by decide) hf

/-! ## The paths of a caller other than `SYSTEM_ADDRESS` -/

section
variable {imms : Store} {evm : EVM.State} {cd : ByteArray}

theorem ev_notSys (hsys : evm.executionEnv.source ≠ systemAddress) {L : Store} :
    evalExpr? config (fr L imms) evm (.binary .eq (.env .caller) (.const "SYSTEM_ADDRESS")) =
      .ok (.bool false) := by
  rw [ev_isSys]; simp [hsys]

/-- `getFee` reverts (the queue is disabled): the call reverts. -/
theorem fb_feeRevert (hsys : evm.executionEnv.source ≠ systemAddress)
    (hfee : ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee") .reverted) :
    ExecFuncBody fork config (fr (fbLocals cd) imms) evm fbBody .reverted :=
  .execBlockRevert (bl_ite_false (ev_notSys hsys)
    (.consRevert (ExecStmt.internalCallRevert evs_nil lookup_getFee rfl hfee)))

/-- The fee getter: empty calldata and no value return the fee as a word. -/
theorem fb_getter (hsys : evm.executionEnv.source ≠ systemAddress) {f : Nat} (hf : f < 2 ^ 256)
    (hfee : ∃ s, ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee") (.returned s evm (some [.int (f : Int)])))
    (hsz : cd.size = 0) (hv : evm.executionEnv.weiValue = ⟨0⟩) :
    ∃ s, ExecFuncBody fork config (fr (fbLocals cd) imms) evm fbBody (.returned s evm (some [.bytes (bs (be 32 f))])) := by
  refine fb_of_br (br_ite_false (ev_notSys hsys) (br_call (argVals := []) evs_nil lookup_getFee rfl hfee
    (br_ite_false ?_ (br_require ?_ (br_require (evalCallvalueEq_true hv) (br_return ?_))))))
  · rw [ev_len_eq (cd := cd) (k := 2014) (by lk) (by evd), hsz]; simp
  · rw [ev_len_eq (cd := cd) (k := 0) (by lk) (by evd), hsz]; simp
  · have hp := ev_packed (pk_cons (ev_var' (x := "fee") (v := .int (f : Int)) (by lk)) (enc_u256 f hf) pk_nil)
      (cfg := config) (st := fr ((fbLocals cd).insert "fee" (.int (f : Int))) imms) (evm := evm)
    rw [List.append_nil] at hp
    exact evs_cons hp evs_nil

/-- Any other calldata: the call reverts after the fee. -/
theorem fb_otherRevert (hsys : evm.executionEnv.source ≠ systemAddress) {f : Nat}
    (hfee : ∃ s, ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee") (.returned s evm (some [.int (f : Int)])))
    (hreq : cd.size ≠ 2014) (hbad : cd.size ≠ 0 ∨ evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecFuncBody fork config (fr (fbLocals cd) imms) evm fbBody .reverted := by
  obtain ⟨s, hs⟩ := hfee
  refine .execBlockRevert (bl_ite_false (ev_notSys hsys) (bl_call evs_nil lookup_getFee rfl hs
    (bl_ite_false ?_ ?_)))
  · rw [ev_len_eq (cd := cd) (k := 2014) (by lk) (by evd)]
    rw [decide_eq_false (by exact_mod_cast hreq)]
  · by_cases hz : cd.size = 0
    · have hv : evm.executionEnv.weiValue ≠ ⟨0⟩ := hbad.resolve_left (by simpa using hz)
      refine bl_require ?_ (bl_require_false (evalCallvalueEq_false hv))
      rw [ev_len_eq (cd := cd) (k := 0) (by lk) (by evd), hz]; simp
    · refine bl_require_false ?_
      rw [ev_len_eq (cd := cd) (k := 0) (by lk) (by evd)]
      rw [decide_eq_false (by exact_mod_cast hz)]

end

end LeanXMSS.PQValidatorRegistrations
