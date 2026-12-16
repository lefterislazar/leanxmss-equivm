import LeanXMSS.Verifier.SourceVerify

/-!
# The specification follows the model

`leanXmssVerifierSpec_model`: on any message, the specification

* returns the word `1` and leaves the state as it was, when `Model.verifies` holds of the
  calldata, or
* reverts, when it does not.

The statement is about Stele's execution of the specification (`steleExec`) and the model
alone, and this file does not import the bytecode.  The proof is `Source*.lean`: each function
of the specification returns its model function.

The specification has no selector dispatch, so every message runs its `fallback` on the raw
calldata.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

variable {fork : Ethereum.Fork}

namespace LeanXMSS

set_option maxRecDepth 2000000

/-- The `fallback`, the contract's only entry point. -/
def fallbackTransition : TransitionDecl := contract.fallback.getD default

/-! ## Stele dispatch: every message reaches the `fallback` -/

theorem fallback_eq : contract.fallback = some fallbackTransition := by rfl

theorem selectorDispatch_none (cd : ByteArray) : selectorDispatchMsg contract cd = none := by rfl

theorem receiveDispatch_none (cd : ByteArray) : receiveDispatchMsg contract cd = none := by
  simp [receiveDispatchMsg, contract, Syntax.contractSyntax]

theorem dispatch_fallback (cd : ByteArray) : dispatchMsg contract cd = some fallbackTransition := by
  simp [dispatchMsg, selectorDispatch_none, receiveDispatch_none, fallback_eq]

/-- The `fallback` takes the whole calldata as `input`. -/
theorem fallbackCallargs_eq (cd : ByteArray) :
    fallbackCallargs cd fallbackTransition.params = some ((∅ : Store).insert "input" (.bytes cd)) := by
  rfl

/-- The `fallback` returns raw bytes: the word `1`, not an ABI-encoded `bytes`. -/
theorem fallbackReturnConvention_eq :
    fallbackReturnConvention fallbackTransition = some .rawBytes := by rfl

theorem fbBody_eq : fallbackTransition.body = fbBody := rfl

/-! ## The body -/

/-- The source's `verify` on the three slices of the calldata is the model's `accepts`. -/
theorem sVerify_eq_accepts (C : Model.Bytes) :
    sVerify (Model.sl C 0 36) (Model.sl C 36 72) (Model.sl C 72 1966) = Model.accepts C := by
  have e1 : Model.sl (Model.sl C 72 1966) 0 4 = Model.sl C 72 76 := Model.sl_sl _ _ _ _ _ (by omega) (by omega)
  have e2 : Model.sl (Model.sl C 72 1966) 4 22 = Model.sl C 76 94 := Model.sl_sl _ _ _ _ _ (by omega) (by omega)
  have e3 : Model.sl (Model.sl C 72 1966) 22 1318 = Model.sl C 94 1390 := Model.sl_sl _ _ _ _ _ (by omega) (by omega)
  have e4 : Model.sl (Model.sl C 72 1966) 1318 1894 = Model.sl C 1390 1966 :=
    Model.sl_sl _ _ _ _ _ (by omega) (by omega)
  have e5 : Model.sl (Model.sl C 0 36) 18 36 = Model.sl C 18 36 := Model.sl_sl _ _ _ _ _ (by omega) (by omega)
  have e6 : Model.sl (Model.sl C 0 36) 0 18 = Model.sl C 0 18 := Model.sl_sl _ _ _ _ _ (by omega) (by omega)
  have e7 : Model.sl (Model.sl C 36 72) 0 36 = Model.sl C 36 72 := Model.sl_sl _ _ _ _ _ (by omega) (by omega)
  have hidx : sIdx (Model.sl C 72 1966) = Model.leafIdx C := by unfold sIdx Model.leafIdx; rw [e1]
  have hdig : sDig (Model.sl C 0 36) (Model.sl C 36 72) (Model.sl C 72 1966) = Model.dig C := by
    unfold sDig Model.dig Model.param Model.pkRoot; rw [hidx, e2, e5, e6, e7]
  have hreach : sReached (Model.sl C 0 36) (Model.sl C 36 72) (Model.sl C 72 1966) = Model.reached C := by
    unfold sReached Model.reached Model.theLeaf Model.param; rw [hdig, hidx, e3, e4, e5]
  unfold sVerify Model.accepts Model.pkRoot
  rw [hdig, hreach, e6]

/-- **The specification follows the model.** -/
theorem leanXmssVerifierSpec_model {σ σ₀ A I} {g : UInt256} :
    ∃ res, steleExec fork config contract ∅ σ σ₀ g A I res .rawBytes ∧
      if Model.verifies I.calldata then
        ∃ cs, res = .returned cs (initState σ σ₀ (.ofUInt256 g) A I) (some [.bytes Model.one])
      else res = .reverted := by
  have exec : ∀ res, ExecTransitionBody fork config contract (initState σ σ₀ (.ofUInt256 g) A I)
      (fbLocals I.calldata) fbBody res → steleExec fork config contract ∅ σ σ₀ g A I res .rawBytes :=
    fun res hbody =>
      steleExec.fallback (selectorDispatch_none _) (receiveDispatch_none _) fallback_eq
        (fallbackCallargs_eq _) fallbackReturnConvention_eq rfl hbody
  have hbs : Model.bs I.calldata.toList = I.calldata := Model.bs_toList_self _
  by_cases hs : I.calldata.size = 1966
  · have hl : I.calldata.toList.length = 1966 := by
      simp [Reasoning.Theory.byteArray_toList_eq, hs]
    have hacc := sVerify_eq_accepts I.calldata.toList
    by_cases hv : Model.verifies I.calldata = true
    · have hsv : sVerify (Model.sl I.calldata.toList 0 36) (Model.sl I.calldata.toList 36 72)
          (Model.sl I.calldata.toList 72 1966) = true := by
        rw [hacc, ← Model.verifies_of_size hs]; exact hv
      obtain ⟨cs, hb⟩ := fallback_accept (fork := fork) (cfg := config) (imms := ∅)
        (evm := initState σ σ₀ (.ofUInt256 g) A I) hl hsv
      rw [hbs] at hb
      exact ⟨_, exec _ hb, by rw [if_pos hv]; exact ⟨cs, rfl⟩⟩
    · have hsv : sVerify (Model.sl I.calldata.toList 0 36) (Model.sl I.calldata.toList 36 72)
          (Model.sl I.calldata.toList 72 1966) = false := by
        rw [hacc, ← Model.verifies_of_size hs]; simpa using hv
      have hb := fallback_reject (fork := fork) (cfg := config) (imms := ∅)
        (evm := initState σ σ₀ (.ofUInt256 g) A I) hl hsv
      rw [hbs] at hb
      exact ⟨_, exec _ hb, by rw [if_neg hv]⟩
  · have hv : ¬ Model.verifies I.calldata = true := by
      rw [Model.verifies_of_size_ne hs]; simp
    exact ⟨_, exec _ (fallback_badlen hs), by rw [if_neg hv]⟩

end LeanXMSS
