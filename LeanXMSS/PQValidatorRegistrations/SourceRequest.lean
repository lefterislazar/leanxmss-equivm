import LeanXMSS.PQValidatorRegistrations.SourceFallback
import LeanXMSS.PQValidatorRegistrations.SourceReqTail
import LeanXMSS.PQValidatorRegistrations.SourceVerifier
import LeanXMSS.PQValidatorRegistrations.VerifyModel
import LeanXMSS.PQValidatorRegistrations.SpecChecks
import LeanXMSS.Verifier.SourceHash
import LeanXMSS.Verifier.SpecModel
import LeanXMSS.PQValidatorRegistrations.TraceVDigest

/-!
# The specification: a request (`addRequest`, from the `fallback`)

The checks of `addRequest` (the value covers the fee, the signature is at leaf 0, the verifier
accepts) and its call from the `fallback`.  The stores after the checks (`addTail`) are in
`SourceReqTail.lean` (`addTail`).
-/

open Stele ABI Ethereum Reasoning.Theory LeanXMSS.Model
namespace LeanXMSS.PQValidatorRegistrations
variable {fork : Ethereum.Fork}

theorem popDomain_bytes :
    (UInt256.toByteArray (UInt256.ofNat popDomain)).toList = be 32 popDomain := by
  decide +kernel

theorem chainId_lt : Ethereum.chainId < 2 ^ 256 := by decide +kernel

-- LIBRARY CANDIDATE
theorem ev_chainid {cfg : Config} {st : Frame} {evm : EVM.State} :
    evalExpr? cfg st evm (.env .chainid) = .ok (.int (Ethereum.chainId : Int)) := by
  simp [evalExpr?, envValue]

section
variable {cfg : Config} {L imms : Store} {evm : EVM.State} {C : Bytes}

theorem ev_digestPre (hC : C.length = 2014) (hI : L["input"]? = some (.bytes (bs C))) :
    evalExpr? cfg (fr L imms) evm (.abiEncodePacked
         [(ABI.ABIType.elem (ABI.ElemType.bytes 31), Stele.Expr.const "POP_DOMAIN"),
          (ABI.ABIType.elem (ABI.ElemType.int (ABI.IntType.uint ⟨256, by decide⟩)), Stele.Expr.env (Stele.EnvVar.chainid)),
          (ABI.ABIType.bytes,
           Stele.Expr.bytesSlice (Stele.Expr.var "input") (Stele.Expr.intLit 0) (Stele.Expr.const "SIGNED_LENGTH"))]) =
      .ok (.bytes (bs (popPre C))) := by
  have hpd : constantValue? contract "POP_DOMAIN" = .ok (.fixedBytes ⟨31, by decide⟩ (be 32 popDomain)) := by
    rw [popDomain_eq, ← popDomain_bytes]; rfl
  have hsig : constantValue? contract "SIGNED_LENGTH" = .ok (.int 84) := by decide +kernel
  have hs := ev_slice (cfg := cfg) (st := fr L imms) (evm := evm) (be := .var "input") (se := .intLit 0)
    (ee := .const "SIGNED_LENGTH") (s := 0) (e := 84) (ev_var hI) (by evd) (ev_const hsig) (by omega) (by omega)
    (by rw [bs_size]; omega)
  have hp := ev_packed (pk_cons (ev_const hpd) (enc_fixed _ _ (be_length _ _))
    (pk_cons ev_chainid
      (encodePacked_uintN 256 _ (by decide) chainId_lt)
      (pk_cons hs (enc_bytes _) pk_nil)))
  refine hp.trans ?_
  rw [bs_extract]; simp [popPre, bs_toList]

theorem lookup_addRequest : lookupCallable? contract "addRequest" = some
    { params := [⟨"input", .bytes⟩, ⟨"fee", .elem (.int (.uint ⟨256, by decide⟩))⟩], returnType := [],
      body := fnBody "addRequest" } := rfl


/-- The locals of `addRequest` after the checks: `leaf`, `digest`, `message`, `accepted` added. -/
def AddLocals (L L' : Store) : Prop :=
  ∀ x, x ≠ "leaf" → x ≠ "digest" → x ≠ "message" → x ≠ "accepted" → L'[x]? = L[x]?

/-- The locals of `addRequest` after the checks. -/
def addStore (L : Store) (C : Bytes) : Store :=
  (((L.insert "leaf" (collapseReturns [.int ((leSum (sl (sl C 120 2014) 0 4) 4 % 2 ^ 32 : Nat) : Int)])).insert
    "digest" (.fixedBytes ⟨31, by decide⟩ (KEC (bs (popPre C))).toList)).insert
    "message" (.bytes (bs ((KEC (bs (popPre C))).toList ++ [0, 0, 0, 0])))).insert
    "accepted" (collapseReturns [.bool true])

theorem addStore_locals (L : Store) (C : Bytes) : AddLocals L (addStore L C) := by
  intro x h1 h2 h3 h4
  simp [addStore, Std.HashMap.getElem?_insert, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

theorem ev_message {L : Store} {d : Bytes} (hd : d.length = 32) (h : L["digest"]? = some (.fixedBytes ⟨31, by decide⟩ d)) :
    evalExpr? cfg (fr L imms) evm (.abiEncodePacked
       [(ABI.ABIType.bytes, Stele.Expr.var "digest"), (ABI.ABIType.bytes, Stele.Expr.fixedBytesLit 3 [0, 0, 0, 0])]) =
      .ok (.bytes (bs (d ++ [0, 0, 0, 0]))) := by
  refine (ev_packed (pk_cons (ev_var h) (enc_cat _ _ hd) (pk_cons (by evd) (enc_cat 3 [0,0,0,0] rfl) pk_nil))).trans ?_
  rfl

/-- `addRequest` passes its checks: the value covers the fee, the signature is at leaf 0, and the
verifier accepts. -/
theorem addReq_pass {r : ExecResult} {f : Nat} (hC : C.length = 2014)
    (hI : L["input"]? = some (.bytes (bs C))) (hF : L["fee"]? = some (.int (f : Int)))
    (hval : f ≤ evm.executionEnv.weiValue.toNat)
    (hleaf : leSum (sl (sl C 120 2014) 0 4) 4 % 2 ^ 32 = 0)
    (hacc : accepts (vInput C) = true)
    (k : ExecBlock fork cfg (fr (addStore L C) imms) evm addTail r) :
    ExecBlock fork cfg (fr L imms) evm (fnBody "addRequest") r := by
  show ExecBlock fork cfg (fr L imms) evm (_ :: _ :: _ :: _ :: _ :: _ :: _ :: addTail) r
  have hS : (sl C 120 2014).length = 1894 := sl_length' _ _ _ (by omega)
  have hin : constantValue? contract "INPUT_SIZE" = .ok (.int 120) := by decide +kernel
  have hrq : constantValue? contract "REQUEST_SIZE" = .ok (.int 2014) := by decide +kernel
  have hxo : constantValue? contract "XMSS_PUBKEY_OFFSET" = .ok (.int 48) := by decide +kernel
  have hsg : constantValue? contract "SIGNED_LENGTH" = .ok (.int 84) := by decide +kernel
  have hsl : ∀ {L : Store} (s e : Nat), L["input"]? = some (.bytes (bs C)) → s ≤ e → e ≤ 2014 →
      ∀ {se ee : Expr}, evalExpr? cfg (fr L imms) evm se = .ok (.int s) →
        evalExpr? cfg (fr L imms) evm ee = .ok (.int e) →
        evalExpr? cfg (fr L imms) evm (.bytesSlice (.var "input") se ee) = .ok (.bytes (bs (sl C s e))) := by
    intro L s e hI hse he se ee hs he'
    rw [ev_slice (ev_var hI) hs he' (by omega) (by omega) (by rw [bs_size]; omega)]
    simp [bs_extract]
  -- `require(msg.value >= fee)`
  refine bl_require ?_ ?_
  · rw [evx_ge, ev_var hF]; simp [evalExpr?, envValue, bind, EvalResult.bind, bo_ge]
    exact_mod_cast hval
  -- `leafIndex`
  obtain ⟨s1, h1⟩ := leafIndex_body (fork := fork) (cfg := cfg) (imms := imms) (evm := evm)
    (L := (∅ : Store).insert "signature" (.bytes (bs (sl C 120 2014)))) (S := sl C 120 2014) (by lk) (by omega)
  refine bl_call (argVals := [.bytes (bs (sl C 120 2014))]) ?_ lookup_leafIndex rfl h1 ?_
  · exact evs_cons (hsl 120 2014 hI (by omega) (by omega) (ev_const hin) (ev_const hrq)) evs_nil
  refine bl_require ?_ ?_
  · evd; rw [hleaf]; rfl
  -- `digest`, `message`
  refine bl_let (ev_keccak (ev_digestPre hC (by simp [Std.HashMap.getElem?_insert, hI]))) ?_
  refine bl_let (ev_message (d := (KEC (bs (popPre C))).toList) (KEC_toList_length _) (by lk)) ?_
  -- `verify`
  have hM : (KEC (bs (popPre C))).toList ++ [0, 0, 0, 0] = vMsg C := rfl
  obtain ⟨s2, h2⟩ := verify_body (fork := fork) (cfg := cfg) (imms := imms) (evm := evm)
    (L := (((∅ : Store).insert "signature" (.bytes (bs (sl C 120 2014)))).insert "message"
      (.bytes (bs (vMsg C)))).insert "publicKey" (.bytes (bs (sl C 48 84))))
    (PK := sl C 48 84) (M := vMsg C) (S := sl C 120 2014)
    (sl_length' _ _ _ (by omega)) (vMsg_length _) hS (by lk) (by lk) (by lk)
  refine bl_call (argVals := [.bytes (bs (sl C 48 84)), .bytes (bs (vMsg C)), .bytes (bs (sl C 120 2014))])
    ?_ lookup_verify rfl h2 ?_
  · refine evs_cons (hsl 48 84 (by simp [Std.HashMap.getElem?_insert, hI]) (by omega) (by omega) (ev_const hxo) (ev_const hsg))
      (evs_cons (ev_var (by lk; rw [hM])) (evs_cons (hsl 120 2014 (by simp [Std.HashMap.getElem?_insert, hI]) (by omega) (by omega)
        (ev_const hin) (ev_const hrq)) evs_nil))
  have hv : sVerify (sl C 48 84) (vMsg C) (sl C 120 2014) = accepts (vInput C) := by
    rw [← sVerify_eq_accepts, vIn_msg _ hC, vIn_sl _ hC 0 36 (by omega) (by omega) (Or.inl le_rfl),
      vIn_sl _ hC 72 1966 (by omega) (by omega) (Or.inr le_rfl)]
  rw [hv, hacc]
  refine bl_require ?_ ?_
  · evd
  · exact k


/-- `addRequest` reverts when a check fails. -/
theorem addReq_rev {f : Nat} (hC : C.length = 2014)
    (hI : L["input"]? = some (.bytes (bs C))) (hF : L["fee"]? = some (.int (f : Int)))
    (hbad : ¬ (f ≤ evm.executionEnv.weiValue.toNat ∧ leSum (sl (sl C 120 2014) 0 4) 4 % 2 ^ 32 = 0 ∧
      accepts (vInput C) = true)) :
    ExecBlock fork cfg (fr L imms) evm (fnBody "addRequest") .reverted := by
  show ExecBlock fork cfg (fr L imms) evm (_ :: _ :: _ :: _ :: _ :: _ :: _ :: addTail) .reverted
  have hS : (sl C 120 2014).length = 1894 := sl_length' _ _ _ (by omega)
  have hin : constantValue? contract "INPUT_SIZE" = .ok (.int 120) := by decide +kernel
  have hrq : constantValue? contract "REQUEST_SIZE" = .ok (.int 2014) := by decide +kernel
  have hxo : constantValue? contract "XMSS_PUBKEY_OFFSET" = .ok (.int 48) := by decide +kernel
  have hsg : constantValue? contract "SIGNED_LENGTH" = .ok (.int 84) := by decide +kernel
  have hsl : ∀ {L : Store} (s e : Nat), L["input"]? = some (.bytes (bs C)) → s ≤ e → e ≤ 2014 →
      ∀ {se ee : Expr}, evalExpr? cfg (fr L imms) evm se = .ok (.int s) →
        evalExpr? cfg (fr L imms) evm ee = .ok (.int e) →
        evalExpr? cfg (fr L imms) evm (.bytesSlice (.var "input") se ee) = .ok (.bytes (bs (sl C s e))) := by
    intro L s e hI hse he se ee hs he'
    rw [ev_slice (ev_var hI) hs he' (by omega) (by omega) (by rw [bs_size]; omega)]
    simp [bs_extract]
  -- `require(msg.value >= fee)`
  by_cases hval : f ≤ evm.executionEnv.weiValue.toNat
  swap
  · refine bl_require_false ?_
    rw [evx_ge, ev_var hF]; simp [evalExpr?, envValue, bind, EvalResult.bind, bo_ge]
    exact_mod_cast Nat.lt_of_not_le hval
  refine bl_require ?_ ?_
  · rw [evx_ge, ev_var hF]; simp [evalExpr?, envValue, bind, EvalResult.bind, bo_ge]
    exact_mod_cast hval
  -- `leafIndex`
  obtain ⟨s1, h1⟩ := leafIndex_body (fork := fork) (cfg := cfg) (imms := imms) (evm := evm)
    (L := (∅ : Store).insert "signature" (.bytes (bs (sl C 120 2014)))) (S := sl C 120 2014) (by lk) (by omega)
  refine bl_call (argVals := [.bytes (bs (sl C 120 2014))]) ?_ lookup_leafIndex rfl h1 ?_
  · exact evs_cons (hsl 120 2014 hI (by omega) (by omega) (ev_const hin) (ev_const hrq)) evs_nil
  by_cases hleaf : leSum (sl (sl C 120 2014) 0 4) 4 % 2 ^ 32 = 0
  swap
  · refine bl_require_false ?_
    evd; rw [beq_eq_false_iff_ne.mpr (fun hh => hleaf (by injection hh with hh; exact_mod_cast hh))]
  refine bl_require ?_ ?_
  · evd; rw [hleaf]; rfl
  -- `digest`, `message`
  refine bl_let (ev_keccak (ev_digestPre hC (by simp [Std.HashMap.getElem?_insert, hI]))) ?_
  refine bl_let (ev_message (d := (KEC (bs (popPre C))).toList) (KEC_toList_length _) (by lk)) ?_
  -- `verify`
  have hM : (KEC (bs (popPre C))).toList ++ [0, 0, 0, 0] = vMsg C := rfl
  obtain ⟨s2, h2⟩ := verify_body (fork := fork) (cfg := cfg) (imms := imms) (evm := evm)
    (L := (((∅ : Store).insert "signature" (.bytes (bs (sl C 120 2014)))).insert "message"
      (.bytes (bs (vMsg C)))).insert "publicKey" (.bytes (bs (sl C 48 84))))
    (PK := sl C 48 84) (M := vMsg C) (S := sl C 120 2014)
    (sl_length' _ _ _ (by omega)) (vMsg_length _) hS (by lk) (by lk) (by lk)
  refine bl_call (argVals := [.bytes (bs (sl C 48 84)), .bytes (bs (vMsg C)), .bytes (bs (sl C 120 2014))])
    ?_ lookup_verify rfl h2 ?_
  · refine evs_cons (hsl 48 84 (by simp [Std.HashMap.getElem?_insert, hI]) (by omega) (by omega) (ev_const hxo) (ev_const hsg))
      (evs_cons (ev_var (by lk; rw [hM])) (evs_cons (hsl 120 2014 (by simp [Std.HashMap.getElem?_insert, hI]) (by omega) (by omega)
        (ev_const hin) (ev_const hrq)) evs_nil))
  have hacc : accepts (vInput C) = false := by
    cases h : accepts (vInput C)
    · rfl
    · exact absurd ⟨hval, hleaf, h⟩ hbad
  refine bl_require_false ?_
  · have hv : sVerify (sl C 48 84) (vMsg C) (sl C 120 2014) = accepts (vInput C) := by
      rw [← sVerify_eq_accepts, vIn_msg _ hC, vIn_sl _ hC 0 36 (by omega) (by omega) (Or.inl le_rfl),
        vIn_sl _ hC 72 1966 (by omega) (by omega) (Or.inr le_rfl)]
    evd; rw [hv, hacc]


/-! ## From the `fallback` -/

/-- The locals of `addRequest`. -/
abbrev reqLocals (cd : ByteArray) (f : Nat) : Store :=
  ((∅ : Store).insert "fee" (.int (f : Int))).insert "input" (.bytes cd)

theorem reqLocals_bind (cd : ByteArray) (f : Nat) :
    bindParams? [⟨"input", .bytes⟩, ⟨"fee", .elem (.int (.uint ⟨256, by decide⟩))⟩]
      [.bytes cd, .int (f : Int)] = some (reqLocals cd f) := rfl

end

section
variable {imms : Store} {evm : EVM.State} {cd : ByteArray}

theorem ev_isReq (hsz : cd.size = 2014) {L : Store} (hI : L["input"]? = some (.bytes cd)) :
    evalExpr? config (fr L imms) evm (.binary .eq (.arrayLength .localVar { base := "input", steps := [] })
      (.const "REQUEST_SIZE")) = .ok (.bool true) := by
  rw [ev_len_eq (k := 2014) hI (by evd), hsz]; rfl

theorem ev_reqArgs {f : Nat} :
    evalExprs? config (fr ((fbLocals cd).insert "fee" (.int (f : Int))) imms) evm
      [.var "input", .var "fee"] = .ok [.bytes cd, .int (f : Int)] :=
  evs_cons (ev_var (by lk)) (evs_cons (ev_var (by lk)) evs_nil)

variable {f : Nat} {s : Frame}

/-- A request whose `addRequest` reverts reverts. -/
theorem fb_reqRev (hsys : evm.executionEnv.source ≠ systemAddress)
    (hfee : ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee") (.returned s evm (some [.int (f : Int)])))
    (hsz : cd.size = 2014)
    (hadd : ExecFuncBody fork config (fr (reqLocals cd f) imms) evm (fnBody "addRequest") .reverted) :
    ExecFuncBody fork config (fr (fbLocals cd) imms) evm fbBody .reverted :=
  .execBlockRevert (bl_ite_false (ev_notSys hsys) (bl_call evs_nil lookup_getFee rfl hfee
    (.consRevert (ExecStmt.iteTrue (ev_isReq hsz (by lk))
      (.consRevert (ExecStmt.internalCallRevert ev_reqArgs lookup_addRequest rfl hadd))))))

/-- A request whose `addRequest` halts in static mode halts. -/
theorem fb_reqStatic (hsys : evm.executionEnv.source ≠ systemAddress)
    (hfee : ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee") (.returned s evm (some [.int (f : Int)])))
    (hsz : cd.size = 2014)
    (hadd : ExecFuncBody fork config (fr (reqLocals cd f) imms) evm (fnBody "addRequest") .staticViolation) :
    ExecFuncBody fork config (fr (fbLocals cd) imms) evm fbBody .staticViolation :=
  .execBlockStatic (bl_ite_false (ev_notSys hsys) (bl_call evs_nil lookup_getFee rfl hfee
    (.consStatic (ExecStmt.iteTrue (ev_isReq hsz (by lk))
      (.consStatic (ExecStmt.internalCallStatic ev_reqArgs lookup_addRequest rfl hadd))))))

/-- An added request returns nothing, with the state `addRequest` leaves. -/
theorem fb_reqOk (hsys : evm.executionEnv.source ≠ systemAddress)
    (hfee : ExecFuncBody fork config (fr ∅ imms) evm (fnBody "getFee") (.returned s evm (some [.int (f : Int)])))
    (hsz : cd.size = 2014) {s' : Frame} {evm' : EVM.State}
    (hadd : ExecFuncBody fork config (fr (reqLocals cd f) imms) evm (fnBody "addRequest") (.returned s' evm' none)) :
    ∃ s'', ExecFuncBody fork config (fr (fbLocals cd) imms) evm fbBody (.returned s'' evm' (some [.bytes ByteArray.empty])) :=
  ⟨_, .execBlockRet (bl_ite_false (ev_notSys hsys) (bl_call evs_nil lookup_getFee rfl hfee
    (.consReturn (ExecStmt.iteTrue (ev_isReq hsz (by lk))
      (.consNormal (ExecStmt.internalCallReturn ev_reqArgs lookup_addRequest rfl hadd)
        (.consReturn (ExecStmt.return (by evd))))))))⟩

end

end LeanXMSS.PQValidatorRegistrations
