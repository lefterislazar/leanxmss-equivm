import LeanXMSS.Verifier.SourceChains

/-!
# LeanXmssVerifier: `otsLeaf`, `root`, `verify` and the `fallback` body of the specification

The `fallback` body returns the word `1` exactly when the model verifier `Model.accepts` accepts
the calldata, and reverts otherwise.
-/

open Stele ABI Ethereum
open LeanXMSS.Model

variable {fork : Ethereum.Fork}

namespace LeanXMSS

/-! ## `otsLeaf` -/

/-- The sum of the first `k` digits. -/
def psum (D : Bytes) (k : Nat) : Nat := ((List.range k).map (digit D)).sum

theorem psum_succ (D : Bytes) (k : Nat) : psum D (k + 1) = psum D k + digit D k := by
  simp [psum, List.range_succ]

theorem lookup_otsLeaf : lookupCallable? contract "otsLeaf" = some
    { params := [⟨"parameter", b18⟩, ⟨"pkRoot", b18⟩, ⟨"e", u32⟩, ⟨"message", .bytes⟩,
        ⟨"randomizer", b18⟩, ⟨"values", .bytes⟩],
      returnType := [.elem .bool, b18], body := fnBody "otsLeaf" } := rfl

theorem leaf_length (P : Bytes) (e : Nat) (D V : Bytes) : (leaf P e D V).length = 18 :=
  th_length _ _ _

theorem otsLeaf_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P root M R V : Bytes}
    {e : Nat} (he : e < 2 ^ 32) (hVlen : V.length = 1296)
    (hPl : P.length = 18) (hrl : root.length = 18) (hRl : R.length = 18)
    (hP : L["parameter"]? = some (.fixedBytes n18 P))
    (hRoot : L["pkRoot"]? = some (.fixedBytes n18 root))
    (hE : L["e"]? = some (.int e)) (hM : L["message"]? = some (.bytes (bs M)))
    (hR : L["randomizer"]? = some (.fixedBytes n18 R)) (hV : L["values"]? = some (.bytes (bs V))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "otsLeaf")
      (.returned s evm (some [.bool (decide (digitSum (digest R P root M e) = 147)),
        .fixedBytes n18 (leaf P e (digest R P root M e) V)])) := by
  set D := digest R P root M e with hDdef
  have hDlen : D.length = 18 := by simp [hDdef, digest]
  refine fb_of_br (br_call (argVals := [.fixedBytes n18 R, .fixedBytes n18 P, .fixedBytes n18 root,
      .int e, .bytes (bs M)]) ?_ lookup_messageDigest rfl
    (messageDigest_body (R := R) (P := P) (root := root) (M := M) he hRl hPl hrl (by lkx) (by lkx)
      (by lkx) (by lkx) (by lkx))
    (br_call (argVals := [.fixedBytes n18 D]) ?_ lookup_digits rfl
      (digits_body (D := D) (by lkx) hDlen)
    (br_let (ev_intLit 0) (br_for 72
      (fun k L => L["x"]? = some (.array (digitsArr D 72)) ∧ L["i"]? = some (.int k) ∧
        L["sum"]? = some (.int (psum D k)) ∧ L["parameter"]? = some (.fixedBytes n18 P) ∧
        L["e"]? = some (.int e) ∧ L["values"]? = some (.bytes (bs V)))
      (bl_let (ev_intLit 0) bl_nil) ⟨by lkx, by lkx, by lkx, by lkx, by lkx, by lkx⟩ ?_ ?_ ?_))))
  · simp only [leanxmss_ev, hR, hP, hRoot, hE, hM]
  · simp only [leanxmss_ev]; lk; simp [collapseReturns, hDdef]
  · rintro k L' hk ⟨-, hI, -⟩
    simp only [leanxmss_ev, hI]; simp
  · rintro k L' hk ⟨hX, hI, hS, hP', hE', hV'⟩
    refine bo_assign (v := .int (psum D (k + 1))) hS ?_
      (bo_nil ⟨_, bl_assign (v := .int ((k + 1 : Nat) : Int)) (by lkx) ?_ bl_nil,
        by lkx, by lkx, by lkx, by lkx, by lkx, by lkx⟩)
    · simp only [leanxmss_ev, hS, hX, hI, index_digits D k hk, psum_succ]; push_cast; rfl
    · simp only [leanxmss_ev]; lk; simp only [hI, leanxmss_ev]; push_cast; rfl
  · rintro L' ⟨hX, hI, hS, hP', hE', hV'⟩
    refine br_let (v := .bool (decide (digitSum D = 147))) ?_
      (br_call (argVals := [.int 1, .int e, .int 0, .int 0]) ?_ lookup_adrs rfl
        ⟨_, adrs_body (t := 1) (k := e) (w2 := 0) (w3 := 0) (by decide) he (by decide) (by decide)
          (by lkx) (by lkx) (by lkx) (by lkx)⟩
      (br_call (argVals := [.fixedBytes n18 P, .int e, .array (digitsArr D 72), .bytes (bs V)]) ?_
        lookup_chainEnds rfl (chainEnds_body (P := P) (D := D) (V := V) he hVlen hPl (by lkx)
          (by lkx) (by lkx) (by lkx))
      (br_call (argVals := [.fixedBytes n18 P, .fixedBytes n22 (adrs 1 e 0 0),
          .bytes (bs (ends P e D V 72))]) ?_ lookup_th rfl
        ⟨_, th_body (P := P) (a := adrs 1 e 0 0) (x := ends P e D V 72) hPl (adrs_length _ _ _ _)
          (by lkx) (by lkx) (by lkx)⟩
      (br_return ?_))))
    · simp only [leanxmss_ev, hS]
      have h147 : ((psum D 72 : Nat) : Int) = 147 ↔ digitSum D = 147 := by
        rw [show (147 : Int) = ((147 : Nat) : Int) from rfl, Int.natCast_inj]; rfl
      exact congrArg (fun b => EvalResult.ok (Value.bool b)) (decide_eq_decide.mpr h147)
    · simp only [leanxmss_ev]; lk; simp only [leanxmss_ev, hE']
    · simp only [leanxmss_ev]; lk; simp only [leanxmss_ev, hE', hP', hX, hV']
    · simp only [leanxmss_ev]; lk; simp only [leanxmss_ev, hP', collapseReturns]
    · simp only [leanxmss_ev]; lk; simp [collapseReturns, leaf]

/-! ## `root` -/

section
variable (PK M S : Bytes)

/-- The leaf index of the signature `S`. -/
def sIdx : Nat := leSum (sl S 0 4) 4 % 2 ^ 32
/-- The digest of `M` under the key `PK` and the signature `S`. -/
def sDig : Bytes := digest (sl S 4 22) (sl PK 18 36) (sl PK 0 18) (sl M 0 36) (sIdx S)
/-- The root the signature `S` reaches. -/
def sReached : Bytes :=
  fold (sl PK 18 36) (sIdx S) (leaf (sl PK 18 36) (sIdx S) (sDig PK M S) (sl S 22 1318))
    (sl S 1318 1894) 32

end

theorem sIdx_lt (S : Bytes) : sIdx S < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem sl_length (l : Bytes) (s e : Nat) (h : e ≤ l.length) : (sl l s e).length = e - s := by
  simp [sl]; omega

theorem lookup_root : lookupCallable? contract "root" = some
    { params := [⟨"publicKey", .bytes⟩, ⟨"message", .bytes⟩, ⟨"signature", .bytes⟩],
      returnType := [.elem .bool, b18], body := fnBody "root" } := rfl

theorem root_body {cfg : Config} {L imms : Store} {evm : EVM.State} {PK M S : Bytes}
    (hPKl : PK.length = 36) (hMl : M.length = 36) (hSl : S.length = 1894)
    (hPK : L["publicKey"]? = some (.bytes (bs PK))) (hM : L["message"]? = some (.bytes (bs M)))
    (hS : L["signature"]? = some (.bytes (bs S))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "root")
      (.returned s evm (some [.bool (decide (digitSum (sDig PK M S) = 147)),
        .fixedBytes n18 (sReached PK M S)])) := by
  have hroot : (sl PK 0 18).length = 18 := by rw [sl_length _ _ _ (by omega)]
  have hpar : (sl PK 18 36).length = 18 := by rw [sl_length _ _ _ (by omega)]
  have hrand : (sl S 4 22).length = 18 := by rw [sl_length _ _ _ (by omega)]
  refine fb_of_br (br_let (v := .fixedBytes n18 (sl PK 0 18)) ?_
    (br_let (v := .fixedBytes n18 (sl PK 18 36)) ?_
    (br_call (argVals := [.bytes (bs S)]) ?_ lookup_leafIndex rfl
      (leafIndex_body (S := S) (by lkx) (by omega))
    (br_call (argVals := [.fixedBytes n18 (sl PK 18 36), .fixedBytes n18 (sl PK 0 18),
        .int (sIdx S), .bytes (bs (sl M 0 36)), .fixedBytes n18 (sl S 4 22),
        .bytes (bs (sl S 22 1318))]) ?_
      lookup_otsLeaf rfl
      (otsLeaf_body (P := sl PK 18 36) (root := sl PK 0 18) (M := sl M 0 36) (R := sl S 4 22)
        (V := sl S 22 1318) (sIdx_lt S) (by rw [sl_length _ _ _ (by omega)]) hpar hroot hrand
        (by lkx) (by lkx) (by lkx) (by lkx) (by lkx) (by lkx))
    (br_call (argVals := [.fixedBytes n18 (sl PK 18 36), .int (sIdx S),
        .fixedBytes n18 (leaf (sl PK 18 36) (sIdx S) (sDig PK M S) (sl S 22 1318)),
        .bytes (bs (sl S 1318 1894))]) ?_ lookup_fold rfl
      (fold_body (P := sl PK 18 36) (leaf := leaf (sl PK 18 36) (sIdx S) (sDig PK M S) (sl S 22 1318))
        (path := sl S 1318 1894) (sIdx_lt S) (by rw [sl_length _ _ _ (by omega)]) hpar
        (leaf_length _ _ _ _) (by lkx) (by lkx) (by lkx) (by lkx))
    (br_return ?_))))))
  · evd [hPK]; simp [bs_extract, n18, cast_bytes_fixed, hPKl]
  · evd [hPK]; simp [bs_extract, n18, cast_bytes_fixed, hpar]
  · evd [hS]
  · evd [hS, hM]; simp [bs_extract, sIdx, n18, cast_bytes_fixed, hrand]
  · evd [hS]; simp [bs_extract, sIdx, sDig, tupleGetValue?]
  · evd; simp [tupleGetValue?, sDig, sReached, sIdx]

/-! ## `verify` -/

/-- What `verify` returns on a key, message and signature of the right lengths. -/
def sVerify (PK M S : Bytes) : Bool :=
  decide (digitSum (sDig PK M S) = 147) && decide (sReached PK M S = sl PK 0 18)

theorem lookup_verify : lookupCallable? contract "verify" = some
    { params := [⟨"publicKey", .bytes⟩, ⟨"message", .bytes⟩, ⟨"signature", .bytes⟩],
      returnType := [.elem .bool], body := fnBody "verify" } := rfl

theorem verify_body {cfg : Config} {L imms : Store} {evm : EVM.State} {PK M S : Bytes}
    (hPKl : PK.length = 36) (hMl : M.length = 36) (hSl : S.length = 1894)
    (hPK : L["publicKey"]? = some (.bytes (bs PK))) (hM : L["message"]? = some (.bytes (bs M)))
    (hS : L["signature"]? = some (.bytes (bs S))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "verify")
      (.returned s evm (some [.bool (sVerify PK M S)])) := by
  refine fb_of_br (br_ite_false ?_ (br_ite_false ?_ (br_ite_false ?_
    (br_call (argVals := [.bytes (bs PK), .bytes (bs M), .bytes (bs S)]) ?_ lookup_root rfl
      (root_body hPKl hMl hSl (by lkx) (by lkx) (by lkx))
      (br_return (evs_cons (ev_and ?_ ?_) evs_nil))))))
  · simp only [leanxmss_ev, ev_len_local (st := fr L imms) hPK]; simp [hPKl]
  · simp only [leanxmss_ev, ev_len_local (st := fr L imms) hM]; simp [hMl]
  · simp only [leanxmss_ev, ev_len_local (st := fr L imms) hS]; simp [hSl]
  · evd [hPK, hM, hS]
  · evd; simp [tupleGetValue?]
  · evd [hPK]
    simp [tupleGetValue?, bs_extract, n18, cast_bytes_fixed, bo_eq_fixed, hPKl]

/-! ## The `fallback` body -/

/-- The body of the `fallback`. -/
def fbBody : List Stmt := (contract.fallback.getD default).body

/-- The locals of the `fallback` on the calldata `cd`. -/
abbrev fbLocals (cd : ByteArray) : Store := (∅ : Store).insert "input" (.bytes cd)

theorem fallback_badlen {cfg : Config} {imms : Store} {evm : EVM.State} {cd : ByteArray}
    (h : cd.size ≠ 1966) :
    ExecFuncBody fork cfg (fr (fbLocals cd) imms) evm fbBody .reverted := by
  refine .execBlockRevert (bl_require_false ?_)
  simp only [leanxmss_ev, ev_len_local (st := fr (fbLocals cd) imms) (x := "input") (b := cd) (by lk)]
  have h' : ¬ ((cd.size : Int) = 1966) := by omega
  simp [h']

theorem fallback_reject {cfg : Config} {imms : Store} {evm : EVM.State} {C : Bytes}
    (hlen : C.length = 1966) (h : sVerify (sl C 0 36) (sl C 36 72) (sl C 72 1966) = false) :
    ExecFuncBody fork cfg (fr (fbLocals (bs C)) imms) evm fbBody .reverted := by
  obtain ⟨s, hv⟩ := verify_body (fork := fork) (cfg := cfg) (imms := imms) (evm := evm)
    (L := (((∅ : Store).insert "signature" (.bytes (bs (sl C 72 1966)))).insert "message"
      (.bytes (bs (sl C 36 72)))).insert "publicKey" (.bytes (bs (sl C 0 36))))
    (PK := sl C 0 36) (M := sl C 36 72) (S := sl C 72 1966)
    (by rw [sl_length _ _ _ (by omega)]) (by rw [sl_length _ _ _ (by omega)])
    (by rw [sl_length _ _ _ (by omega)]) (by lk) (by lk) (by lk)
  refine .execBlockRevert (bl_require ?_ (bl_call (argVals := [.bytes (bs (sl C 0 36)),
    .bytes (bs (sl C 36 72)), .bytes (bs (sl C 72 1966))]) ?_ lookup_verify rfl hv
    (bl_require_false ?_)))
  · simp only [leanxmss_ev, ev_len_local (st := fr (fbLocals (bs C)) imms) (x := "input") (b := bs C) (by lk)]
    simp [hlen]
  · evd; simp [bs_extract]
  · evd [h]

theorem fallback_accept {cfg : Config} {imms : Store} {evm : EVM.State} {C : Bytes}
    (hlen : C.length = 1966) (h : sVerify (sl C 0 36) (sl C 36 72) (sl C 72 1966) = true) :
    ∃ s, ExecFuncBody fork cfg (fr (fbLocals (bs C)) imms) evm fbBody
      (.returned s evm (some [.bytes (bs (be 32 1))])) := by
  obtain ⟨s, hv⟩ := verify_body (fork := fork) (cfg := cfg) (imms := imms) (evm := evm)
    (L := (((∅ : Store).insert "signature" (.bytes (bs (sl C 72 1966)))).insert "message"
      (.bytes (bs (sl C 36 72)))).insert "publicKey" (.bytes (bs (sl C 0 36))))
    (PK := sl C 0 36) (M := sl C 36 72) (S := sl C 72 1966)
    (by rw [sl_length _ _ _ (by omega)]) (by rw [sl_length _ _ _ (by omega)])
    (by rw [sl_length _ _ _ (by omega)]) (by lk) (by lk) (by lk)
  refine fb_of_br (br_require ?_ (br_call (argVals := [.bytes (bs (sl C 0 36)),
    .bytes (bs (sl C 36 72)), .bytes (bs (sl C 72 1966))]) ?_ lookup_verify rfl ⟨s, hv⟩
    (br_require ?_ (br_return ?_))))
  · simp only [leanxmss_ev, ev_len_local (st := fr (fbLocals (bs C)) imms) (x := "input") (b := bs C) (by lk)]
    simp [hlen]
  · evd; simp [bs_extract]
  · evd [h]
  · have h1 : encodePackedValue? (.elem (.int (.uint ⟨256, by decide⟩))) (.int 1) = some (be 32 1) :=
      encodePacked_uintN 256 1 (by decide) (by decide)
    evd [h1]

end LeanXMSS
