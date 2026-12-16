import LeanXMSS.PQValidatorRegistrations.SourceBasic

/-!
# PQValidatorRegistrations: the verifier of the specification

`verify` and its callees are the functions of `LeanXMSS/Verifier/SpecSyntax.lean`, copied into this
contract (`SpecChecks.lean` checks the copy).  Each returns its model function of
`LeanXMSS/Verifier/Model.lean`, as in `LeanXMSS/Verifier/SourceHash.lean`, `SourceChains.lean` and
`SourceVerify.lean`, whose statements and proofs these are, over a frame of this contract.  The
model functions and the contract-independent facts about them (`digitsArr`, `sIdx`, `sDig`,
`sReached`, `sVerify`, …) are those files', imported.
-/

open Stele ABI Ethereum
open LeanXMSS.Model

variable {fork : Ethereum.Fork}

namespace LeanXMSS.PQValidatorRegistrations

/-! ## The hash helpers: `adrs`, `fromLe`, `leafIndex`, `messageDigest`, `digits` -/

theorem lookup_adrs : lookupCallable? contract "adrs" = some
    { params := [⟨"typ", u8⟩, ⟨"keypair", u32⟩, ⟨"word2", u32⟩, ⟨"word3", u32⟩],
      returnType := [b22], body := fnBody "adrs" } := rfl

theorem adrs_eval {cfg : Config} {L imms : Store} {evm : EVM.State} {t k w2 w3 : Nat}
    (ht : t < 2 ^ 8) (hk : k < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32)
    (hT : L["typ"]? = some (.int t)) (hK : L["keypair"]? = some (.int k))
    (hW2 : L["word2"]? = some (.int w2)) (hW3 : L["word3"]? = some (.int w3)) :
    evalExprs? cfg (fr L imms) evm
      [.cast (.abiEncodePacked [(.bytes, .fixedBytesLit 0 [0]),
        (.bytes, .fixedBytesLit 7 [0, 0, 0, 0, 0, 0, 0, 0]),
        (.bytes, .cast (.var "typ") (.elem (.bytes 0))),
        (.bytes, .cast (.var "keypair") (.elem (.bytes 3))),
        (.bytes, .cast (.var "word2") (.elem (.bytes 3))),
        (.bytes, .cast (.var "word3") (.elem (.bytes 3)))]) (.elem (.bytes n22))] =
      .ok [.fixedBytes n22 (adrs t k w2 w3)] := by
  have b8 : (2 : Nat) ^ 8 ≤ 2 ^ 256 := by decide
  have b32 : (2 : Nat) ^ 32 ≤ 2 ^ 256 := by decide
  refine evs_cons (ev_cast (ev_packed
    (pk_cons (ev_fixedBytesLit _ _) (enc_cat _ _ rfl) <|
     pk_cons (ev_fixedBytesLit _ _) (enc_cat _ _ rfl) <|
     pk_cons (ev_cast (ev_var' hT) (cast_int_fixed 0 t (lt_of_lt_of_le ht b8)))
       (enc_cat _ _ (be_length _ _)) <|
     pk_cons (ev_cast (ev_var' hK) (cast_int_fixed 3 k (lt_of_lt_of_le hk b32)))
       (enc_cat _ _ (be_length _ _)) <|
     pk_cons (ev_cast (ev_var' hW2) (cast_int_fixed 3 w2 (lt_of_lt_of_le h2 b32)))
       (enc_cat _ _ (be_length _ _)) <|
     pk_cons (ev_cast (ev_var' hW3) (cast_int_fixed 3 w3 (lt_of_lt_of_le h3 b32)))
       (enc_cat _ _ (be_length _ _)) pk_nil)) ?_) evs_nil
  refine (congrArg (fun l => castValue? (.bytes (bs l)) (.elem (.bytes n22))) ?_).trans
    (cast_bytes_fixed n22 _ (adrs_length t k w2 w3))
  simp [adrs, be]

theorem adrs_body {cfg : Config} {L imms : Store} {evm : EVM.State} {t k w2 w3 : Nat}
    (ht : t < 2 ^ 8) (hk : k < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32)
    (hT : L["typ"]? = some (.int t)) (hK : L["keypair"]? = some (.int k))
    (hW2 : L["word2"]? = some (.int w2)) (hW3 : L["word3"]? = some (.int w3)) :
    ExecFuncBody fork cfg (fr L imms) evm (fnBody "adrs")
      (.returned (fr L imms) evm (some [.fixedBytes n22 (adrs t k w2 w3)])) :=
  fbody_return (adrs_eval ht hk h2 h3 hT hK hW2 hW3)

theorem lookup_fromLe : lookupCallable? contract "fromLe" = some
    { params := [⟨"encoded", .bytes⟩], returnType := [u256], body := fnBody "fromLe" } := rfl

theorem fromLe_body {cfg : Config} {L imms : Store} {evm : EVM.State} {l : Bytes}
    (hE : L["encoded"]? = some (.bytes (bs l))) (hl : l.length ≤ 32) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "fromLe")
      (.returned s evm (some [.int (leSum l l.length)])) := by
  refine fb_of_br (br_let (ev_intLit 0) (br_for l.length
    (fun k L => L["encoded"]? = some (.bytes (bs l)) ∧ L["i"]? = some (.int k) ∧
      L["z"]? = some (.int (leSum l k)))
    (bl_let (ev_intLit 0) bl_nil) ⟨by lk; exact hE, by lk, by lk; rfl⟩ ?_ ?_ ?_))
  · intro k L' hk ⟨hE', hI, hZ⟩
    simp only [leanxmss_ev, hI, ev_len_local (st := fr L' imms) hE', bs_size]
    simp
  · intro k L' hk ⟨hE', hI, hZ⟩
    refine ⟨_, bl_assign (v := .int (leSum l (k + 1))) hZ ?_ bl_nil, _,
      bl_assign (v := .int ((k + 1 : Nat) : Int)) (by lk; exact hI) ?_ bl_nil, ?_, ?_, ?_⟩
    · have hb := (l.getD k 0).toNat_lt
      have hsh : (l.getD k 0).toNat * 2 ^ (8 * k) < 2 ^ 256 :=
        calc (l.getD k 0).toNat * 2 ^ (8 * k) < 2 ^ 8 * 2 ^ (8 * k) :=
              Nat.mul_lt_mul_of_pos_right (by simpa using hb) (Nat.pow_pos (by decide))
          _ = 2 ^ (8 + 8 * k) := (Nat.pow_add 2 8 (8 * k)).symm
          _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [leanxmss_ev, hZ, hI, hE', index_bytes l k hk, cast_u8,
        cast_nat_uint 256 _ _ (lt_of_lt_of_le (l.getD k 0).toNat_lt (by decide)),
        show (8 : Int) * (k : Int) = ((8 * k : Nat) : Int) by push_cast; ring,
        bo_shl_u256 _ _ _ (show 8 * k < 256 by omega) hsh]
      simp only [leSum]; push_cast; ring_nf
    · simp only [leanxmss_ev]; lk; simp only [hI, leanxmss_ev]; push_cast; rfl
    · lk; exact hE'
    · lk
    · lk
  · intro L' ⟨hE', hI, hZ⟩
    exact br_return (by simp only [leanxmss_ev, hZ])

theorem lookup_leafIndex : lookupCallable? contract "leafIndex" = some
    { params := [⟨"signature", .bytes⟩], returnType := [u32], body := fnBody "leafIndex" } := rfl

theorem leafIndex_body {cfg : Config} {L imms : Store} {evm : EVM.State} {S : Bytes}
    (hS : L["signature"]? = some (.bytes (bs S))) (h4 : 4 ≤ S.length) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "leafIndex")
      (.returned s evm (some [.int ((leSum (sl S 0 4) 4 % 2 ^ 32 : Nat) : Int)])) := by
  have hlen : (sl S 0 4).length = 4 := by simp [sl]; omega
  refine fb_of_br (br_call (argVals := [.bytes (bs (sl S 0 4))]) ?_ lookup_fromLe rfl
    (fromLe_body (l := sl S 0 4) (by lk) (by omega)) ?_)
  · simp only [leanxmss_ev, hS]
    rw [slice_ok _ 0 4 (by omega) (by omega) (by simp; omega)]
    simp [bs_extract]
  · refine br_return ?_
    simp only [leanxmss_ev]; lk
    simp only [collapseReturns, hlen, leanxmss_ev]
    push_cast; rfl

theorem lookup_messageDigest : lookupCallable? contract "messageDigest" = some
    { params := [⟨"randomizer", b18⟩, ⟨"parameter", b18⟩, ⟨"pkRoot", b18⟩, ⟨"e", u32⟩,
        ⟨"message", .bytes⟩], returnType := [b18], body := fnBody "messageDigest" } := rfl

theorem messageDigest_body {cfg : Config} {L imms : Store} {evm : EVM.State} {R P root M : Bytes}
    {e : Nat} (he : e < 2 ^ 32) (hRl : R.length = 18) (hPl : P.length = 18)
    (hrl : root.length = 18)
    (hR : L["randomizer"]? = some (.fixedBytes n18 R)) (hP : L["parameter"]? = some (.fixedBytes n18 P))
    (hRoot : L["pkRoot"]? = some (.fixedBytes n18 root)) (hE : L["e"]? = some (.int e))
    (hM : L["message"]? = some (.bytes (bs M))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "messageDigest")
      (.returned s evm (some [.fixedBytes n18 (digest R P root M e)])) := by
  have hF : encodePackedValue? .bytes (.fixedBytes ⟨27, by decide⟩
      [0, 26, 108, 101, 97, 110, 88, 77, 83, 83, 58, 110, 49, 56, 58, 104, 51, 50, 58, 119, 52, 118,
        55, 50, 84, 49, 52, 55]) = some frame := enc_cat _ _ rfl
  refine fb_of_br (br_return (evs_congr (evs_cons (ev_cast (ev_keccak
    (ev_packed (pk_cons (ev_var' hR) (enc_cat _ _ hRl) (pk_cons (ev_var' hP) (enc_cat _ _ hPl)
      (pk_cons (ev_var' hRoot) (enc_cat _ _ hrl) (pk_cons (ev_const const_FRAME) hF
        (pk_cons (ev_var' hM) (enc_bytes _)
          (pk_cons (ev_cast (ev_var' hE) (cast_int_fixed 3 e (lt_of_lt_of_le he (by decide))))
            (enc_cat _ _ (be_length _ _)) pk_nil))))))))
    (cast_kec_18 _ _)) evs_nil) ?_))
  simp only [bs_toList, List.append_nil, digest, kec, List.append_assoc]
  rfl

theorem lookup_digits : lookupCallable? contract "digits" = some
    { params := [⟨"digest", b18⟩], returnType := [.dynamicArray u256], body := fnBody "digits" } := rfl

theorem digits_body {cfg : Config} {L imms : Store} {evm : EVM.State} {D : Bytes}
    (hD : L["digest"]? = some (.fixedBytes n18 D)) (hlen : D.length = 18) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "digits")
      (.returned s evm (some [.array (digitsArr D 72)])) := by
  refine fb_of_br (br_let (v := .array (List.replicate 72 (.int 0))) ?_ (br_for 72
    (fun k L => L["digest"]? = some (.fixedBytes n18 D) ∧ L["i"]? = some (.int k) ∧
      L["x"]? = some (.array (digitsArr D k)))
    (bl_let (ev_intLit 0) bl_nil) ⟨by lk; exact hD, by lk, by lk; rw [digitsArr_zero]⟩ ?_ ?_ ?_))
  · simp only [leanxmss_ev, evx_newArray]; rw [if_neg (by decide)]; simp [defaultValue?]
  · intro k L' hk ⟨hD', hI, hX⟩
    simp only [leanxmss_ev, hI]; simp
  · intro k L' hk ⟨hD', hI, hX⟩
    refine ⟨_, bl_assign_idx (v := .int (digit D k : Int)) hX hI (by simp [digitsArr]; omega) ?_ bl_nil,
      _, bl_assign (v := .int ((k + 1 : Nat) : Int)) (by lk; exact hI) ?_ bl_nil, ?_, ?_, ?_⟩
    · simp only [leanxmss_ev, hD', hI]
      have hb := (D.getD (k / 4) 0).toNat_lt
      rw [bo_div _ _ (by decide), show (k : Int) / 4 = ((k / 4 : Nat) : Int) by omega]
      simp only [er_ok_bind]
      rw [index_fixed n18 D (k / 4) hlen (by omega)]
      simp only [er_ok_bind, cast_u8, ofOption_some]
      rw [bo_mod _ _ (by decide), show (k : Int) % 4 = ((k % 4 : Nat) : Int) by omega]
      simp only [er_ok_bind, bo_mul, bo_sub]
      rw [show (6 : Int) - 2 * ((k % 4 : Nat) : Int) = ((6 - 2 * (k % 4) : Nat) : Int) by omega,
        bo_shr_u 8 _ _ _ (by simpa using hb) (by omega), er_ok_bind,
        show (3 : Int) = ((3 : Nat) : Int) from rfl,
        bo_and_u 8 _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by simpa using hb)) (by decide)]
      congr 2
      rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      rfl
    · simp only [leanxmss_ev]; lk; simp only [hI, leanxmss_ev]; push_cast; rfl
    · lk; exact hD'
    · lk
    · lk; rw [digitsArr_succ D k hk]
  · intro L' ⟨hD', hI, hX⟩
    exact br_return (by simp only [leanxmss_ev, hX])

/-! ## The chains and the tree: `parent`, `fold`, `chainEnds` -/

theorem lookup_parent : lookupCallable? contract "parent" = some
    { params := [⟨"parameter", b18⟩, ⟨"e", u32⟩, ⟨"level", u256⟩, ⟨"node", b18⟩,
        ⟨"sibling", b18⟩], returnType := [b18], body := fnBody "parent" } := rfl

theorem parent_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P node sib : Bytes}
    {e lvl : Nat} (he : e < 2 ^ 32) (hl : lvl < 32)
    (hPl : P.length = 18) (hNl : node.length = 18) (hSl : sib.length = 18)
    (hP : L["parameter"]? = some (.fixedBytes n18 P)) (hE : L["e"]? = some (.int e))
    (hL : L["level"]? = some (.int lvl)) (hN : L["node"]? = some (.fixedBytes n18 node))
    (hS : L["sibling"]? = some (.fixedBytes n18 sib)) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "parent")
      (.returned s evm (some [.fixedBytes n18 (parent P e lvl node sib)])) := by
  have hsw : (e / 2 ^ lvl) &&& 1 = e / 2 ^ lvl % 2 := by
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hw3 : e / 2 ^ (lvl + 1) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) he
  refine fb_of_br (br_let (v := .bool (decide (e / 2 ^ lvl % 2 = 1))) ?_
    (br_call (argVals := [.int 2, .int 0, .int ((lvl + 1 : Nat) : Int),
        .int ((e / 2 ^ (lvl + 1) : Nat) : Int)]) ?_ lookup_adrs rfl
      ⟨_, adrs_body (t := 2) (k := 0) (w2 := lvl + 1) (w3 := e / 2 ^ (lvl + 1)) (by decide) (by decide) (by omega) hw3 (by lk) (by lk) (by lk)
        (by lk)⟩
    (br_call (argVals := [.fixedBytes n18 P, .fixedBytes n22 (adrs 2 0 (lvl + 1) (e / 2 ^ (lvl + 1))),
        .bytes (bs (if e / 2 ^ lvl % 2 = 1 then sib ++ node else node ++ sib))]) ?_ lookup_th rfl
      ⟨_, th_body (P := P) (a := adrs 2 0 (lvl + 1) (e / 2 ^ (lvl + 1)))
        (x := if e / 2 ^ lvl % 2 = 1 then sib ++ node else node ++ sib) hPl (adrs_length _ _ _ _)
        (by lk) (by lk) (by lk)⟩
      (br_return ?_))))
  · simp only [leanxmss_ev, hE, hL]
    rw [bo_shr_u 32 _ _ _ he hl, er_ok_bind, show (1 : Int) = ((1 : Nat) : Int) from rfl,
      bo_and_u 32 _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) he) (by decide), er_ok_bind, hsw,
      bo_eq _ _ (by simp) (by simp), value_int_beq]
    simp only [Nat.cast_one]
    exact congrArg (fun b => EvalResult.ok (Value.bool b)) (decide_eq_decide.mpr Int.natCast_inj)
  · simp only [leanxmss_ev]; lk; simp only [hE, hL, leanxmss_ev]
    rw [show (lvl : Int) + 1 = ((lvl + 1 : Nat) : Int) by push_cast; rfl,
      emod_nat e 64 (lt_trans he (by decide)), bo_shr_u 64 _ _ _ (by omega) (by omega)]
    simp only [leanxmss_ev, emod_nat (lvl + 1) 32 (by omega), emod_nat _ 32 hw3]
  · simp only [leanxmss_ev]; lk
    simp only [hP, hN, hS, collapseReturns, leanxmss_ev, enc_cat n18 node hNl, enc_cat n18 sib hSl]
    by_cases hp : e / 2 ^ lvl % 2 = 1 <;> simp [hp]
  · simp only [leanxmss_ev]; lk; simp [collapseReturns, parent]

theorem lookup_fold : lookupCallable? contract "fold" = some
    { params := [⟨"parameter", b18⟩, ⟨"e", u32⟩, ⟨"leaf", b18⟩, ⟨"path", .bytes⟩],
      returnType := [b18], body := fnBody "fold" } := rfl

theorem fold_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P leaf path : Bytes} {e : Nat}
    (he : e < 2 ^ 32) (hlen : path.length = 576) (hPl : P.length = 18) (hLl : leaf.length = 18)
    (hP : L["parameter"]? = some (.fixedBytes n18 P)) (hE : L["e"]? = some (.int e))
    (hLf : L["leaf"]? = some (.fixedBytes n18 leaf)) (hPa : L["path"]? = some (.bytes (bs path))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "fold")
      (.returned s evm (some [.fixedBytes n18 (fold P e leaf path 32)])) := by
  refine fb_of_br (br_let (ev_var' hLf) (br_for 32
    (fun k L => L["parameter"]? = some (.fixedBytes n18 P) ∧ L["e"]? = some (.int e) ∧
      L["path"]? = some (.bytes (bs path)) ∧ L["level"]? = some (.int k) ∧
      L["node"]? = some (.fixedBytes n18 (fold P e leaf path k)))
    (bl_let (ev_intLit 0) bl_nil)
    ⟨by lk; exact hP, by lk; exact hE, by lk; exact hPa, by lk, by lk; rfl⟩ ?_ ?_ ?_))
  · rintro k L' hk ⟨-, -, -, hL, -⟩
    simp only [leanxmss_ev, hL]; simp
  · rintro k L' hk ⟨hP', hE', hPa', hL, hN⟩
    have hsl := sl_length18 path k (by omega)
    refine ⟨_, bl_call (argVals := [.fixedBytes n18 P, .int e, .int k,
          .fixedBytes n18 (fold P e leaf path k),
          .fixedBytes n18 (sl path (18 * k) (18 * k + 18))]) ?_ lookup_parent rfl
        (parent_body (P := P) (node := fold P e leaf path k) (sib := sl path (18 * k) (18 * k + 18))
          (e := e) (lvl := k) he hk hPl (fold_length _ _ _ _ hLl _) hsl
          (by lk) (by lk) (by lk) (by lk) (by lk)).choose_spec
        (bl_assign (by lk; exact hN) (by simp only [leanxmss_ev]; lk; rfl) bl_nil),
      _, bl_assign (v := .int ((k + 1 : Nat) : Int)) (by lk; exact hL) ?_ bl_nil,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [leanxmss_ev, hP', hE', hL, hN, hPa']
      rw [slice_ok _ _ _ (by omega) (by omega) (by simp; omega)]
      simp only [bs_extract, er_ok_bind]
      rw [show (18 * (k : Int)).toNat = 18 * k by omega, show (18 * (k : Int) + 18).toNat = 18 * k + 18 by omega]
      simp only [cast_bytes_fixed n18 _ hsl, ofOption_some, er_ok_bind]
    · simp only [leanxmss_ev]; lk; simp only [hL, leanxmss_ev]; push_cast; rfl
    · lk; exact hP'
    · lk; exact hE'
    · lk; exact hPa'
    · lk
    · lk; simp [collapseReturns, fold]
  · rintro L' ⟨-, -, -, -, hN⟩
    exact br_return (by simp only [leanxmss_ev, hN])

theorem lookup_chainEnds : lookupCallable? contract "chainEnds" = some
    { params := [⟨"parameter", b18⟩, ⟨"e", u32⟩, ⟨"x", .dynamicArray u256⟩, ⟨"values", .bytes⟩],
      returnType := [.bytes], body := fnBody "chainEnds" } := rfl

theorem chainEnds_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P D V : Bytes} {e : Nat}
    (he : e < 2 ^ 32) (hlen : V.length = 1296) (hPl : P.length = 18)
    (hP : L["parameter"]? = some (.fixedBytes n18 P)) (hE : L["e"]? = some (.int e))
    (hX : L["x"]? = some (.array (digitsArr D 72))) (hV : L["values"]? = some (.bytes (bs V))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "chainEnds")
      (.returned s evm (some [.bytes (bs (ends P e D V 72))])) := by
  refine fb_of_br (br_let (v := .bytes (bs [])) (by simp only [leanxmss_ev]; rfl) (br_for 72
    (fun k L => L["parameter"]? = some (.fixedBytes n18 P) ∧ L["e"]? = some (.int e) ∧
      L["x"]? = some (.array (digitsArr D 72)) ∧ L["values"]? = some (.bytes (bs V)) ∧
      L["i"]? = some (.int k) ∧ L["ends"]? = some (.bytes (bs (ends P e D V k))))
    (bl_let (ev_intLit 0) bl_nil)
    ⟨by lkx, by lkx, by lkx, by lkx, by lkx, by lk; rfl⟩ ?_ ?_ ?_))
  · rintro k L' hk ⟨-, -, -, -, hI, -⟩
    simp only [leanxmss_ev, hI]; simp
  · rintro k L' hk ⟨hP', hE', hX', hV', hI, hEn⟩
    have hd := digit_lt D k
    have hsl := sl_length18 V k (by omega)
    -- the inner loop walks chain `k` from position `digit D k` to 3
    refine bo_let (v := .fixedBytes n18 (sl V (18 * k) (18 * k + 18))) ?_
      (bo_for (3 - digit D k) (fun j L => L["parameter"]? = some (.fixedBytes n18 P) ∧
          L["e"]? = some (.int e) ∧ L["x"]? = some (.array (digitsArr D 72)) ∧
          L["values"]? = some (.bytes (bs V)) ∧ L["i"]? = some (.int k) ∧
          L["ends"]? = some (.bytes (bs (ends P e D V k))) ∧
          L["position"]? = some (.int ((digit D k + j : Nat) : Int)) ∧
          ∃ w, L["value"]? = some (.fixedBytes n18 w) ∧ w.length = 18 ∧
            chainFrom P e k (digit D k + j) w =
              chainFrom P e k (digit D k) (sl V (18 * k) (18 * k + 18)))
        (bl_let (v := .int (digit D k : Int)) ?_ bl_nil)
        ⟨by lkx, by lkx, by lkx, by lkx, by lkx, by lkx, by lkx, _, by lkx, hsl, rfl⟩ ?_ ?_ ?_)
    · simp only [leanxmss_ev, hV', hI]
      rw [slice_ok _ _ _ (by omega) (by omega) (by simp; omega)]
      simp only [bs_extract]
      rw [show (18 * (k : Int)).toNat = 18 * k by omega,
        show (18 * (k : Int) + 18).toNat = 18 * k + 18 by omega]
      simp only [cast_bytes_fixed n18 _ hsl, ofOption_some, er_ok_bind]
    · simp only [leanxmss_ev]; lk; simp only [hX', hI, ofOption_some, er_ok_bind, index_digits D k hk]
    · rintro j L'' hj ⟨-, -, -, -, -, -, hPos, -⟩
      simp only [leanxmss_ev, hPos]; simp; omega
    · rintro j L'' hj ⟨hP'', hE'', hX'', hV'', hI'', hEn'', hPos, w, hW, hwl, hC⟩
      refine bo_call (argVals := [.int 0, .int e, .int k, .int ((digit D k + j : Nat) : Int)]) ?_
        lookup_adrs rfl ⟨_, adrs_body (t := 0) (k := e) (w2 := k) (w3 := digit D k + j) (by decide)
          he (by omega) (by omega) (by lkx) (by lkx) (by lkx) (by lkx)⟩
        (bo_call (argVals := [.fixedBytes n18 P, .fixedBytes n22 (adrs 0 e k (digit D k + j)),
            .bytes (bs w)])
          ?_ lookup_th rfl ⟨_, th_body (P := P) (a := adrs 0 e k (digit D k + j)) (x := w)
            hPl (adrs_length _ _ _ _) (by lkx) (by lkx) (by lkx)⟩
          (bo_assign (by lkx) (by simp only [leanxmss_ev]; lk; rfl)
            (bo_nil (bo_assign (v := .int ((digit D k + (j + 1) : Nat) : Int)) (by lkx) ?_
              (bo_nil ⟨by lkx, by lkx, by lkx, by lkx, by lkx, by lkx, by lkx,
                th P (adrs 0 e k (digit D k + j)) w, by lk; rfl, th_length _ _ _, ?_⟩)))))
      · simp only [leanxmss_ev, hE'', hI'', hPos, emod_nat k 32 (by omega),
          emod_nat (digit D k + j) 32 (by omega)]
      · simp only [leanxmss_ev]; lk
        simp only [leanxmss_ev, hP'', hW, collapseReturns, enc_cat n18 w hwl, List.append_nil]
      · simp only [leanxmss_ev]; lk; simp only [hPos, leanxmss_ev]; push_cast; ring_nf
      · rw [← Nat.add_assoc, chainFrom_step _ _ _ _ _ (by omega), hC]
    · rintro L'' ⟨hP'', hE'', hX'', hV'', hI'', hEn'', hPos, w, hW, hwl, hC⟩
      rw [show digit D k + (3 - digit D k) = 3 by omega, chainFrom_three] at hC
      subst hC
      refine bo_assign (v := .bytes (bs (ends P e D V (k + 1)))) (by lkx) ?_
        (bo_nil ⟨_, bl_assign (v := .int ((k + 1 : Nat) : Int)) (by lkx) ?_ bl_nil,
          by lkx, by lkx, by lkx, by lkx, by lkx, by lkx⟩)
      · simp only [leanxmss_ev, hEn'', hW, enc_bytes, enc_cat n18 _ hwl, bs_toList,
          List.append_nil, ends]
      · simp only [leanxmss_ev]; lk; simp only [hI'', leanxmss_ev]; push_cast; rfl
  · rintro L' ⟨-, -, -, -, -, hEn⟩
    exact br_return (by simp only [leanxmss_ev, hEn])

/-! ## `otsLeaf`, `root`, `verify` -/

theorem lookup_otsLeaf : lookupCallable? contract "otsLeaf" = some
    { params := [⟨"parameter", b18⟩, ⟨"pkRoot", b18⟩, ⟨"e", u32⟩, ⟨"message", .bytes⟩,
        ⟨"randomizer", b18⟩, ⟨"values", .bytes⟩],
      returnType := [.elem .bool, b18], body := fnBody "otsLeaf" } := rfl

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

end LeanXMSS.PQValidatorRegistrations
