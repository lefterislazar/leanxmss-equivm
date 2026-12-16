import LeanXMSS.Verifier.SourceBasic

/-!
# LeanXmssVerifier: the hash helpers of the specification

`adrs`, `messageDigest`, `fromLe`, `leafIndex` and `digits` return their model functions.
-/

open Stele ABI Ethereum
open LeanXMSS.Model

variable {fork : Ethereum.Fork}

namespace LeanXMSS

theorem word_eq_ofNat (n : Nat) : EVM.word n = UInt256.ofNat n := by
  cases h : UInt256.ofNat n with
  | mk v => simp only [EVM.word, EVM.uintN, EVM.twoPow]; rw [← h]; rfl

/-- `abi.encodePacked(uintN(v))` for `0 ≤ v < 2^N`. -/
theorem encodePacked_uint (bits : ABI.BitWidth) (v : Int) (h8 : bits.val % 8 = 0)
    (hb : 0 < bits.val) (hle : bits.val ≤ 256) (h0 : 0 ≤ v) (hv : v < 2 ^ bits.val) :
    encodePackedValue? (.elem (.int (.uint bits))) (.int v) = some (be (bits.val / 8) v.toNat) := by
  have hv' : v.toNat < 2 ^ bits.val := by rw [Int.toNat_lt h0]; exact_mod_cast hv
  simp only [encodePackedValue?, encodeABIWord?, if_neg (show ¬ bits.val = 0 by omega),
    if_pos (show 0 ≤ v ∧ v < Int.ofNat (EVM.twoPow bits.val) by
      simp only [EVM.twoPow]; exact ⟨h0, by exact_mod_cast hv⟩),
    word_eq_ofNat]
  show some (List.drop (32 - bits.val / 8) (EVM.Word.toBytesBE (UInt256.ofNat v.toNat))) = _
  rw [toBytesBE_drop_eq_be _ _ (by omega) (lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by decide) hle))]

/-- The `uint256` parameter type. -/
abbrev u256 : StorageType := .elem (.int (.uint ⟨256, by decide⟩))
/-- The `uint32` and `uint8` parameter types. -/
abbrev u32 : StorageType := .elem (.int (.uint ⟨32, by decide⟩))
abbrev u8 : StorageType := .elem (.int (.uint ⟨8, by decide⟩))
/-- The `bytes18` and `bytes22` parameter types. -/
abbrev b18 : StorageType := .elem (.bytes n18)
abbrev b22 : StorageType := .elem (.bytes n22)

theorem encodePacked_uint_nat (bits : ABI.BitWidth) (v : Nat) (h8 : bits.val % 8 = 0)
    (hb : 0 < bits.val) (hle : bits.val ≤ 256) (hv : v < 2 ^ bits.val) :
    encodePackedValue? (.elem (.int (.uint bits))) (.int (v : Int)) = some (be (bits.val / 8) v) := by
  rw [encodePacked_uint bits v h8 hb hle (by omega) (by exact_mod_cast hv), Int.toNat_natCast]

/-- `abi.encodePacked(uintN(v))` for the width `⟨n, h⟩`. -/
theorem encodePacked_uintN (n v : Nat) (h : 0 < n ∧ n ≤ 256 ∧ n % 8 = 0) (hv : v < 2 ^ n) :
    encodePackedValue? (.elem (.int (.uint ⟨n, h⟩))) (.int (v : Int)) = some (be (n / 8) v) :=
  encodePacked_uint_nat ⟨n, h⟩ v h.2.2 h.1 h.2.1 hv

theorem encodePacked_uintN_zero (n : Nat) (h : 0 < n ∧ n ≤ 256 ∧ n % 8 = 0) :
    encodePackedValue? (.elem (.int (.uint ⟨n, h⟩))) (.int 0) = some (be (n / 8) 0) :=
  encodePacked_uintN n 0 h (Nat.pow_pos (by decide))

theorem lookup_adrs : lookupCallable? contract "adrs" = some
    { params := [⟨"typ", u8⟩, ⟨"keypair", u32⟩, ⟨"word2", u32⟩, ⟨"word3", u32⟩],
      returnType := [b22], body := fnBody "adrs" } := rfl

theorem adrs_length (t k w2 w3 : Nat) : (adrs t k w2 w3).length = 22 := by simp [adrs, be_length]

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

/-! ## `fromLe` -/

/-- The `uint8` of a one-byte `bytes1`. -/
theorem cast_u8 (b : UInt8) (h) :
    castValue? (.fixedBytes ⟨0, by decide⟩ [b]) (.elem (.int (.uint ⟨8, h⟩))) = some (.int b.toNat) := by
  simp [castValue?, fixedBytesToNat?, fixedBytesValid, fixedBytesSize, Ethereum.fromBytesBigEndian,
    Ethereum.fromBytes']

theorem index_bytes (l : Bytes) (i : Nat) (h : i < l.length) :
    evalIndex? (.bytes (bs l)) (.int (i : Int)) = .ok (.fixedBytes ⟨0, by decide⟩ [l.getD i 0]) := by
  simp [evalIndex?, evalByteIndex?, h, lookupNth?_eq]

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


/-! ## `leafIndex` -/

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

/-! ## `messageDigest` -/

theorem lookup_messageDigest : lookupCallable? contract "messageDigest" = some
    { params := [⟨"randomizer", b18⟩, ⟨"parameter", b18⟩, ⟨"pkRoot", b18⟩, ⟨"e", u32⟩,
        ⟨"message", .bytes⟩], returnType := [b18], body := fnBody "messageDigest" } := rfl

theorem digest_length (R P root M : Bytes) (e : Nat) : (digest R P root M e).length = 18 := by
  simp [digest]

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

/-! ## `digits` -/

/-- The array `x` after `k` iterations of the loop of `digits`. -/
def digitsArr (D : Bytes) (k : Nat) : List Value :=
  (List.range 72).map fun j => .int (if j < k then (digit D j : Int) else 0)

theorem digitsArr_zero (D : Bytes) : digitsArr D 0 = List.replicate 72 (.int 0) := by
  apply List.ext_getElem <;> simp [digitsArr]

theorem digitsArr_succ (D : Bytes) (k : Nat) (hk : k < 72) :
    (digitsArr D k).set k (.int (digit D k : Int)) = digitsArr D (k + 1) := by
  apply List.ext_getElem
  · simp [digitsArr]
  · intro j h1 h2
    simp only [List.getElem_set, digitsArr, List.getElem_map, List.getElem_range]
    by_cases hj : k = j
    · subst hj; simp
    · rw [if_neg hj]; congr 2; by_cases h : j < k <;> simp [h] <;> omega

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

end LeanXMSS
