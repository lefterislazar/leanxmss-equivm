import LeanXMSS.PQValidatorRegistrations.TraceVBlocks

/-!
# The verifier of `PQValidatorRegistrations`: the message, the digest and the codeword check
(pc 231–524)

The verifier reads its input `C = vInput cd` (`VerifyModel.lean`) from the calldata `cd`: byte
`j` of `C` is calldata byte `48 + j`, except the message `C[36 : 72]`, which block 231 computes
(`keccak256(POP_DOMAIN ‖ chain_id ‖ cd[0 : 84]) ‖ 0^4`) and writes straight into the digest buffer.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach LeanXMSS.Model
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

/-! ## The input of the verifier, from the calldata -/

-- LIBRARY CANDIDATE
theorem list_ext_getD (a b : Bytes) (hl : a.length = b.length)
    (h : ∀ j < a.length, a.getD j 0 = b.getD j 0) : a = b := by
  apply List.ext_getElem hl
  intro j h1 h2
  have e := h j h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e

theorem vIn_getD' (cd : Bytes) (hl : cd.length = 2014) (j : Nat) (hj : j < 1966) :
    (vInput cd).getD j 0 = if j < 36 ∨ 72 ≤ j then cd.getD (48 + j) 0 else (vMsg cd).getD (j - 36) 0 := by
  have h1 : (sl cd 48 84).length = 36 := sl_length' _ _ _ (by omega)
  unfold vInput
  rw [getD_app, List.length_append, h1, vMsg_length, getD_app, h1]
  split_ifs <;> first | omega | (rw [getD_sl, if_pos (by omega)]; try (congr 1; omega)) | rfl

theorem vIn_getD (cd : Bytes) (hl : cd.length = 2014) (j : Nat) (hj : j < 1966) (hk : j < 36 ∨ 72 ≤ j) :
    (vInput cd).getD j 0 = cd.getD (48 + j) 0 := by
  rw [vIn_getD' _ hl _ hj, if_pos hk]

theorem vIn_msg (cd : Bytes) (hl : cd.length = 2014) : sl (vInput cd) 36 72 = vMsg cd := by
  apply list_ext_getD _ _ (by rw [sl_length' _ _ _ (by rw [vInput_length _ hl]; omega), vMsg_length])
  intro j hj
  rw [sl_length' _ _ _ (by rw [vInput_length _ hl]; omega)] at hj
  rw [getD_sl, if_pos hj, vIn_getD' _ hl _ (by omega), if_neg (by omega)]
  congr 1; omega

theorem vIn_sl (cd : Bytes) (hl : cd.length = 2014) (s e : Nat) (hse : s ≤ e) (he : e ≤ 1966)
    (hk : e ≤ 36 ∨ 72 ≤ s) : sl (vInput cd) s e = sl cd (48 + s) (48 + e) := by
  apply list_ext_getD _ _ (by rw [sl_length' _ _ _ (by rw [vInput_length _ hl]; omega),
    sl_length' _ _ _ (by omega)]; omega)
  intro j hj
  rw [sl_length' _ _ _ (by rw [vInput_length _ hl]; omega)] at hj
  rw [getD_sl, getD_sl, if_pos hj, if_pos (by omega), vIn_getD _ hl _ (by omega) (by omega)]
  congr 1; omega


theorem cd_len (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) : ee.calldata.toList.length = 2014 := by
  simp [Reasoning.Theory.byteArray_toList_eq, hsz]

/-- The verifier's input. -/
abbrev vC (ee : ExecutionEnv) : Bytes := vInput ee.calldata.toList

theorem vC_len (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) : (vC ee).length = 1966 :=
  vInput_length _ (cd_len ee hsz)

/-! ## The key index (pc 231–375) -/

theorem vE_eq (cd : Bytes) (hl : cd.length = 2014) : leafIdx (vInput cd) = leSum (sl cd 120 124) 4 % 2 ^ 32 := by
  unfold leafIdx; rw [vIn_sl _ hl 72 76 (by omega) (by omega) (by omega)]

/-- The key index `e`, as the bytecode assembles it from calldata bytes 120..123. -/
theorem eWordV_toNat (cd : ByteArray) :
    (UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 24))))).toNat
      = leSum (sl cd.toList 120 124) 4 % 2 ^ 32 := by
  rw [show (⟨0⟩ : UInt256) = UInt256.ofNat 0 from rfl, u256_toNat_lit 120 (by norm_num)]
  simp only [u256_lor_toNat_exact, shiftLeft_toNat _ _ (show 8 < 256 by norm_num),
    shiftLeft_toNat _ _ (show 16 < 256 by norm_num), shiftLeft_toNat _ _ (show 24 < 256 by norm_num),
    byteAt_toNat _ _ (show 0 < 32 by norm_num), byteAt_toNat _ _ (show 1 < 32 by norm_num),
    byteAt_toNat _ _ (show 2 < 32 by norm_num), byteAt_toNat _ _ (show 3 < 32 by norm_num),
    wbyte_calldataload _ _ _ (show 0 < 32 by norm_num), wbyte_calldataload _ _ _ (show 1 < 32 by norm_num),
    wbyte_calldataload _ _ _ (show 2 < 32 by norm_num), wbyte_calldataload _ _ _ (show 3 < 32 by norm_num)]
  have b0 := (mb cd (120 + 0)).toNat_lt
  have b1 := (mb cd (120 + 1)).toNat_lt
  have b2 := (mb cd (120 + 2)).toNat_lt
  have b3 := (mb cd (120 + 3)).toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, or4 _ _ _ _ b0 b1 b2]
  rw [leSum_four, getD_sl, getD_sl, getD_sl, getD_sl]
  simp only [mb_eq_getD, show (0 : Nat) < 124 - 120 by norm_num, show (1 : Nat) < 124 - 120 by norm_num,
    show (2 : Nat) < 124 - 120 by norm_num, show (3 : Nat) < 124 - 120 by norm_num, if_true]
  simp only [mb_eq_getD] at b0 b1 b2 b3
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The key index word. -/
abbrev eWV (ee : ExecutionEnv) : UInt256 := UInt256.ofNat (leafIdx (vC ee))
/-- `P`, left-aligned. -/
abbrev pWV (ee : ExecutionEnv) : UInt256 :=
  UInt256.shiftLeft (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 52).toNat 32)) (UInt256.ofNat 112)

theorem eWordV_eq (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) :
    (UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 120).toNat 32))) (UInt256.ofNat 24)))))
      = eWV ee := by
  apply u256_inj
  rw [eWordV_toNat, u256_toNat_lit _ (leafIdx_lt256 _), vE_eq _ (cd_len ee hsz)]

/-! ## The message (block 231) -/

theorem popDomain_lit :
    popDomain = 21657306918180900001620511064055223513029024957095620647678599556056777004183 := by
  norm_num [popDomain]

/-- The memory of the `%ProofMessage` hash: `POP_DOMAIN ‖ chain_id ‖ cd[0 : 84]`. -/
abbrev popMem (ee : ExecutionEnv) (mem : ByteArray) : ByteArray :=
  ee.calldata.write (⟨0⟩ : UInt256).toNat ((UInt256.ofNat Ethereum.chainId).toByteArray.write 0 ((UInt256.ofNat 21657306918180900001620511064055223513029024957095620647678599556056777004183).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 64).toNat (UInt256.ofNat 84).toNat

theorem popMem_read (ee : ExecutionEnv) (mem : ByteArray) (hsz : ee.calldata.size = 2014) :
    (popMem ee mem).readWithPadding 0 148 = bs (popPre ee.calldata.toList) := by
  have hl := cd_len ee hsz
  apply read_eq_bs _ _ _ _ (by simp [popPre, be_length, hl])
  intro j hj
  unfold popMem
  rw [mb_write _ _ _ _ _ _ (by rw [u256_zero_toNat', lit_toNat _ (by norm_num), hsz]; omega)]
  simp only [mb_wword, u256_zero_toNat', lit_toNat 32 (by norm_num), lit_toNat 64 (by norm_num),
    lit_toNat 84 (by norm_num), Nat.zero_add]
  unfold popPre
  rw [getD_app, getD_app]
  simp only [List.length_append, be_length]
  have hc : Ethereum.chainId < 2 ^ 256 := by simp [Ethereum.chainId]
  split_ifs <;> first | omega | skip
  · rw [mb_eq_getD, getD_sl, if_pos (by omega)]; congr 1; omega
  · rw [getD_be _ _ _ (by omega), wbyte_ofNat _ _ hc, u8_ofNat_mod]
  · rw [getD_be _ _ _ (by omega), wbyte_ofNat _ _ (by norm_num), u8_ofNat_mod, popDomain_lit]
    congr 3


/-! ## The digest (blocks 231 and 376) -/

/-- The memory of the digest hash of pc 376: block 231's, with `BE_4(e)` at 118. -/
abbrev mem376 (ee : ExecutionEnv) (mem : ByteArray) : ByteArray :=
  (UInt256.shiftLeft (eWV ee) (UInt256.ofNat 224)).toByteArray.write 0
    (pqValidatorRegistrations_block_231_memory (ee := ee) (mem := mem)) (UInt256.ofNat 118).toNat 32

theorem zero_shl_bytes : ∀ t < 32, UInt8.ofNat (wbyte (UInt256.shiftLeft (⟨0⟩ : UInt256) (UInt256.ofNat 224)) t) = 0 := by
  unfold wbyte; decide +kernel

theorem zeros4 : ∀ t < 4, ([0, 0, 0, 0] : Bytes).getD t 0 = 0 := by decide

theorem dIn_vC (ee : ExecutionEnv) (hsz : ee.calldata.size = 2014) :
    dIn (vC ee) = sl ee.calldata.toList 124 142 ++ sl ee.calldata.toList 66 84 ++ sl ee.calldata.toList 48 66 ++
      frame ++ vMsg ee.calldata.toList ++ be 4 (leafIdx (vC ee)) := by
  have hl := cd_len ee hsz
  unfold dIn param pkRoot
  rw [vIn_sl _ hl 76 94 (by omega) (by omega) (by omega), vIn_sl _ hl 18 36 (by omega) (by omega) (by omega),
    vIn_sl _ hl 0 18 (by omega) (by omega) (by omega), vIn_msg _ hl]

/-- The memory of pc 376 holds the 122 bytes of `dIn`. -/
theorem mem376_read (ee : ExecutionEnv) (mem : ByteArray) (hsz : ee.calldata.size = 2014) :
    (mem376 ee mem).readWithPadding 0 122 = bs (dIn (vC ee)) := by
  have hl := cd_len ee hsz
  have hkw : ∀ t < 32, UInt8.ofNat (wbyte (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 148) (popMem ee mem)) t) =
      (kec (popPre ee.calldata.toList)).getD t 0 := by
    intro t ht
    rw [wbyte_keccakWord _ _ _ _ ht, UInt8.ofNat_toNat, u256_zero_toNat', lit_toNat _ (by norm_num),
      popMem_read ee mem hsz, kec_getD]
  rw [dIn_vC ee hsz]
  apply read_eq_bs _ _ _ _ (by simp [sl_length', hl, frame_length, be_length, vMsg_length])
  intro j hj
  unfold mem376 pqValidatorRegistrations_block_231_memory
  simp only [mb_wword, u256_zero_toNat', lit_toNat 18 (by norm_num), lit_toNat 36 (by norm_num),
    lit_toNat 54 (by norm_num), lit_toNat 82 (by norm_num), lit_toNat 114 (by norm_num),
    lit_toNat 118 (by norm_num), lit_toNat 48 (by norm_num), lit_toNat 52 (by norm_num),
    lit_toNat 124 (by norm_num), Nat.zero_add]
  simp only [popMem, u256_zero_toNat'] at hkw
  simp only [vMsg, getD_app, sl_length', hl, frame_length, List.length_append, kec_length, List.length_cons, List.length_nil,
    show 142 ≤ 2014 by norm_num, show 84 ≤ 2014 by norm_num, show 66 ≤ 2014 by norm_num,
    Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero]
  split_ifs <;> first | omega | skip
  all_goals first
    | (rw [u8_cdl _ _ _ (by omega), getD_sl, if_pos (by omega)])
    | ((rw [wbyte_shl _ 112 14 _ rfl (by norm_num) (by omega), if_pos (by omega), u8_cdl _ _ _ (by omega),
        getD_sl, if_pos (by omega)]) <;> (congr 1; omega))
    | (rw [frame_bytes _ (by omega)])
    | (rw [hkw _ (by omega)])
    | (rw [zero_shl_bytes _ (by omega), zeros4 _ (by omega)])
    | exact be4_word _ _ (leafIdx_lt _) (by omega)

/-- The digest word. -/
abbrev kwV (ee : ExecutionEnv) (mem : ByteArray) : UInt256 :=
  keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) (mem376 ee mem)

/-- The digest word has the digest in its top 18 bytes. -/
theorem wtop_digestV (ee : ExecutionEnv) (mem : ByteArray) (hsz : ee.calldata.size = 2014) :
    wtop (kwV ee mem) (dig (vC ee)) := by
  intro j hj
  rw [wbyte_keccakWord _ _ _ _ (by omega), u256_zero_toNat', show (UInt256.ofNat 122).toNat = 122 from rfl,
    mem376_read ee mem hsz, dig_eq, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj,
    ← List.getD_eq_getElem?_getD, kec_getD]


/-! ## pc 231 to the chain loop (pc 525) -/

/-- The memory at the head of the chain loop. -/
abbrev mem525 (ee : ExecutionEnv) (mem : ByteArray) : ByteArray :=
  pqValidatorRegistrations_block_474_memory (mem := mem376 ee mem) (x1 := eWV ee) (x2 := pWV ee)

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
  {rd : ByteArray} {R : List UInt256}

theorem trace_msg {mem : ByteArray} {aw : UInt256} {k C : Nat} (hR : R.length ≤ 4)
    (hsz : ee.calldata.size = 2014)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 231) R mem aw rd σ k C) :
    ∃ aw k C, RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 376) (eWV ee :: pWV ee :: R)
      (pqValidatorRegistrations_block_231_memory (ee := ee) (mem := mem)) aw rd σ k C := by
  obtain ⟨aw, k, C, h'⟩ := pqValidatorRegistrations_block_231_packed (by omega) h
  unfold pqValidatorRegistrations_block_231_stack at h'
  rw [eWordV_eq ee hsz] at h'
  exact ⟨aw, k, C, h'⟩

theorem trace_codeword_failV {mem : ByteArray} {aw : UInt256} {k C : Nat} (hR : R.length ≤ 4)
    (hsz : ee.calldata.size = 2014)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 376) (eWV ee :: pWV ee :: R)
      (pqValidatorRegistrations_block_231_memory (ee := ee) (mem := mem)) aw rd σ k C)
    (hd : digitSum (dig (vC ee)) ≠ 147) :
    RDrev fork pqValidatorRegistrationsBytecode g s0 := by
  obtain ⟨aw, k, C, h'⟩ := pqValidatorRegistrations_block_376_taken_packed (by simp; omega)
    (fun hx => hd ((codeword_iff (wtop_digestV ee mem hsz) _ (Swar.codeword_byte _)).mp hx)) h
  exact pqValidatorRegistrations_block_1293 (by simp [pqValidatorRegistrations_block_376_taken_stack]; omega) h'

theorem trace_to_loopV {mem : ByteArray} {aw : UInt256} {k C : Nat} (hR : R.length ≤ 4)
    (hsz : ee.calldata.size = 2014)
    (h : RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 376) (eWV ee :: pWV ee :: R)
      (pqValidatorRegistrations_block_231_memory (ee := ee) (mem := mem)) aw rd σ k C)
    (hd : digitSum (dig (vC ee)) = 147) :
    ∃ aw k C, RD fork pqValidatorRegistrationsBytecode ee g s0 (UInt256.ofNat 525)
      ((⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: kwV ee mem :: eWV ee :: pWV ee :: R) (mem525 ee mem) aw rd σ k C := by
  obtain ⟨aw, k, C, h'⟩ := pqValidatorRegistrations_block_376_fallthrough_packed (by simp; omega)
    ((codeword_iff (wtop_digestV ee mem hsz) _ (Swar.codeword_byte _)).mpr hd) h
  obtain ⟨aw, k, C, h''⟩ := pqValidatorRegistrations_block_474_packed (by simp; omega) h'
  exact ⟨aw, k, C, h''⟩

end

end LeanXMSS.PQValidatorRegistrations
