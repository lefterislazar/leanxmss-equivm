import LeanXMSS.PQValidatorRegistrations.SourceSystemStorage
import LeanXMSS.PQValidatorRegistrations.Common
import LeanXMSS.PQValidatorRegistrations.TraceFee

/-!
# The specification of a call from `SYSTEM_ADDRESS`: `processRequests`

`dequeue` copies the records `head … head + n - 1` (`n = min(tail - head, 1024)`) into
`requests`, one `abi.encodePacked` of 140 bytes each (`ev_rec`, `rec_eq`: the bytes of `syRec`),
and stores the head (and the tail, once the queue is empty); `updateExcess` stores the excess and
`processRequests` the count (`processRequests_body`).  The `fallback` returns the records
(`fb_system`).  With `I.perm = false` the first storage assignment, of the head, halts.

Every queue index is below the capacity `2^64` under `storageWF`, so `queue[k]` never reverts.
-/

open Stele ABI Ethereum Reasoning.Theory Reasoning.Reach LeanXMSS.Model

namespace LeanXMSS.PQValidatorRegistrations


-- LIBRARY CANDIDATE
theorem tbe_wb (w : UInt256) : EVM.Word.toBytesBE w = wb w := by
  rw [word_toBytesBE_eq_toByteArray_toList, toByteArray_toList]; rfl

-- LIBRARY CANDIDATE
theorem addr_bytes (a : UInt256) :
    (wb (UInt256.ofNat (a.toNat % 2 ^ 160))).drop 12 = (wb (UInt256.shiftLeft a (UInt256.ofNat 96))).take 20 := by
  apply List.ext_getElem (by simp [wb_length])
  intro t h1 h2
  simp only [List.length_drop, wb_length] at h1
  simp only [wb, List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_range]
  rw [show (UInt256.ofNat 96) = UInt256.ofNat (8 * 12) from rfl, wbyte_shiftLeft _ 12 t (by omega) (by omega),
    if_pos (by omega), wbyte_ofNat _ _ (by have := Nat.mod_lt a.toNat (show 0 < 2 ^ 160 by positivity); omega)]
  unfold wbyte
  rw [digit_eq_mod_div, digit_eq_mod_div a.toNat, Nat.mod_mod_of_dvd]
  · rw [Nat.add_comm t 12]
  · rw [show (2 : Nat) ^ 160 = 256 ^ 20 by norm_num]
    exact Nat.pow_dvd_pow 256 (by omega)


/-- `bytes20(uint160(queue[k].sourceAddress))`. -/
abbrev addrExpr : Expr := .cast (.cast (.storage ⟨"queue", [.aindex (.var "k"), .field "sourceAddress"]⟩)
  (.elem (.int (.uint ⟨160, by decide⟩)))) (.elem (.bytes ⟨19, by decide⟩))

theorem cast_addr (a : UInt256) :
    castValue? (.int ((a.toNat : Int) % ((2 ^ 160 : Nat) : Int))) (.elem (.bytes ⟨19, by decide⟩)) =
      some (.fixedBytes ⟨19, by decide⟩ ((wb (UInt256.ofNat (a.toNat % 2 ^ 160))).drop 12)) := by
  simp only [castValue?]
  rw [if_neg (by omega), show ((a.toNat : Int) % ((2 ^ 160 : Nat) : Int)).toNat = a.toNat % 2 ^ 160 by omega,
    tbe_wb]
  rfl


/-- The record appended to `requests` in `dequeue`'s loop. -/
abbrev recExpr : Expr := .abiEncodePacked
  [(.bytes, .var "requests"),
   (.bytes, addrExpr),
   (.bytes, .storage ⟨"queue", [.aindex (.var "k"), .field "word1"]⟩),
   (.bytes, .storage ⟨"queue", [.aindex (.var "k"), .field "word2"]⟩),
   (.bytes, .storage ⟨"queue", [.aindex (.var "k"), .field "word3"]⟩),
   (.bytes, .cast (.storage ⟨"queue", [.aindex (.var "k"), .field "word4"]⟩) (.elem (.bytes ⟨23, by decide⟩)))]

-- LIBRARY CANDIDATE
theorem enc_fb (n : Fin 32) (l : List UInt8) (h : l.length = n.val + 1) :
    encodePackedValue? .bytes (.fixedBytes n l) = some l := by
  simp [encodePackedValue?, fixedBytesSize, h]

theorem ev_rec {L imms : Store} {evm : EVM.State} {R : List UInt8} (k : Nat) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["k"]? = some (.int k)) (hR : L["requests"]? = some (.bytes (bs R))) :
    evalExpr? config (fr L imms) evm recExpr = .ok (.bytes (bs (R ++
      ((wb (UInt256.ofNat ((Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k)).toNat % 2 ^ 160))).drop 12 ++
      (wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨1⟩)) ++
      (wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨2⟩)) ++
      (wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨3⟩)) ++
      ((wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨4⟩))).take 24 ++ [])))))))) := by
  have hk0 : (0 : Int) ≤ k := by omega
  have hk' : (k : Int) < 2 ^ 64 := by exact_mod_cast hk
  refine ev_packed (pk_cons (ev_var' hR) (by rw [enc_bytes, bs_toList]) ?_)
  refine pk_cons (ev_cast (ev_cast (ev_qaddr _ hk0 hk' hL hK) (cast_int_uint _ _)) (cast_addr _))
    (enc_fb ⟨19, by decide⟩ _ (by simp [wb_length])) ?_
  refine pk_cons (ev_qw1 _ hk0 hk' hL hK) (by rw [enc_fb ⟨31, by decide⟩ _ (EVM.Word.toBytesBE_length _), tbe_wb]) ?_
  refine pk_cons (ev_qw2 _ hk0 hk' hL hK) (by rw [enc_fb ⟨31, by decide⟩ _ (EVM.Word.toBytesBE_length _), tbe_wb]) ?_
  refine pk_cons (ev_qw3 _ hk0 hk' hL hK) (by rw [enc_fb ⟨31, by decide⟩ _ (EVM.Word.toBytesBE_length _), tbe_wb]) ?_
  refine pk_cons (ev_cast (ev_qw4 _ hk0 hk' hL hK) ?_) (enc_fb ⟨23, by decide⟩ _ (by simp [wb_length])) pk_nil
  simp only [castValue?, fixedBytesValid, fixedBytesSize, EVM.Word.toBytesBE_length]
  rw [tbe_wb, resizeBytesRight_of_le (by rw [wb_length]; omega)]
  simp


-- LIBRARY CANDIDATE
theorem u256_add_comm' (a b : UInt256) : a + b = b + a := by
  apply u256_inj; rw [uadd_toNat, uadd_toNat, Nat.add_comm]

theorem qbase_eq (x : UInt256) : qbase (x.toNat : Int) = syQ x := by
  unfold qbase syQ
  rw [show ((x.toNat : Nat) : Int) = Int.ofNat x.toNat from rfl, keyValueToWord_int_ofNat_of_lt (n := x.toNat) x.val.isLt,
    u256_ofNat_toNat]
  congr 1
  apply u256_inj
  rw [ofNat_toNat_mod, show UInt256.mul (UInt256.ofNat 5) x = UInt256.ofNat 5 * x from rfl, u256_mul_op_toNat,
    ofNat_toNat_mod, Nat.mod_eq_of_lt (show 5 < UInt256.size by unfold UInt256.size; omega), Nat.mul_comm]

theorem ld_eq {evm : EVM.State} {I : ExecutionEnv} {M : AccountMap}
    (hco : evm.executionEnv.codeOwner = I.codeOwner) (hM : evm.accountMap = M) (s : UInt256) :
    Stele.EVM.storageLoad evm evm.executionEnv.codeOwner s = solcSlotWord M I s := by
  rw [storageLoad_eq_solcSlotWord_of_codeOwner_eq evm I s hco, hM]

theorem rec_eq {evm : EVM.State} {I : ExecutionEnv} {M : AccountMap}
    (hco : evm.executionEnv.codeOwner = I.codeOwner) (hM : evm.accountMap = M) (x : UInt256) :
      ((wb (UInt256.ofNat ((Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase (x.toNat : Int))).toNat % 2 ^ 160))).drop 12 ++
      (wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase (x.toNat : Int) + ⟨1⟩)) ++
      (wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase (x.toNat : Int) + ⟨2⟩)) ++
      (wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase (x.toNat : Int) + ⟨3⟩)) ++
      ((wb (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase (x.toNat : Int) + ⟨4⟩))).take 24 ++ []))))) =
      syRec M I x := by
  simp only [ld_eq hco hM, qbase_eq, addr_bytes, List.append_nil, syRec]
  rw [u256_add_comm' (syQ x) ⟨1⟩, u256_add_comm' (syQ x) ⟨2⟩, u256_add_comm' (syQ x) ⟨3⟩,
    u256_add_comm' (syQ x) ⟨4⟩]
  rfl


-- LIBRARY CANDIDATE (with `slotWord`, `Common.lean`)
theorem slotWord_eq (σ : AccountMap) (I : ExecutionEnv) (n : Nat) :
    slotWord σ I n = solcSlotWord σ I (UInt256.ofNat n) := by
  unfold slotWord solcSlotWord
  cases σ.get? I.codeOwner with
  | none => rfl
  | some acc => rfl

variable {fork : Ethereum.Fork}

theorem lookup_dequeue : lookupCallable? contract "dequeue" = some
    { params := [], returnType := [.bytes], body := fnBody "dequeue" } := rfl

@[leanxmss_ev] theorem const_MAX_PER_BLOCK : constantValue? contract "MAX_PER_BLOCK" = .ok (.int 1024) := rfl

/-- The locals after `dequeue`'s loop. -/
def DQ (σ : AccountMap) (I : ExecutionEnv) (L : Store) : Prop :=
  L["requests"]? = some (.bytes (bs (syReqs σ I (syHead σ I) (syN σ I).toNat))) ∧
  L["head"]? = some (.int (syHead σ I).toNat) ∧ L["n"]? = some (.int (syN σ I).toNat) ∧
  L["tail"]? = some (.int (syTail σ I).toNat) ∧ L.get? "queueHead" = none ∧ L.get? "queueTail" = none

/-- The loop invariant. -/
def DL (σ : AccountMap) (I : ExecutionEnv) (i : Nat) (L : Store) : Prop :=
  L["i"]? = some (.int i) ∧
  L["requests"]? = some (.bytes (bs (syReqs σ I (syHead σ I) i))) ∧
  L["head"]? = some (.int (syHead σ I).toNat) ∧ L["n"]? = some (.int (syN σ I).toNat) ∧
  L["tail"]? = some (.int (syTail σ I).toNat) ∧ L.get? "queue" = none ∧
  L.get? "queueHead" = none ∧ L.get? "queueTail" = none

theorem syN_toNat (σ : AccountMap) (I : ExecutionEnv) (hle : (syHead σ I).toNat ≤ (syTail σ I).toNat) :
    (syN σ I).toNat = min ((syTail σ I).toNat - (syHead σ I).toNat) 1024 := by
  unfold syN
  have hs := usub_toNat hle
  split_ifs with hc
  · rw [hs]
    by_contra hh
    exact hc (by rw [ugt_zero (by rw [hs, ofNat_toNat_mod]; unfold UInt256.size; omega)]; rfl)
  · have h2 : ¬ (UInt256.sub (syTail σ I) (syHead σ I)).toNat < 1024 := fun hlt =>
      hc (by rw [ugt_one (by rw [ofNat_toNat_mod]; unfold UInt256.size; omega)]; decide)
    rw [hs] at h2
    rw [ofNat_toNat_mod]; unfold UInt256.size; omega

-- LIBRARY CANDIDATE: with `bl_for` (`SourceBasic.lean`)
/-- A `for` loop that runs `N` times, with the invariant `Q k` after `k` iterations: its final locals. -/
theorem bl_for_ex {cfg : Config} {L imms : Store} {evm : EVM.State} {rest : List Stmt}
    {init post body : List Stmt} {cond : Expr} {L0 : Store} (N : Nat)
    (Q : Nat → Store → Prop)
    (hinit : ExecBlock fork cfg (fr L imms) evm init (.ok (fr L0 imms) evm)) (h0 : Q 0 L0)
    (hcond : ∀ k L, k ≤ N → Q k L →
      evalExpr? cfg (fr L imms) evm cond = .ok (.bool (decide (k < N))))
    (hstep : ∀ k L, k < N → Q k L → ∃ L1,
      ExecBlock fork cfg (fr L imms) evm body (.ok (fr L1 imms) evm) ∧ ∃ L2,
      ExecBlock fork cfg (fr L1 imms) evm post (.ok (fr L2 imms) evm) ∧ Q (k + 1) L2) :
    ∃ L', Q N L' ∧ ∀ r, ExecBlock fork cfg (fr L' imms) evm rest r →
      ExecBlock fork cfg (fr L imms) evm (.for init cond post body :: rest) r := by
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
  exact ⟨L', by simpa using hq, fun r hr => .consNormal (ExecStmt.for hinit hl) hr⟩

theorem deq_prefix {imms : Store} {evm : EVM.State} {σ : AccountMap} {I : ExecutionEnv}
    (hco : evm.executionEnv.codeOwner = I.codeOwner) (hM : evm.accountMap = σ) (hwf : storageWF σ I) :
    ∃ L', DQ σ I L' ∧ ∀ r, ExecBlock fork config (fr L' imms) evm ((fnBody "dequeue").drop 6) r →
      ExecBlock fork config (fr ∅ imms) evm (fnBody "dequeue") r := by
  obtain ⟨hle, hlt⟩ := hwf
  simp only [slotWord_eq] at hle hlt
  have hle' : (syHead σ I).toNat ≤ (syTail σ I).toNat := hle
  have hlt' : (syTail σ I).toNat < 2 ^ 64 := hlt
  have hN := syN_toNat σ I hle
  have h0 := ev_queueTail (L := ∅) (imms := imms) (evm := evm) (by simp)
  rw [ld_eq hco hM] at h0
  have h1 := ev_queueHead (L := (∅ : Store).insert "tail" (.int (syTail σ I).toNat)) (imms := imms) (evm := evm) (by simp)
  rw [ld_eq hco hM] at h1
  have h2 : evalExpr? config (fr (((∅ : Store).insert "tail" (.int (syTail σ I).toNat)).insert "head"
      (.int (syHead σ I).toNat)) imms) evm
      (.cast (.binary .sub (.var "tail") (.var "head")) (.elem (.int (.uint ⟨256, by decide⟩)))) =
        .ok (.int ((syTail σ I).toNat - (syHead σ I).toNat : Nat)) := by
    evd
    congr 2
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have cont : ∀ L1 : Store, L1["n"]? = some (.int (syN σ I).toNat) →
      L1["head"]? = some (.int (syHead σ I).toNat) → L1["tail"]? = some (.int (syTail σ I).toNat) →
      L1.get? "queue" = none → L1.get? "queueHead" = none → L1.get? "queueTail" = none →
      ∃ L', DQ σ I L' ∧ ∀ r, ExecBlock fork config (fr L' imms) evm ((fnBody "dequeue").drop 6) r →
        ExecBlock fork config (fr L1 imms) evm ((fnBody "dequeue").drop 4) r := by
    intro L1 hn hh ht hq hqh hqt
    have hr0 : evalExpr? config (fr L1 imms) evm (.bytesLit ⟨#[]⟩) = .ok (.bytes (bs [])) := by evd
    have hz : DL σ I 0 ((L1.insert "requests" (.bytes (bs []))).insert "i" (.int 0)) := by
      exact ⟨by lk, by lk; rfl, by lkx, by lkx, by lkx, by simpa using hq, by simpa using hqh, by simpa using hqt⟩
    have hc : ∀ j L, j ≤ (syN σ I).toNat → DL σ I j L → evalExpr? config (fr L imms) evm (.binary .lt (.var "i") (.var "n")) = .ok (.bool (decide (j < (syN σ I).toNat))) := by
      rintro j L hj ⟨hi, -, -, hn', -⟩
      evd [hi, hn']
      simp
    have hs : ∀ j L, j < (syN σ I).toNat → DL σ I j L → ∃ L1, ExecBlock fork config (fr L imms) evm [.letDecl "k" (some (.elem (.int (.uint ⟨256, by decide⟩)))) (.cast (.binary .add (.var "head") (.var "i")) (.elem (.int (.uint ⟨256, by decide⟩)))), .assign .localVar ⟨"requests", []⟩ recExpr] (.ok (fr L1 imms) evm) ∧ ∃ L2, ExecBlock fork config (fr L1 imms) evm [.assign .localVar ⟨"i", []⟩ (.binary .add (.var "i") (.intLit 1))] (.ok (fr L2 imms) evm) ∧ DL σ I (j + 1) L2 := by
      rintro j L hj ⟨hi, hR, hh', hn', ht', hq', hqh', hqt'⟩
      have hx : (UInt256.ofNat j + syHead σ I).toNat = (syHead σ I).toNat + j := by
        rw [uadd_lit_toNat _ _ (by omega)]; omega
      refine ⟨_, bl_let (v := .int (((syHead σ I).toNat + j : Nat) : Int)) ?_
        (bl_assign (v := .bytes (bs (syReqs σ I (syHead σ I) (j + 1)))) (old := .bytes (bs (syReqs σ I (syHead σ I) j)))
          (by lkx) ?_ bl_nil), _, bl_assign (v := .int ((j + 1 : Nat) : Int)) (old := .int (j : Int)) (by lkx) ?_ bl_nil, ?_⟩
      · evd [hh', hi]
        congr 2
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · rw [ev_rec ((syHead σ I).toNat + j) (by omega) (by simpa using hq') (by lk) (by lkx), syReqs,
          ← rec_eq hco hM, hx]
      · evd [hi]
        push_cast; rfl
      · exact ⟨by lk, by lkx, by lkx, by lkx, by lkx, by simpa using hq', by simpa using hqh', by simpa using hqt'⟩
    obtain ⟨L', ⟨-, hR, hh', hn', ht', -, hqh', hqt'⟩, himp⟩ := bl_for_ex (rest := (fnBody "dequeue").drop 6)
      (L := L1.insert "requests" (.bytes (bs [])))
      (init := [.letDecl "i" (some (.elem (.int (.uint ⟨256, by decide⟩)))) (.intLit 0)])
      (cond := .binary .lt (.var "i") (.var "n"))
      (post := [.assign .localVar ⟨"i", []⟩ (.binary .add (.var "i") (.intLit 1))])
      (body := [.letDecl "k" (some (.elem (.int (.uint ⟨256, by decide⟩))))
          (.cast (.binary .add (.var "head") (.var "i")) (.elem (.int (.uint ⟨256, by decide⟩)))),
        .assign .localVar ⟨"requests", []⟩ recExpr])
      (L0 := (L1.insert "requests" (.bytes (bs []))).insert "i" (.int 0)) (syN σ I).toNat
      (DL σ I) (bl_let (by evd) bl_nil) hz hc hs
    exact ⟨L', ⟨hR, hh', hn', ht', hqh', hqt'⟩, fun r hr => bl_let hr0 (himp r hr)⟩
  by_cases hge : 1024 ≤ (syTail σ I).toNat - (syHead σ I).toNat
  · obtain ⟨L', hq, himp⟩ := cont (((((∅ : Store).insert "tail" (.int (syTail σ I).toNat)).insert "head" (.int (syHead σ I).toNat)).insert "n" (.int ((syTail σ I).toNat - (syHead σ I).toNat : Nat))).insert "n" (.int 1024)) (by lk; rw [hN]; congr 2; omega) (by lk) (by lk) (by simp) (by simp) (by simp)
    refine ⟨L', hq, fun r hr => bl_let h0 (bl_let h1 (bl_let h2 (.consNormal (ExecStmt.iteTrue ?_
      (bl_assign (v := .int 1024) (old := .int ((syTail σ I).toNat - (syHead σ I).toNat : Nat)) (by lk) (by evd) bl_nil))
      (himp r hr))))⟩
    evd
    simp
    omega
  · obtain ⟨L', hq, himp⟩ := cont ((((∅ : Store).insert "tail" (.int (syTail σ I).toNat)).insert "head" (.int (syHead σ I).toNat)).insert "n" (.int ((syTail σ I).toNat - (syHead σ I).toNat : Nat))) (by lk; rw [hN]; congr 2; omega) (by lk) (by lk) (by simp) (by simp) (by simp)
    refine ⟨L', hq, fun r hr => bl_let h0 (bl_let h1 (bl_let h2 (.consNormal (ExecStmt.iteFalse ?_ .nil)
      (himp r hr))))⟩
    evd
    simp
    omega

-- LIBRARY CANDIDATE
theorem st_env (evm : EVM.State) (a : AccountAddress) (slot val : UInt256) :
    (Stele.EVM.storageStore evm a slot val).executionEnv = evm.executionEnv :=
  storageStore_executionEnv evm a slot val

-- LIBRARY CANDIDATE
theorem st_map (evm : EVM.State) (a : AccountAddress) (slot val : UInt256) :
    (Stele.EVM.storageStore evm a slot val).accountMap = sstoreAccountMap a evm.accountMap slot val :=
  storageStore_accountMap evm a slot val

theorem headN_toNat (σ : AccountMap) (I : ExecutionEnv) :
    (((syHead σ I).toNat : Int) + ((syN σ I).toNat : Int)) % ((2 ^ 256 : Nat) : Int) =
      ((syHead σ I + syN σ I).toNat : Int) := by
  rw [uadd_toNat]; unfold UInt256.size; push_cast; rfl

/-- **`dequeue`**: the records, and the head (and tail) stored. -/
theorem dequeue_body {imms : Store} {evm : EVM.State} {σ : AccountMap} {I : ExecutionEnv}
    (hI : evm.executionEnv = I) (hM : evm.accountMap = σ) (hwf : storageWF σ I) :
    (I.perm = true → ∃ s evm', ExecFuncBody fork config (fr ∅ imms) evm (fnBody "dequeue")
      (.returned s evm' (some [.bytes (bs (syReqs σ I (syHead σ I) (syN σ I).toNat))])) ∧
      evm'.executionEnv = I ∧ evm'.accountMap = syMap2 σ I) ∧
    (I.perm = false → ExecFuncBody fork config (fr ∅ imms) evm (fnBody "dequeue") .staticViolation) := by
  have hco : evm.executionEnv.codeOwner = I.codeOwner := by rw [hI]
  have hnh : ∀ L', DQ σ I L' → evalExpr? config (fr L' imms) evm
      (.cast (.binary .add (.var "head") (.var "n")) (.elem (.int (.uint ⟨256, by decide⟩)))) =
        .ok (.int (syHead σ I + syN σ I).toNat) := by
    rintro L' ⟨-, hh, hn, -⟩
    evd [hh, hn]
    rw [headN_toNat]
  have hcond : ∀ L', DQ σ I L' → evalExpr? config (fr (L'.insert "newHead" (.int (syHead σ I + syN σ I).toNat)) imms) evm
      (.binary .eq (.var "newHead") (.var "tail")) =
        .ok (.bool (decide (syTail σ I = syHead σ I + syN σ I))) := by
    rintro L' ⟨-, -, -, ht, -⟩
    rw [ev_binary (va := .int (syHead σ I + syN σ I).toNat) (vb := .int (syTail σ I).toNat) (by decide) (by decide)
      (ev_var' (by lk)) (ev_var' (by lk; exact ht)), bo_eq_int]
    congr 2
    simp only [decide_eq_decide]
    constructor
    · intro h; exact (u256_inj (by exact_mod_cast h)).symm
    · intro h; rw [h]
  obtain ⟨L', hq, himp⟩ := deq_prefix (imms := imms) hco hM hwf
  have hqh : (L'.insert "newHead" (.int (syHead σ I + syN σ I).toNat)).get? "queueHead" = none := by
    simpa using hq.2.2.2.2.1
  have hqt : (L'.insert "newHead" (.int (syHead σ I + syN σ I).toNat)).get? "queueTail" = none := by
    simpa using hq.2.2.2.2.2
  have hret : ∀ e : EVM.State, ExecBlock fork config (fr (L'.insert "newHead" (.int (syHead σ I + syN σ I).toNat)) imms) e
      [.return [.var "requests"]] (.returned (fr (L'.insert "newHead" (.int (syHead σ I + syN σ I).toNat)) imms) e
        (some [.bytes (bs (syReqs σ I (syHead σ I) (syN σ I).toNat))])) := fun e =>
    bl_return (evs_cons (ev_var' (by lk; exact hq.1)) evs_nil)
  constructor
  · intro hp
    have hpe : evm.executionEnv.perm = true := by rw [hI]; exact hp
    by_cases he : syTail σ I = syHead σ I + syN σ I
    · refine ⟨_, _, .execBlockRet (himp _ (bl_let (hnh L' hq) (.consNormal (ExecStmt.iteTrue
        (by rw [hcond L' hq, decide_eq_true he])
        (.consNormal (ExecStmt.assign (Or.inr hpe) (ev_intLit 0) (as_queueHead hqh ⟨0⟩))
          (.consNormal (ExecStmt.assign (Or.inr (by rw [st_env]; exact hpe)) (ev_intLit 0) (as_queueTail hqt ⟨0⟩))
            .nil))) (hret _)))), ?_, ?_⟩
      · rw [st_env, st_env, hI]
      · rw [st_map, st_map, st_env, hM, hco]
        unfold syMap2; rw [if_pos (ueq_ne_zero_iff.mpr he)]
    · refine ⟨_, _, .execBlockRet (himp _ (bl_let (hnh L' hq) (.consNormal (ExecStmt.iteFalse
        (by rw [hcond L' hq, decide_eq_false he])
        (.consNormal (ExecStmt.assign (Or.inr hpe) (ev_var' (by lk; rfl)) (as_queueHead hqh (syHead σ I + syN σ I)))
            .nil)) (hret _)))), ?_, ?_⟩
      · rw [st_env, hI]
      · rw [st_map, hM, hco]
        unfold syMap2; rw [if_neg (fun h => he (ueq_ne_zero_iff.mp h))]
  · intro hp
    have hpe : evm.executionEnv.perm = false := by rw [hI]; exact hp
    by_cases he : syTail σ I = syHead σ I + syN σ I
    · exact .execBlockStatic (himp _ (bl_let (hnh L' hq) (.consStatic (ExecStmt.iteTrue
        (by rw [hcond L' hq, decide_eq_true he])
        (.consStatic (ExecStmt.assignStatic (ev_intLit 0) (as_queueHead hqh ⟨0⟩) hpe))))))
    · exact .execBlockStatic (himp _ (bl_let (hnh L' hq) (.consStatic (ExecStmt.iteFalse
        (by rw [hcond L' hq, decide_eq_false he])
        (.consStatic (ExecStmt.assignStatic (ev_var' (by lk; rfl)) (as_queueHead hqh (syHead σ I + syN σ I)) hpe))))))


/-! ## `updateExcess` -/

/-- `L.get? x = none` for a store built by `insert`s. -/
macro "gn" : tactic => `(tactic| (simp only [Std.HashMap.get?_eq_getElem?, fbLocals]; lk))

theorem lookup_updateExcess : lookupCallable? contract "updateExcess" = some
    { params := [⟨"input", .bytes⟩], returnType := [], body := fnBody "updateExcess" } := rfl

theorem inhibitorW_toNat : inhibitorW.toNat = 2 ^ 256 - 1 := rfl
theorem preForkW_toNat : preForkW.toNat = 2 ^ 256 - 2 := rfl

-- LIBRARY CANDIDATE
theorem size_ne_iff {n : Nat} (hn : n < UInt256.size) : UInt256.ofNat n ≠ UInt256.ofNat 0 ↔ n ≠ 0 := by
  constructor
  · intro h hz; exact h (by rw [hz])
  · intro h hz
    have ht := congrArg UInt256.toNat hz
    rw [ofNat_toNat_mod, ofNat_toNat_mod, Nat.mod_eq_of_lt hn] at ht
    exact h (by simpa using ht)

/-- **`updateExcess`**: the excess stored. -/
theorem updateExcess_body {imms : Store} {evm : EVM.State} {M : AccountMap} {I : ExecutionEnv}
    (hI : evm.executionEnv = I) (hM : evm.accountMap = M) (hp : I.perm = true)
    (hsize : I.calldata.size < UInt256.size) :
    ∃ s evm' v, ExecFuncBody fork config (fr (fbLocals I.calldata) imms) evm (fnBody "updateExcess")
      (.returned s evm' v) ∧ evm'.executionEnv = I ∧
      evm'.accountMap = sstoreAccountMap I.codeOwner M ⟨0⟩ (syExcess M I) := by
  have hco : evm.executionEnv.codeOwner = I.codeOwner := by rw [hI]
  have hpe : evm.executionEnv.perm = true := by rw [hI]; exact hp
  have hin : (fbLocals I.calldata)["input"]? = some (.bytes I.calldata) := by lk
  have hlen : ∀ L : Store, L["input"]? = some (.bytes I.calldata) →
      evalExpr? config (fr L imms) evm (.binary .ne (.arrayLength .localVar ⟨"input", []⟩) (.intLit 0)) =
        .ok (.bool (!decide ((I.calldata.size : Int) = 0))) := fun L h => by
    rw [ev_binary (by decide) (by decide) (ev_len_input h) (ev_intLit 0), bo_ne_int]
  by_cases hs : I.calldata.size ≠ 0
  · have hx : syExcess M I = inhibitorW := by
      unfold syExcess; rw [if_pos ((size_ne_iff hsize).mpr hs)]
    refine ⟨_, _, _, .execBlockRet (.consReturn (ExecStmt.iteTrue (by rw [hlen _ hin, decide_eq_false (by exact_mod_cast hs)]; rfl)
      (.consNormal (ExecStmt.assign (Or.inr hpe) (by evd) (as_excess (by simp) inhibitorW))
        (bl_return evs_nil)))), ?_, ?_⟩
    · rw [st_env, hI]
    · rw [st_map, hM, hco, hx]; rfl
  have hs0 : I.calldata.size = 0 := by omega
  have hc0 : evalExpr? config (fr (fbLocals I.calldata) imms) evm
      (.binary .ne (.arrayLength .localVar ⟨"input", []⟩) (.intLit 0)) = .ok (.bool false) := by
    rw [hlen _ hin, hs0]; rfl
  have hx0 : ¬ (UInt256.ofNat I.calldata.size ≠ UInt256.ofNat 0) := by rw [hs0]; simp
  have he : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 0) = syW M I ⟨0⟩ :=
    ld_eq hco hM _
  have hc : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 1) = syW M I (UInt256.ofNat 1) :=
    ld_eq hco hM _
  have fin : ∀ L' : Store, L'["next"]? = some (.int (syExcess M I).toNat) → L'.get? "excess" = none →
      ExecBlock fork config (fr L' imms) evm [.assign .storage ⟨"excess", []⟩ (.var "next")]
        (.ok (fr L' imms) (Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 0) (syExcess M I))) :=
    fun L' h1 h2 => .consNormal (ExecStmt.assign (Or.inr hpe) (ev_var' h1) (as_excess h2 _)) .nil
  have hpost : ∀ e' : EVM.State, e' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 0) (syExcess M I) →
      e'.executionEnv = I ∧ e'.accountMap = sstoreAccountMap I.codeOwner M ⟨0⟩ (syExcess M I) := by
    rintro e' rfl
    exact ⟨by rw [st_env, hI], by rw [st_map, hM, hco]; rfl⟩
  by_cases hpre : (syW M I ⟨0⟩).toNat < 2 ^ 256 - 2
  · have hp0 : ¬ (UInt256.isZero (UInt256.gt preForkW (syW M I ⟨0⟩)) ≠ UInt256.ofNat 0) := by
      rw [ugt_one (by rw [preForkW_toNat]; omega)]; decide
    have hsum : ((syW M I ⟨0⟩).toNat + (syW M I (UInt256.ofNat 1)).toNat : Int) % ((2 ^ 256 : Nat) : Int) =
        ((syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩).toNat : Int) := by
      rw [uadd_toNat]; unfold UInt256.size; push_cast; rw [Int.add_comm]
    have hcond : evalExpr? config (fr ((((fbLocals I.calldata).insert "previous" (.int (syW M I ⟨0⟩).toNat)).insert "added" (.int (syW M I (UInt256.ofNat 1)).toNat)).insert "next" (.int 0)) imms) evm
        (.binary .lt (.var "previous") (.const "EXCESS_PRE_FORK")) = .ok (.bool true) := by
      evd; simp; omega
    obtain ⟨h1, h2⟩ := hpost _ rfl
    by_cases hg : 512 < (syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩).toNat
    · have hx : syExcess M I = UInt256.sub (syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩) (UInt256.ofNat 512) := by
        unfold syExcess
        rw [if_neg hx0, if_neg hp0, if_pos (by rw [ugt_one (by exact hg)]; decide)]
      have hxt : (syExcess M I).toNat = (syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩).toNat - 512 := by
        rw [hx, usub_toNat (by exact le_of_lt hg)]; rfl
      refine ⟨_, _, _, .execBlockOK (.consNormal (ExecStmt.iteFalse hc0 .nil)
        (bl_let (v := .int (syW M I ⟨0⟩).toNat) (by rw [ev_excess (by simp), he])
        (bl_let (v := .int (syW M I (UInt256.ofNat 1)).toNat) (by rw [ev_count (by simp), hc])
        (bl_let (ev_intLit 0) (.consNormal (ExecStmt.iteTrue (stele := fr ((((fbLocals I.calldata).insert "previous" (.int (syW M I ⟨0⟩).toNat)).insert "added" (.int (syW M I (UInt256.ofNat 1)).toNat)).insert "next" (.int 0)) imms) hcond
          (bl_let (v := .int (syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩).toNat) ?_
            (.consNormal (ExecStmt.iteTrue ?_
              (bl_assign (v := .int ((syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩).toNat - 512 : Nat)) (old := .int 0)
                (by lk) ?_ bl_nil)) .nil)))
          (fin _ (by rw [Std.HashMap.getElem?_insert_self, hxt]) (by gn))))))), h1, h2⟩
      · evd; rw [hsum]
      · evd; simp; omega
      · evd; congr 2; omega
    · have hx : syExcess M I = ⟨0⟩ := by
        unfold syExcess
        rw [if_neg hx0, if_neg hp0, if_neg (by rw [ugt_zero (by rw [ofNat_toNat_mod]; unfold UInt256.size; omega)]; decide)]
      refine ⟨_, _, _, .execBlockOK (.consNormal (ExecStmt.iteFalse hc0 .nil)
        (bl_let (v := .int (syW M I ⟨0⟩).toNat) (by rw [ev_excess (by simp), he])
        (bl_let (v := .int (syW M I (UInt256.ofNat 1)).toNat) (by rw [ev_count (by simp), hc])
        (bl_let (ev_intLit 0) (.consNormal (ExecStmt.iteTrue (stele := fr ((((fbLocals I.calldata).insert "previous" (.int (syW M I ⟨0⟩).toNat)).insert "added" (.int (syW M I (UInt256.ofNat 1)).toNat)).insert "next" (.int 0)) imms) hcond
          (bl_let (v := .int (syW M I (UInt256.ofNat 1) + syW M I ⟨0⟩).toNat) ?_
            (.consNormal (ExecStmt.iteFalse ?_ .nil) .nil)))
          (fin _ (by rw [Std.HashMap.getElem?_insert, if_neg (by decide), Std.HashMap.getElem?_insert_self, hx]; rfl) (by gn))))))), h1, h2⟩
      · evd; rw [hsum]
      · evd; simp; omega
  · have hx : syExcess M I = ⟨0⟩ := by
      unfold syExcess
      rw [if_neg hx0, if_pos (by rw [ugt_zero (by rw [preForkW_toNat]; omega)]; decide)]
    obtain ⟨h1, h2⟩ := hpost _ rfl
    refine ⟨_, _, _, .execBlockOK (.consNormal (ExecStmt.iteFalse hc0 .nil)
      (bl_let (v := .int (syW M I ⟨0⟩).toNat) (by rw [ev_excess (by simp), he])
      (bl_let (v := .int (syW M I (UInt256.ofNat 1)).toNat) (by rw [ev_count (by simp), hc])
      (bl_let (ev_intLit 0) (.consNormal (ExecStmt.iteFalse (stele := fr ((((fbLocals I.calldata).insert "previous" (.int (syW M I ⟨0⟩).toNat)).insert "added" (.int (syW M I (UInt256.ofNat 1)).toNat)).insert "next" (.int 0)) imms) ?_ .nil)
        (fin ((((fbLocals I.calldata).insert "previous" (.int (syW M I ⟨0⟩).toNat)).insert "added" (.int (syW M I (UInt256.ofNat 1)).toNat)).insert "next" (.int 0)) (by lk; rw [hx]; rfl) (by gn))))))), h1, h2⟩
    evd
    simp
    omega


/-! ## `processRequests` and the `fallback` -/

/-- Look up a local (or its absence) in a frame built by `insert`s and internal calls. -/
macro "lkr" : tactic => `(tactic| simp (config := { decide := true }) only [resumeAfterInternalCall,
  collapseReturns, fbLocals, fr, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
  Std.HashMap.getElem?_empty, ite_true, ite_false])

theorem lookup_processRequests : lookupCallable? contract "processRequests" = some
    { params := [⟨"input", .bytes⟩], returnType := [.bytes], body := fnBody "processRequests" } := rfl

/-- **`processRequests`**: the records returned; the head, the excess and the count stored. -/
theorem processRequests_body {imms : Store} {evm : EVM.State} {σ : AccountMap} {I : ExecutionEnv}
    (hI : evm.executionEnv = I) (hM : evm.accountMap = σ) (hwf : storageWF σ I)
    (hsize : I.calldata.size < UInt256.size) :
    (I.perm = true → ∃ s evm', ExecFuncBody fork config (fr (fbLocals I.calldata) imms) evm (fnBody "processRequests")
      (.returned s evm' (some [.bytes (bs (syReqs σ I (syHead σ I) (syN σ I).toNat))])) ∧
      evm'.accountMap = sySysMap σ I) ∧
    (I.perm = false → ExecFuncBody fork config (fr (fbLocals I.calldata) imms) evm (fnBody "processRequests")
      .staticViolation) := by
  obtain ⟨hdt, hdf⟩ := dequeue_body (imms := imms) hI hM hwf
  constructor
  · intro hp
    obtain ⟨s1, evm1, hb1, hI1, hM1⟩ := hdt hp
    obtain ⟨s2, evm2, v2, hb2, hI2, hM2⟩ := updateExcess_body (imms := imms) (fork := fork) hI1 hM1 hp hsize
    have hco2 : evm2.executionEnv.codeOwner = I.codeOwner := by rw [hI2]
    refine ⟨_, _, .execBlockRet (.consNormal (ExecStmt.internalCallReturn evs_nil lookup_dequeue rfl hb1)
      (.consNormal (ExecStmt.internalCallReturn (evs_cons (ev_var' (by lkr)) evs_nil) lookup_updateExcess rfl hb2)
      (.consNormal (ExecStmt.assign (Or.inr (by rw [hI2]; exact hp)) (ev_intLit 0) (as_count (by lkr) ⟨0⟩))
      (bl_return (evs_cons (ev_var' (by lkr)) evs_nil))))), ?_⟩
    rw [st_map, hM2, hco2]
    rfl
  · intro hp
    exact .execBlockStatic (.consStatic (ExecStmt.internalCallStatic evs_nil lookup_dequeue rfl (hdf hp)))

/-- **The `fallback` of a call from `SYSTEM_ADDRESS`.** -/
theorem fb_system {evm : EVM.State} {σ : AccountMap} {I : ExecutionEnv}
    (hI : evm.executionEnv = I) (hM : evm.accountMap = σ) (hwf : storageWF σ I)
    (hsize : I.calldata.size < UInt256.size) (hsys : I.source = systemAddress) :
    (I.perm = true → ∃ s evm', ExecFuncBody fork config (fr (fbLocals I.calldata) ∅) evm fbBody
      (.returned s evm' (some [.bytes (bs (syReqs σ I (syHead σ I) (syN σ I).toNat))])) ∧
      evm'.accountMap = sySysMap σ I) ∧
    (I.perm = false → ExecFuncBody fork config (fr (fbLocals I.calldata) ∅) evm fbBody .staticViolation) := by
  have hc : evalExpr? config (fr (fbLocals I.calldata) ∅) evm
      (.binary .eq (.env .caller) (.const "SYSTEM_ADDRESS")) = .ok (.bool true) := by
    rw [ev_isSys, hI, hsys]; simp
  obtain ⟨hpt, hpf⟩ := processRequests_body (imms := ∅) (fork := fork) hI hM hwf hsize
  constructor
  · intro hp
    obtain ⟨s1, evm1, hb1, hM1⟩ := hpt hp
    exact ⟨_, _, .execBlockRet (.consReturn (ExecStmt.iteTrue hc
      (.consNormal (ExecStmt.internalCallReturn (evs_cons (ev_var' (by lkr)) evs_nil) lookup_processRequests rfl hb1)
        (bl_return (evs_cons (ev_var' (by lkr)) evs_nil))))), hM1⟩
  · intro hp
    exact .execBlockStatic (.consStatic (ExecStmt.iteTrue hc (.consStatic
      (ExecStmt.internalCallStatic (evs_cons (ev_var' (by lkr)) evs_nil) lookup_processRequests rfl (hpf hp)))))

end LeanXMSS.PQValidatorRegistrations
