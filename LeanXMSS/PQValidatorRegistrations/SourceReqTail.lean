import LeanXMSS.PQValidatorRegistrations.SourceStorage
import LeanXMSS.PQValidatorRegistrations.ReqModel
import LeanXMSS.PQValidatorRegistrations.Common

/-!
# The specification: the stores of an accepted request

`addTail` is `addRequest` after `require(accepted)`: `count = count + 1`, the record
`queue[queueTail]` (the caller, the calldata words at 0, 32 and 64, and the word at 96 with its last
8 bytes cleared), `emit Registered(…)` and `queueTail = tail + 1`.  `addTail_ok`: with write
permission it runs to completion, and leaves the account map `reqMap σ I` (`ReqModel.lean`), the
one block 955 of the bytecode leaves.  `addTail_static`: without, the first store halts.
`addRequest_ok`/`addRequest_static` put the prefix of `addRequest` (`addPrefix`, the checks and the
verification) in front: an internal call of `addRequest` returns no values
(`ExecFuncBody.execBlockOK`).

The queue index is checked against `QUEUE_CAPACITY = 2^64`: `reqT_lt_of_slotWord` gives the bound
from `storageWF`.
-/

open Stele ABI Ethereum Reasoning.Theory Reasoning.Reach

namespace LeanXMSS.PQValidatorRegistrations

namespace ReqTail

/-- The expressions of the record. -/
abbrev u256T : StorageType := .elem (.int (.uint ⟨256, by decide⟩))
abbrev b32T : StorageType := .elem (.bytes ⟨31, by decide⟩)
abbrev qfield (f : String) : StorageRef := ⟨"queue", [.aindex (.var "tail"), .field f]⟩
abbrev wordE (s : Nat) : Expr := .cast (.bytesSlice (.var "input") (.intLit s) (.intLit (s + 32 : Nat))) b32T
abbrev word4E : Expr := .cast (.abiEncodePacked
  [(ABI.ABIType.bytes, Stele.Expr.bytesSlice (.var "input") (.intLit 96) (.const "INPUT_SIZE")),
   (ABI.ABIType.bytes, Stele.Expr.fixedBytesLit ⟨7, by decide⟩ [0, 0, 0, 0, 0, 0, 0, 0])]) b32T
abbrev srcE : Expr := .cast (.cast (.env .caller) (.elem (.int (.uint ⟨160, by decide⟩)))) u256T
abbrev logE : List Expr := [.abiEncodePacked
  [(ABI.ABIType.elem (ABI.ElemType.address), Stele.Expr.env (Stele.EnvVar.caller)),
   (ABI.ABIType.bytes, Stele.Expr.bytesSlice (Stele.Expr.var "input") (Stele.Expr.intLit 0) (Stele.Expr.const "INPUT_SIZE"))]]

def qbase (k : Int) : UInt256 := ⟨4⟩ + UInt256.ofNat ((keyValueToWord (.int k)).toNat * 5)

theorem qty : storageTypeAt? contract.storage { base := "queue" } = some (.array (.struct "Registration"
    [("sourceAddress", .elem (.int (.uint ⟨256, by decide⟩))), ("word1", .elem (.bytes ⟨31, by decide⟩)),
     ("word2", .elem (.bytes ⟨31, by decide⟩)), ("word3", .elem (.bytes ⟨31, by decide⟩)),
     ("word4", .elem (.bytes ⟨31, by decide⟩))]) 18446744073709551616) := rfl

theorem as_q0 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["tail"]? = some (.int k)) (val : UInt256) :
    assignStorageRef? config (fr L imms) evm .storage
      ⟨"queue", [.aindex (.var "tail"), .field "sourceAddress"]⟩ (.int (val.toNat : Int)) =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (qbase k) val) := by
  apply assignStorageRef_storage_scalar_value (loc := uint256Loc (qbase k))
    (er := ⟨"queue", [.aindex (.int k), .field "sourceAddress"]⟩)
    (ty := .elem (.int (.uint ⟨256, by decide⟩))) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [uint256Loc]; rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 _ _ _

theorem as_q1 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["tail"]? = some (.int k)) (v : Value) (w : UInt256)
    (hv : valueToWord v = some w) :
    assignStorageRef? config (fr L imms) evm .storage
      ⟨"queue", [.aindex (.var "tail"), .field "word1"]⟩ v =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (qbase k + ⟨1⟩) w) := by
  apply assignStorageRef_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨1⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word1"]⟩)
    (ty := .elem (.bytes ⟨31, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc, qbase]; rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_bytes32 _ _ _ _ hv

theorem as_q2 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["tail"]? = some (.int k)) (v : Value) (w : UInt256)
    (hv : valueToWord v = some w) :
    assignStorageRef? config (fr L imms) evm .storage
      ⟨"queue", [.aindex (.var "tail"), .field "word2"]⟩ v =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (qbase k + ⟨2⟩) w) := by
  apply assignStorageRef_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨2⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word2"]⟩)
    (ty := .elem (.bytes ⟨31, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc, qbase]; rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_bytes32 _ _ _ _ hv

theorem as_q3 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["tail"]? = some (.int k)) (v : Value) (w : UInt256)
    (hv : valueToWord v = some w) :
    assignStorageRef? config (fr L imms) evm .storage
      ⟨"queue", [.aindex (.var "tail"), .field "word3"]⟩ v =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (qbase k + ⟨3⟩) w) := by
  apply assignStorageRef_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨3⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word3"]⟩)
    (ty := .elem (.bytes ⟨31, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc, qbase]; rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_bytes32 _ _ _ _ hv

theorem as_q4 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["tail"]? = some (.int k)) (v : Value) (w : UInt256)
    (hv : valueToWord v = some w) :
    assignStorageRef? config (fr L imms) evm .storage
      ⟨"queue", [.aindex (.var "tail"), .field "word4"]⟩ v =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (qbase k + ⟨4⟩) w) := by
  apply assignStorageRef_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨4⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word4"]⟩)
    (ty := .elem (.bytes ⟨31, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc, qbase]; rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_bytes32 _ _ _ _ hv

theorem as_count {L imms : Store} {evm : EVM.State} (hL : L.get? "count" = none) (val : UInt256) :
    assignStorageRef? config (fr L imms) evm .storage ⟨"count", []⟩ (.int (val.toNat : Int)) =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 1) val) := by
  apply assignStorageRef_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 1))
    (er := ⟨"count", []⟩) (ty := .elem (.int (.uint ⟨256, by decide⟩))) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 _ _ _

theorem as_queueTail {L imms : Store} {evm : EVM.State} (hL : L.get? "queueTail" = none) (val : UInt256) :
    assignStorageRef? config (fr L imms) evm .storage ⟨"queueTail", []⟩ (.int (val.toNat : Int)) =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 3) val) := by
  apply assignStorageRef_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 3))
    (er := ⟨"queueTail", []⟩) (ty := .elem (.int (.uint ⟨256, by decide⟩))) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 _ _ _


section
variable {L imms : Store} {evm : EVM.State} {cd : ByteArray}

@[leanxmss_ev] theorem tconst_INPUT_SIZE : constantValue? contract "INPUT_SIZE" = .ok (.int 120) := rfl

-- LIBRARY CANDIDATE
/-- The calldata word at `s`, as a byte string of 32 bytes in the calldata. -/
theorem cdw_extract (s : Nat) (h : s + 32 ≤ cd.size) :
    uInt256OfByteArray (cd.readBytes s 32) = UInt256.ofNat (fromBytesBigEndian (cd.extract s (s + 32)).toList) := by
  rw [uInt256OfByteArray_eq, readBytes_eq]
  have hx : (cd.extract s (s + 32)).size = 32 := by rw [ByteArray.size_extract]; omega
  rw [hx, Nat.sub_self]
  have he : cd.extract s (s + 32) ++ ByteArray.zeroes 0 = cd.extract s (s + 32) := by
    apply ByteArray.ext; simp [ByteArray.zeroes]; rfl
  rw [he]; rfl

-- LIBRARY CANDIDATE
theorem ex_len (s : Nat) (h : s + 32 ≤ cd.size) : (cd.extract s (s + 32)).toList.length = 32 := by
  have hs := ByteArray.size_extract (a := cd) (b := s) (e := s + 32)
  rw [Reasoning.Theory.byteArray_toList_eq, Array.length_toList]
  rw [ByteArray.size] at hs; omega

/-- `queue[tail].wordN = bytes32(input[s : s + 32])`. -/
theorem ev_word (hI : L["input"]? = some (.bytes cd)) (s : Nat) (h : s + 32 ≤ cd.size) :
    evalExpr? config (fr L imms) evm (.cast (.bytesSlice (.var "input") (.intLit s) (.intLit (s + 32 : Nat)))
      (.elem (.bytes ⟨31, by decide⟩))) = .ok (.fixedBytes ⟨31, by decide⟩ (cd.extract s (s + 32)).toList) := by
  evd [hI]
  rw [castValue_bytes_fixedBytes, Int.toNat_natCast, Int.toNat_natCast,
    resizeBytesRight_of_le (by rw [ex_len s h]; rfl), List.take_of_length_le (by rw [ex_len s h]; rfl)]
  rfl

theorem vw_word (s : Nat) (h : s + 32 ≤ cd.size) :
    valueToWord (.fixedBytes ⟨31, by decide⟩ (cd.extract s (s + 32)).toList) =
      some (uInt256OfByteArray (cd.readBytes s 32)) := by
  rw [cdw_extract s h]
  simp [valueToWord, ex_len s h]; rfl

/-- `queue[tail].word4 = bytes32(bytes.concat(input[96 : 120], bytes8(0)))`. -/
theorem ev_word4 (hI : L["input"]? = some (.bytes cd)) (h : 128 ≤ cd.size) :
    evalExpr? config (fr L imms) evm (.cast (.abiEncodePacked
         [(ABI.ABIType.bytes, Stele.Expr.bytesSlice (.var "input") (.intLit 96) (.const "INPUT_SIZE")),
          (ABI.ABIType.bytes, Stele.Expr.fixedBytesLit ⟨7, by decide⟩ [0, 0, 0, 0, 0, 0, 0, 0])])
      (.elem (.bytes ⟨31, by decide⟩))) =
      .ok (.fixedBytes ⟨31, by decide⟩ ((cd.extract 96 120).toList ++ List.replicate 8 0)) := by
  have hl : (cd.extract 96 120).toList.length = 24 := by
    have hs := ByteArray.size_extract (a := cd) (b := 96) (e := 120)
    rw [Reasoning.Theory.byteArray_toList_eq, Array.length_toList]
    rw [ByteArray.size] at hs; omega
  evd [hI]
  rw [castValue_bytes_fixedBytes, Model.bs_toList, resizeBytesRight_of_le (by simp [hl]; rfl),
    List.take_of_length_le (by simp [hl]; rfl)]
  rfl

theorem vw_word4 (h : 128 ≤ cd.size) :
    valueToWord (.fixedBytes ⟨31, by decide⟩ ((cd.extract 96 120).toList ++ List.replicate 8 0)) =
      some (UInt256.shiftLeft (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes 96 32)) (UInt256.ofNat 64))
        (UInt256.ofNat 64)) := by
  have hl : ∀ a b, b ≤ cd.size → a ≤ b → (cd.extract a b).toList.length = b - a := by
    intro a b hb hab
    have hs := ByteArray.size_extract (a := cd) (b := a) (e := b)
    rw [Reasoning.Theory.byteArray_toList_eq, Array.length_toList]
    rw [ByteArray.size] at hs; omega
  have hsplit : (cd.extract 96 128).toList = (cd.extract 96 120).toList ++ (cd.extract 120 128).toList := by
    conv => lhs; rw [← Model.bs_toList_self cd]
    conv => rhs; rw [← Model.bs_toList_self cd]
    simp only [Model.bs_extract, Model.bs_toList, Model.sl]
    rw [show 128 - 96 = 24 + 8 by rfl, List.take_add, List.drop_drop]
  simp only [valueToWord, List.length_append, hl 96 120 (by omega) (by omega), List.length_replicate]
  rw [if_pos trivial]
  refine congrArg some (u256_inj ?_)
  rw [cdw_extract 96 (by omega), shiftLeft_toNat _ _ (by omega), shiftRight_toNat _ _ (by omega)]
  have hlt : fromBytesBigEndian (cd.extract 96 (96 + 32)).toList < 2 ^ 256 := by
    have hf := fromBytes'_lt (cd.extract 96 (96 + 32)).toList.reverse
    rw [List.length_reverse, hl 96 128 (by omega) (by omega)] at hf
    unfold fromBytesBigEndian; simpa using hf
  have hdiv : fromBytesBigEndian (cd.extract 96 128).toList / 2 ^ 64 =
      fromBytesBigEndian (cd.extract 96 120).toList := by
    have hd := fromBytesBigEndian_append_div (cd.extract 96 120).toList (cd.extract 120 128).toList
    rwa [hl 120 128 (by omega) (by omega), ← hsplit] at hd
  have e1 : (UInt256.ofNat (fromBytesBigEndian (cd.extract 96 (96 + 32)).toList)).toNat =
      fromBytesBigEndian (cd.extract 96 128).toList := by
    rw [ofNat_toNat_mod]; exact Nat.mod_eq_of_lt hlt
  rw [e1, hdiv]
  show (UInt256.ofNat _).toNat = _
  rw [ofNat_toNat_mod, fromBytesBigEndian_append_zeros]; rfl

/-- `queue[tail].sourceAddress = uint256(uint160(msg.sender))`. -/
theorem ev_src :
    evalExpr? config (fr L imms) evm (.cast (.cast (.env .caller) (.elem (.int (.uint ⟨160, by decide⟩))))
      (.elem (.int (.uint ⟨256, by decide⟩)))) =
      .ok (.int ((UInt256.ofNat evm.executionEnv.source.val).toNat : Int)) := by
  have hx : evm.executionEnv.source.val < 2 ^ 160 := evm.executionEnv.source.isLt
  have h1 : castValue? (.address evm.executionEnv.source) (.elem (.int (.uint ⟨160, by decide⟩))) =
      some (.int (evm.executionEnv.source.val : Int)) := by
    simp only [castValue?, EVM.twoPow]; exact if_pos hx
  simp only [evalExpr?, envValue, pure, bind, EvalResult.bind, h1, EvalResult.ofOption, cast_int_uint]
  rw [ofNat_toNat_mod, Nat.mod_eq_of_lt (by unfold UInt256.size; omega),
    Int.emod_eq_of_lt (by omega) (by push_cast; omega)]

-- LIBRARY CANDIDATE
theorem inc_mod (x : UInt256) :
    ((x.toNat : Int) + 1) % ((2 ^ 256 : Nat) : Int) = ((UInt256.ofNat 1 + x).toNat : Int) := by
  rw [uadd_toNat, show (UInt256.ofNat 1).toNat = 1 from rfl, show UInt256.size = 2 ^ 256 from rfl]
  push_cast; ring_nf

/-- `count = uint256(count + 1)`. -/
theorem ev_count1 (hL : L.get? "count" = none) :
    evalExpr? config (fr L imms) evm (.cast (.binary .add (.storage ⟨"count", []⟩) (.intLit 1))
      (.elem (.int (.uint ⟨256, by decide⟩)))) =
      .ok (.int ((UInt256.ofNat 1 + Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 1)).toNat : Int)) := by
  evd [ev_count hL]
  rw [inc_mod]

/-- `queueTail = uint256(tail + 1)`. -/
theorem ev_tail1 {T : UInt256} (hT : L["tail"]? = some (.int (T.toNat : Int))) :
    evalExpr? config (fr L imms) evm (.cast (.binary .add (.var "tail") (.intLit 1))
      (.elem (.int (.uint ⟨256, by decide⟩)))) =
      .ok (.int ((UInt256.ofNat 1 + T).toNat : Int)) := by
  evd [hT]
  rw [inc_mod]

theorem ev_log (hI : L["input"]? = some (.bytes cd)) (hsz : cd.size = 2014) :
    ∃ vs, evalExprs? config (fr L imms) evm logE = .ok vs := by
  have hc : evalExpr? config (fr L imms) evm (.env .caller) = .ok (.address evm.executionEnv.source) := by
    simp [evalExpr?, envValue, pure]
  evd [hI, hsz, hc]
  simp [encodePackedValue?, EvalResult.ofOption, bind, EvalResult.bind]

theorem qbase_eq (T : UInt256) :
    qbase (T.toNat : Int) = UInt256.ofNat 4 + UInt256.mul (UInt256.ofNat 5) T := by
  have hk : keyValueToWord (.int (T.toNat : Int)) = T := wordOfInt_ofNat_toNat T
  unfold qbase; rw [hk]
  apply u256_inj
  rw [uadd_toNat, uadd_toNat, ofNat_toNat_mod, u256_mul_toNat, ofNat_toNat_mod]
  rw [Nat.mul_comm]; rfl

-- LIBRARY CANDIDATE
theorem one_toNat : (UInt256.ofNat 1).toNat = 1 := rfl

-- LIBRARY CANDIDATE
theorem off1 (B : UInt256) : B + ⟨1⟩ = UInt256.ofNat 1 + B := by
  apply u256_inj; simp only [uadd_toNat, one_toNat]; show (_ + 1) % _ = _; rw [show UInt256.size = 2 ^ 256 from rfl] at *; omega
-- LIBRARY CANDIDATE
theorem off2 (B : UInt256) : B + ⟨2⟩ = UInt256.ofNat 1 + (UInt256.ofNat 1 + B) := by
  apply u256_inj; simp only [uadd_toNat, one_toNat]; show (_ + 2) % _ = _; rw [show UInt256.size = 2 ^ 256 from rfl] at *
  omega
-- LIBRARY CANDIDATE
theorem off3 (B : UInt256) : B + ⟨3⟩ = UInt256.ofNat 1 + (UInt256.ofNat 1 + (UInt256.ofNat 1 + B)) := by
  apply u256_inj; simp only [uadd_toNat, one_toNat]; show (_ + 3) % _ = _; rw [show UInt256.size = 2 ^ 256 from rfl] at *
  omega
-- LIBRARY CANDIDATE
theorem off4 (B : UInt256) :
    B + ⟨4⟩ = UInt256.ofNat 1 + (UInt256.ofNat 1 + (UInt256.ofNat 1 + (UInt256.ofNat 1 + B))) := by
  apply u256_inj; simp only [uadd_toNat, one_toNat]; show (_ + 4) % _ = _; rw [show UInt256.size = 2 ^ 256 from rfl] at *
  omega

end

-- LIBRARY CANDIDATE
theorem gq {L : Store} {x y : String} {v : Value} (hxy : (x == y) = false) :
    (L.insert x v).get? y = L.get? y := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
    if_neg (by simp [hxy])]

end ReqTail

open ReqTail

/-- `addRequest` after `require(accepted)`: the stores of an accepted request. -/
def addTail : List Stmt :=
  [.assign .storage ⟨"count", []⟩ (.cast (.binary .add (.storage ⟨"count", []⟩) (.intLit 1)) u256T),
   .letDecl "tail" (some (.elem (.int (.uint ⟨256, by decide⟩)))) (.storage ⟨"queueTail", []⟩),
   .assign .storage (qfield "sourceAddress") srcE,
   .assign .storage (qfield "word1") (wordE 0),
   .assign .storage (qfield "word2") (wordE 32),
   .assign .storage (qfield "word3") (wordE 64),
   .assign .storage (qfield "word4") word4E,
   .emit "Registered" logE,
   .assign .storage ⟨"queueTail", []⟩ (.cast (.binary .add (.var "tail") (.intLit 1)) u256T)]

/-- `addRequest` up to `require(accepted)`. -/
def addPrefix : List Stmt := (fnBody "addRequest").take 7

theorem fnBody_addRequest : fnBody "addRequest" = addPrefix ++ addTail := by
  decide +kernel


theorem addTail_ok {L imms : Store} {evm : EVM.State}
    (hperm : evm.executionEnv.perm = true)
    (hI : L["input"]? = some (.bytes evm.executionEnv.calldata))
    (hsz : evm.executionEnv.calldata.size = 2014)
    (hC : L.get? "count" = none) (hQ : L.get? "queue" = none) (hQT : L.get? "queueTail" = none)
    (hT : (reqT evm.accountMap evm.executionEnv).toNat < 2 ^ 64) :
    ∃ L' evm', ExecBlock fork config (fr L imms) evm addTail (.ok (fr L' imms) evm') ∧
      evm'.accountMap = reqMap evm.accountMap evm.executionEnv ∧ evm'.executionEnv = evm.executionEnv := by
  have hE : ∀ (x : EVM.State) (a : AccountAddress) (k v : UInt256),
      (Stele.EVM.storageStore x a k v).executionEnv = x.executionEnv :=
    fun x a k v => storageStore_executionEnv x a k v
  have hP : ∀ (x : EVM.State) (a : AccountAddress) (k v : UInt256), x.executionEnv.perm = true →
      (Stele.EVM.storageStore x a k v).executionEnv.perm = true := fun x a k v h => by rw [hE]; exact h
  set evm1 := Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 1)
    (UInt256.ofNat 1 + Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 1)) with h1
  have e1 : evm1.executionEnv = evm.executionEnv := hE _ _ _ _
  set T := Stele.EVM.storageLoad evm1 evm1.executionEnv.codeOwner (UInt256.ofNat 3) with hTdef
  have hTr : T = reqT evm.accountMap evm.executionEnv := by
    rw [hTdef, storageLoad_eq_solcSlotWord, e1, h1, storageStore_accountMap, storageLoad_eq_solcSlotWord]
  have hT' : T.toNat < 2 ^ 64 := hTr ▸ hT
  set L1 := L.insert "tail" (.int (T.toNat : Int)) with hL1
  have hK : L1["tail"]? = some (.int (T.toNat : Int)) := by rw [hL1]; lk
  have hQ1 : L1.get? "queue" = none := by rw [hL1, gq (by decide)]; exact hQ
  have hQT1 : L1.get? "queueTail" = none := by rw [hL1, gq (by decide)]; exact hQT
  have hI1 : L1["input"]? = some (.bytes evm.executionEnv.calldata) := by
    rw [hL1, Std.HashMap.getElem?_insert, if_neg (by decide)]; exact hI
  have hk0 : (0 : Int) ≤ (T.toNat : Int) := by omega
  have hk : (T.toNat : Int) < 2 ^ 64 := by exact_mod_cast hT'
  have hsz' : evm.executionEnv.calldata.size = 2014 := hsz
  refine ⟨L1, ?evmF, ?blk, ?acc, ?env⟩
  case blk =>
    refine .consNormal (ExecStmt.assign (Or.inr hperm) (ev_count1 hC) (as_count hC _)) ?_
    refine .consNormal (ExecStmt.letDecl (value := .int (T.toNat : Int)) (ev_queueTail hQT)) ?_
    refine .consNormal (ExecStmt.assign (Or.inr (hP _ _ _ _ hperm)) ev_src (as_q0 _ hk0 hk hQ1 hK _)) ?_
    refine .consNormal (ExecStmt.assign (Or.inr (hP _ _ _ _ (hP _ _ _ _ hperm))) (ev_word hI1 0 (by omega))
      (as_q1 _ hk0 hk hQ1 hK _ _ (vw_word 0 (by omega)))) ?_
    refine .consNormal (ExecStmt.assign (Or.inr (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ hperm))))
      (ev_word hI1 32 (by omega)) (as_q2 _ hk0 hk hQ1 hK _ _ (vw_word 32 (by omega)))) ?_
    refine .consNormal (ExecStmt.assign (Or.inr (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ hperm)))))
      (ev_word hI1 64 (by omega)) (as_q3 _ hk0 hk hQ1 hK _ _ (vw_word 64 (by omega)))) ?_
    refine .consNormal (ExecStmt.assign
      (Or.inr (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ hperm))))))
      (ev_word4 hI1 (by omega)) (as_q4 _ hk0 hk hQ1 hK _ _ (vw_word4 (by omega)))) ?_
    obtain ⟨vs, hvs⟩ := ev_log (evm := Stele.EVM.storageStore (Stele.EVM.storageStore (Stele.EVM.storageStore
      (Stele.EVM.storageStore (Stele.EVM.storageStore evm1 evm1.executionEnv.codeOwner (qbase (T.toNat : Int))
        (UInt256.ofNat evm1.executionEnv.source.val)) _ _ _) _ _ _) _ _ _) _ _ _) (imms := imms) hI1 hsz
    refine .consNormal (ExecStmt.emit
      (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ hperm)))))) hvs) ?_
    refine .consNormal (ExecStmt.assign
      (Or.inr (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ (hP _ _ _ _ hperm)))))))
      (ev_tail1 hK) (as_queueTail hQT1 _)) ?_
    exact .nil
  case env => simp only [hE]
  case acc =>
    simp only [hE, storageStore_accountMap, qbase_eq, off1, off2, off3, off4]
    rw [hTr, storageLoad_eq_solcSlotWord]
    rfl

theorem addTail_static {L imms : Store} {evm : EVM.State}
    (hperm : evm.executionEnv.perm = false) (hC : L.get? "count" = none) :
    ExecBlock fork config (fr L imms) evm addTail .staticViolation :=
  .consStatic (ExecStmt.assignStatic (ev_count1 hC) (as_count hC _) hperm)

/-- The tail is below the capacity when it is so before the request (`storageWF`). -/
theorem reqT_lt_of_slotWord {σ : AccountMap} {I : ExecutionEnv} (h : (slotWord σ I 3).toNat < 2 ^ 64) :
    (reqT σ I).toNat < 2 ^ 64 := by
  have hs : solcSlotWord σ I (UInt256.ofNat 3) = slotWord σ I 3 := by
    unfold slotWord solcSlotWord
    cases σ.get? I.codeOwner with
    | none => simp only [Option.option, Option.getD_none]; exact (Std.ExtTreeMap.getD_empty).symm
    | some acc => rfl
  rw [reqT, reqS1, solcSlotWord_sstore_ne' _ _ _ _ _ (by decide), hs]; exact h

/-- `addRequest`, from its prefix: an accepted request stores the record. -/
theorem addRequest_ok {L L1 imms : Store} {evm evm1 : EVM.State}
    (hpre : ExecBlock fork config (fr L imms) evm addPrefix (.ok (fr L1 imms) evm1))
    (hperm : evm1.executionEnv.perm = true)
    (hI : L1["input"]? = some (.bytes evm1.executionEnv.calldata))
    (hsz : evm1.executionEnv.calldata.size = 2014)
    (hC : L1.get? "count" = none) (hQ : L1.get? "queue" = none) (hQT : L1.get? "queueTail" = none)
    (hT : (reqT evm1.accountMap evm1.executionEnv).toNat < 2 ^ 64) :
    ∃ s evm', ExecFuncBody fork config (fr L imms) evm (fnBody "addRequest") (.returned s evm' none) ∧
      evm'.accountMap = reqMap evm1.accountMap evm1.executionEnv ∧ evm'.executionEnv = evm1.executionEnv := by
  obtain ⟨L', evm', hb, hacc, henv⟩ := addTail_ok (imms := imms) (fork := fork) hperm hI hsz hC hQ hQT hT
  exact ⟨_, evm', by rw [fnBody_addRequest]; exact .execBlockOK (execBlock_append hpre hb), hacc, henv⟩

/-- `addRequest`, from its prefix, in a static call: the first store halts. -/
theorem addRequest_static {L L1 imms : Store} {evm evm1 : EVM.State}
    (hpre : ExecBlock fork config (fr L imms) evm addPrefix (.ok (fr L1 imms) evm1))
    (hperm : evm1.executionEnv.perm = false) (hC : L1.get? "count" = none) :
    ExecFuncBody fork config (fr L imms) evm (fnBody "addRequest") .staticViolation := by
  rw [fnBody_addRequest]
  exact .execBlockStatic (execBlock_append hpre (addTail_static hperm hC))

end LeanXMSS.PQValidatorRegistrations
