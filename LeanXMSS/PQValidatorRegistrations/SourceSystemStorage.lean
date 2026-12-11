import LeanXMSS.PQValidatorRegistrations.SourceFallback
import LeanXMSS.PQValidatorRegistrations.SourceSystemModel

/-!
# The specification's storage: the writes, and the fields of the queue

`as_*`: a storage assignment to `excess`, `count`, `queueHead`, `queueTail` (slots 0 to 3) is one
`storageStore`.  `ev_q*`: field `j` of `queue[k]` is the word of slot `qslot k j`.
-/

open Stele ABI Ethereum Reasoning.Theory Reasoning.Reach

namespace LeanXMSS.PQValidatorRegistrations

theorem as_excess {L imms : Store} {evm : EVM.State} (hL : L.get? "excess" = none) (v : UInt256) :
    assignStorageRef? config (fr L imms) evm .storage ⟨"excess", []⟩ (.int (Int.ofNat v.toNat)) =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 0) v) := by
  apply assignStorageRef_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 0))
    (er := ⟨"excess", []⟩) (ty := .elem (.int (.uint ⟨256, by decide⟩))) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 _ _ _

theorem as_count {L imms : Store} {evm : EVM.State} (hL : L.get? "count" = none) (v : UInt256) :
    assignStorageRef? config (fr L imms) evm .storage ⟨"count", []⟩ (.int (Int.ofNat v.toNat)) =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 1) v) := by
  apply assignStorageRef_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 1))
    (er := ⟨"count", []⟩) (ty := .elem (.int (.uint ⟨256, by decide⟩))) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 _ _ _

theorem as_queueHead {L imms : Store} {evm : EVM.State} (hL : L.get? "queueHead" = none) (v : UInt256) :
    assignStorageRef? config (fr L imms) evm .storage ⟨"queueHead", []⟩ (.int (Int.ofNat v.toNat)) =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 2) v) := by
  apply assignStorageRef_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 2))
    (er := ⟨"queueHead", []⟩) (ty := .elem (.int (.uint ⟨256, by decide⟩))) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 _ _ _

theorem as_queueTail {L imms : Store} {evm : EVM.State} (hL : L.get? "queueTail" = none) (v : UInt256) :
    assignStorageRef? config (fr L imms) evm .storage ⟨"queueTail", []⟩ (.int (Int.ofNat v.toNat)) =
      .ok (fr L imms, Stele.EVM.storageStore evm evm.executionEnv.codeOwner (UInt256.ofNat 3) v) := by
  apply assignStorageRef_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 3))
    (er := ⟨"queueTail", []⟩) (ty := .elem (.int (.uint ⟨256, by decide⟩))) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 _ _ _

/-! ## The fields of the queue -/

/-- The first slot of `queue[k]`. -/
def qbase (k : Int) : UInt256 := ⟨4⟩ + UInt256.ofNat ((keyValueToWord (.int k)).toNat * 5)

theorem qty : storageTypeAt? contract.storage { base := "queue" } = some (.array (.struct "Registration"
    [("sourceAddress", .elem (.int (.uint ⟨256, by decide⟩))), ("word1", .elem (.bytes 31)),
      ("word2", .elem (.bytes 31)), ("word3", .elem (.bytes 31)), ("word4", .elem (.bytes 31))])
    18446744073709551616) := rfl

theorem ev_qaddr {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["k"]? = some (.int k)) :
    evalExpr? config (fr L imms) evm
        (.storage ⟨"queue", [.aindex (.var "k"), .field "sourceAddress"]⟩) =
      .ok (.int (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k)).toNat) := by
  apply evalExpr_storage_scalar_value (loc := uint256Loc (qbase k))
    (er := ⟨"queue", [.aindex (.int k), .field "sourceAddress"]⟩) (t := .int (.uint ⟨256, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [uint256Loc]; rfl
  · exact storageLocLoad_uint256 _ _

theorem ev_qw1 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["k"]? = some (.int k)) :
    evalExpr? config (fr L imms) evm (.storage ⟨"queue", [.aindex (.var "k"), .field "word1"]⟩) =
      .ok (.fixedBytes ⟨31, by decide⟩
        (EVM.Word.toBytesBE (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨1⟩)))) := by
  apply evalExpr_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨1⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word1"]⟩) (t := .bytes ⟨31, by decide⟩) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc]; rfl
  · exact storageLocLoad_bytes32 _ _

theorem ev_qw2 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["k"]? = some (.int k)) :
    evalExpr? config (fr L imms) evm (.storage ⟨"queue", [.aindex (.var "k"), .field "word2"]⟩) =
      .ok (.fixedBytes ⟨31, by decide⟩
        (EVM.Word.toBytesBE (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨2⟩)))) := by
  apply evalExpr_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨2⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word2"]⟩) (t := .bytes ⟨31, by decide⟩) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc]; rfl
  · exact storageLocLoad_bytes32 _ _

theorem ev_qw3 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["k"]? = some (.int k)) :
    evalExpr? config (fr L imms) evm (.storage ⟨"queue", [.aindex (.var "k"), .field "word3"]⟩) =
      .ok (.fixedBytes ⟨31, by decide⟩
        (EVM.Word.toBytesBE (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨3⟩)))) := by
  apply evalExpr_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨3⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word3"]⟩) (t := .bytes ⟨31, by decide⟩) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc]; rfl
  · exact storageLocLoad_bytes32 _ _

theorem ev_qw4 {L imms : Store} {evm : EVM.State} (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 64)
    (hL : L.get? "queue" = none) (hK : L["k"]? = some (.int k)) :
    evalExpr? config (fr L imms) evm (.storage ⟨"queue", [.aindex (.var "k"), .field "word4"]⟩) =
      .ok (.fixedBytes ⟨31, by decide⟩
        (EVM.Word.toBytesBE (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (qbase k + ⟨4⟩)))) := by
  apply evalExpr_storage_scalar_value (loc := bytes32Loc (qbase k + ⟨4⟩))
    (er := ⟨"queue", [.aindex (.int k), .field "word4"]⟩) (t := .bytes ⟨31, by decide⟩) hL
  · simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?, valueToKey?,
      arrayIndexInBounds?, pure, bind, EvalResult.bind, EvalResult.ofOption]
    rw [Std.HashMap.get?_eq_getElem?, hK]; simp only [qty]; rw [if_pos ⟨hk0, by exact_mod_cast hk⟩]
  · rfl
  · rfl
  · show (_ : Option StorageAddr) = _; simp only [bytes32Loc]; rfl
  · exact storageLocLoad_bytes32 _ _

end LeanXMSS.PQValidatorRegistrations
