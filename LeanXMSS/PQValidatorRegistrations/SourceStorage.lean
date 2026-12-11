import LeanXMSS.PQValidatorRegistrations.SourceBasic
import Reasoning.Storage

/-!
# The specification's storage, in solc's layout

`excess`, `count`, `queueHead`, `queueTail` are the words of slots 0 to 3; field `j` of
`queue[k]` is the word of slot `qslot k j`, `4 + 5 k + j` (`solidityStorage!`, `Spec.lean`).
Reads go through `evalExpr_storage_scalar_value`, as in the Comet proofs.
-/

open Stele ABI Ethereum Reasoning.Theory

namespace LeanXMSS.PQValidatorRegistrations

/-! ## The scalars -/

theorem ev_excess {L imms : Store} {evm : EVM.State} (hL : L.get? "excess" = none) :
    evalExpr? config (fr L imms) evm (.storage ⟨"excess", []⟩) =
      .ok (.int (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 0)).toNat) := by
  apply evalExpr_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 0))
    (er := ⟨"excess", []⟩) (t := .int (.uint ⟨256, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact storageLocLoad_uint256 _ _

theorem ev_count {L imms : Store} {evm : EVM.State} (hL : L.get? "count" = none) :
    evalExpr? config (fr L imms) evm (.storage ⟨"count", []⟩) =
      .ok (.int (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 1)).toNat) := by
  apply evalExpr_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 1))
    (er := ⟨"count", []⟩) (t := .int (.uint ⟨256, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact storageLocLoad_uint256 _ _

theorem ev_queueHead {L imms : Store} {evm : EVM.State} (hL : L.get? "queueHead" = none) :
    evalExpr? config (fr L imms) evm (.storage ⟨"queueHead", []⟩) =
      .ok (.int (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 2)).toNat) := by
  apply evalExpr_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 2))
    (er := ⟨"queueHead", []⟩) (t := .int (.uint ⟨256, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact storageLocLoad_uint256 _ _

theorem ev_queueTail {L imms : Store} {evm : EVM.State} (hL : L.get? "queueTail" = none) :
    evalExpr? config (fr L imms) evm (.storage ⟨"queueTail", []⟩) =
      .ok (.int (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (UInt256.ofNat 3)).toNat) := by
  apply evalExpr_storage_scalar_value (loc := uint256Loc (UInt256.ofNat 3))
    (er := ⟨"queueTail", []⟩) (t := .int (.uint ⟨256, by decide⟩)) hL
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · rfl
  · exact storageLocLoad_uint256 _ _

end LeanXMSS.PQValidatorRegistrations
