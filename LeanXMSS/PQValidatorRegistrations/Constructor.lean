import LeanXMSS.PQValidatorRegistrations.Common
import LeanXMSS.PQValidatorRegistrations.CreationBytecode
import LeanXMSS.PQValidatorRegistrations.CreationBlocks_001
import LeanXMSS.Verifier.TraceMem

/-!
# PQValidatorRegistrations constructor correctness

Creation-code equivalence: the constructor's EVM trace (argument decode, stores, runtime-code
return) against the Stele constructor body, composed from the creation summaries.

The constructor has no parameters and one statement, `excess = EXCESS_PRE_FORK`.  The creation
code is one block (pc 0): `SSTORE(0, 2^256 - 2)`, then `CODECOPY` of the 1297 bytes at offset 45
and `RETURN` of them.  Those bytes are the runtime code (`ctor_runtime_bytes`, compared as lists).
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanXMSS.PQValidatorRegistrations

/-! ## The returned code -/

-- LIBRARY CANDIDATE: Reasoning.Initcode
/-- `CODECOPY` of the `n` bytes at `s` into empty memory, then `RETURN` of them, returns any `r`
that is the code from `s` on. -/
theorem write_read_tail (c r : ByteArray) (s n : Nat) (hs : s + n ≤ c.size) (hr : r.size = n)
    (hd : c.data.toList.drop s = r.data.toList) :
    (c.write s ByteArray.empty 0 n).readWithPadding 0 n = r := by
  apply byteArray_ext_mb (by rw [readWithPadding_size, hr])
  intro j hj
  rw [readWithPadding_size] at hj
  rw [mb_readWithPadding, if_pos hj, mb_write _ _ _ _ _ _ hs, if_pos ⟨by omega, by omega⟩,
    mb_eq_getD, mb_eq_getD, byteArray_toList_eq, byteArray_toList_eq, ← hd]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2; omega

/-- The creation code from offset 45 on is the runtime code. -/
theorem ctor_runtime_bytes :
    CreationBytecode.bytes.drop 45 = pqValidatorRegistrationsBytecode.data.toList := by
  decide +kernel

/-- The data the creation code returns, as block 0 gives it. -/
theorem ctor_output :
    ((pqValidatorRegistrationsCreationBytecode ++ ByteArray.empty).write (UInt256.ofNat 45).toNat
      ByteArray.empty (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1297).toNat).readWithPadding
      (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1297).toNat = pqValidatorRegistrationsBytecode := by
  rw [ByteArray.append_empty]
  exact write_read_tail _ _ 45 1297 (by decide +kernel) (by decide +kernel) ctor_runtime_bytes

/-! ## The constructor body -/

/-- `EXCESS_PRE_FORK`, the word the constructor stores. -/
abbrev preForkWord : UInt256 :=
  UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934

theorem ctor_params : contract.ctor.params = [] := rfl

theorem ctor_body_eq : contract.ctor.body =
    [.assign .storage ⟨"excess", []⟩ (.const "EXCESS_PRE_FORK")] := rfl

theorem ctor_rhs (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅, immutables := ∅ } evm
      (.const "EXCESS_PRE_FORK") = .ok (.int (Int.ofNat preForkWord.toNat)) := by
  have h : constantValue? contract "EXCESS_PRE_FORK" = .ok (.int (2 ^ 256 - 2)) := rfl
  rw [evalExpr?, h]; rfl

theorem ctor_assign (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅, immutables := ∅ } evm .storage
      ⟨"excess", []⟩ (.int (Int.ofNat preForkWord.toNat)) =
      .ok ({ contract := contract, locals := ∅, immutables := ∅ },
        Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ preForkWord) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (loc := uint256Loc ⟨0⟩)
    (er := ⟨"excess", []⟩) (ty := .elem (.int (.uint ⟨256, by decide⟩))) (by simp)
  · simp only [evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  · rfl
  · rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact storageLocStore_uint256 evm ⟨0⟩ preForkWord

/-- The constructor body stores `EXCESS_PRE_FORK` at slot 0 and returns. -/
theorem ctor_body (evm : EVM.State) (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm ∅ contract.ctor.body
      (.returned { contract := contract, locals := ∅, immutables := ∅ }
        (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ preForkWord) none) := by
  rw [ctor_body_eq]
  exact ExecFuncBody.execBlockOK
    (ExecBlock.consNormal (ExecStmt.assign (Or.inr hperm) (ctor_rhs evm) (ctor_assign evm))
      ExecBlock.nil)

/-! ## The refinement -/

theorem pqValidatorRegistrationsConstructorCorrect :
    typedConstructorRefinement config pqValidatorRegistrationsCreationBytecode contract (fun _ => pqValidatorRegistrationsBytecode) := by
  intro fork _hfork σ σ₀ g A I args deployed hdeploy hcode _hcalldata hperm
  have hself : config.selfDeployment = genSolidityConstructorDeployment contract.ctor.params := rfl
  have hlen := emptyCtorDeployment_args_length hself ctor_params hdeploy
  rw [emptyCtorDeployment_eq_initcode hself ctor_params hdeploy] at hcode
  rw [ctor_params] at hlen
  obtain rfl : args = [] := List.eq_nil_of_length_eq_zero hlen
  have hinit := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A)
    (g := Sat256.ofUInt256 g) hcode
  have hinit' : RD fork (pqValidatorRegistrationsCreationBytecode ++ ByteArray.empty) I
      (Sat256.ofUInt256 g) (initState σ σ₀ (Sat256.ofUInt256 g) A I) (UInt256.ofNat 0) []
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 := by
    simpa only [ByteArray.append_empty] using hinit
  have hret := pqValidatorRegistrationsCreationBlocks.pqValidatorRegistrationsCreation_block_0
    (by simp) hperm hinit'
  rw [ctor_output, ByteArray.append_empty] at hret
  exact hret.constructorRefinementEmptyParams hcode ctor_params
    (ctor_body (initState σ σ₀ (Sat256.ofUInt256 g) A I) hperm)
    (storageStore_accountMap (initState σ σ₀ (Sat256.ofUInt256 g) A I) I.codeOwner ⟨0⟩
      preForkWord).symm

end LeanXMSS.PQValidatorRegistrations
