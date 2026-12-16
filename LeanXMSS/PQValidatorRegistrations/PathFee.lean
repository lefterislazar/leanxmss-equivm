import LeanXMSS.PQValidatorRegistrations.TraceFee
import LeanXMSS.PQValidatorRegistrations.SourceFallback
import LeanXMSS.Verifier.TraceDigest

/-!
# The paths of the fee: the fee getter and the other sizes

The bytecode's traces (`TraceFee.lean`) and the specification's (`SourceFee.lean`,
`SourceFallback.lean`) for a caller other than `SYSTEM_ADDRESS`, joined.  `refine_*` turn the
terminals of the bytecode's traces and a run of the specification into `runtimeRefinementFor`.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

/-! ## From the terminals to the refinement -/

section
variable {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}

-- LIBRARY CANDIDATE: Stele.Refine
theorem refine_oog
    (h : X fork ((Sat256.ofUInt256 g).toNat + 1) (D_J pqValidatorRegistrationsBytecode 0)
      (initState σ σ₀ (.ofUInt256 g) A I) = .error .OutOfGass)
    (hcode : I.code = pqValidatorRegistrationsBytecode) :
    runtimeRefinementFor fork config contract σ σ₀ g A I :=
  .outOfGas (Xi_error_of_X (by rw [hcode]; exact h))

-- LIBRARY CANDIDATE: Stele.Refine
theorem refine_rev (hcode : I.code = pqValidatorRegistrationsBytecode)
    (h : RDrev fork pqValidatorRegistrationsBytecode (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I))
    (hs : steleExec fork config contract ∅ σ σ₀ g A I .reverted .rawBytes) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  rcases h with hoog | ⟨g', o, hX⟩
  · exact refine_oog hoog hcode
  · exact .execution rfl hs (by rw [Xi_revert_of_X (by rw [hcode]; exact hX)]; exact .revert rfl rfl)

-- LIBRARY CANDIDATE: Stele.Refine
theorem refine_ret (hcode : I.code = pqValidatorRegistrationsBytecode) {σ' : AccountMap} {o : ByteArray}
    (h : RDret fork pqValidatorRegistrationsBytecode (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I) σ' o)
    {st : Frame} {evm' : EVM.State}
    (hs : steleExec fork config contract ∅ σ σ₀ g A I (.returned st evm' (some [.bytes o])) .rawBytes)
    (hσ : evm'.accountMap = σ') :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  rcases h with hoog | ⟨s', hX, hacc⟩
  · exact refine_oog hoog hcode
  · exact .execution rfl hs (by
      rw [Xi_success_of_X (by rw [hcode]; exact hX)]
      exact .success rfl rfl (by rw [hacc, hσ]) (returnDataEquiv.rawBytes rfl))

end

/-! ## The returned fee -/

theorem ret_word (w : UInt256) :
    (w.toByteArray.write 0 ByteArray.empty (⟨0⟩ : UInt256).toNat 32).readWithPadding
      (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat = Model.bs (Model.be 32 w.toNat) := by
  rw [u256_zero_toNat', show (UInt256.ofNat 32).toNat = 32 from rfl]
  apply read_eq_bs _ _ _ _ (Model.be_length _ _)
  intro j hj
  rw [mb_wword, if_pos (by omega), Nat.zero_add, Nat.sub_zero, getD_be _ _ _ hj]
  unfold wbyte; rw [u8_ofNat_mod, show 32 - 1 - j = 31 - j by omega]

/-! ## The fee, on both sides -/

/-- The fee, for a caller other than `SYSTEM_ADDRESS`: the queue disabled reverts on both sides,
a loop that does not stop within the gas runs out of gas, and otherwise both sides have the same
fee `f`, the bytecode at pc 189 and the specification after `getFee`. -/
theorem fee_split {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}
    (hcode : I.code = pqValidatorRegistrationsBytecode) (hsys : I.source ≠ systemAddress)
    (K : ∀ f : UInt256,
      (∃ k C, RD fork pqValidatorRegistrationsBytecode I (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I)
        (UInt256.ofNat 189) [f] ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ k C) →
      (∃ s, ExecFuncBody fork config (fr ∅ ∅) (initState σ σ₀ (.ofUInt256 g) A I) (fnBody "getFee")
        (.returned s (initState σ σ₀ (.ofUInt256 g) A I) (some [.int (f.toNat : Int)]))) →
      runtimeRefinementFor fork config contract σ σ₀ g A I) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := Sat256.ofUInt256 g) hcode
  obtain ⟨hinh, hpre, hgen⟩ := trace_fee_start h0 hsys
  have hl0 : Stele.EVM.storageLoad (initState σ σ₀ (.ofUInt256 g) A I)
      (initState σ σ₀ (.ofUInt256 g) A I).executionEnv.codeOwner (UInt256.ofNat 0) = solcSlotWord σ I ⟨0⟩ :=
    storageLoad_initState_solcSlotWord _
  have hl1 : Stele.EVM.storageLoad (initState σ σ₀ (.ofUInt256 g) A I)
      (initState σ σ₀ (.ofUInt256 g) A I).executionEnv.codeOwner (UInt256.ofNat 1) =
        solcSlotWord σ I (UInt256.ofNat 1) :=
    storageLoad_initState_solcSlotWord _
  by_cases h1 : solcSlotWord σ I ⟨0⟩ = inhibitorW
  · exact refine_rev hcode (hinh h1)
      (steleExec_of_body (fb_feeRevert (cd := I.calldata) hsys (getFee_inh (hl0.trans h1))))
  by_cases h2 : solcSlotWord σ I ⟨0⟩ = preForkW
  · exact K _ (hpre h2) (getFee_pre (hl0.trans h2))
  obtain ⟨k, C, h140⟩ := hgen h1 h2
  by_cases hex : ∃ n, n ≤ (Sat256.ofUInt256 g).toNat ∧ (fiter (feeE σ I) n).2.1 = ⟨0⟩
  · classical
    let n := Nat.find hex
    have hn : n ≤ (Sat256.ofUInt256 g).toNat ∧ (fiter (feeE σ I) n).2.1 = ⟨0⟩ := Nat.find_spec hex
    have hmin : ∀ m < n, (fiter (feeE σ I) m).2.1 ≠ ⟨0⟩ := fun m hm hz =>
      Nat.find_min hex hm ⟨by omega, hz⟩
    have hg : (Sat256.ofUInt256 g).toNat < 2 ^ 256 := by
      rw [Sat256.ofUInt256_toNat]; exact g.val.isLt
    exact K _ (fee_exit _ (by simp) hn.2 (fee_iter _ (by simp) n k C hmin h140))
      (getFee_body hl0 hl1 h1 h2 n (by omega) hn.2 hmin)
  · exact refine_oog (fee_oog _ (by simp) (fun m hm hz => hex ⟨m, hm, hz⟩) h140) hcode

/-! ## The two paths -/

theorem ofNat_size_ne {a b : Nat} (ha : a < UInt256.size) (hb : b < UInt256.size) (h : a ≠ b) :
    UInt256.ofNat a ≠ UInt256.ofNat b := by
  intro hh; apply h
  have ht := congrArg UInt256.toNat hh
  rwa [ofNat_toNat_mod, ofNat_toNat_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht

section
variable {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}

/-- The fee getter: empty calldata from any other caller returns the fee as a word, and reverts
with a value. -/
theorem feeGetterPath (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsys : I.source ≠ systemAddress) (hempty : I.calldata.size = 0) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  refine fee_split hcode hsys (fun f ⟨k, C, h189⟩ hfee => ?_)
  have h198 := pqValidatorRegistrations_block_189_fallthrough (by simp)
    (ueq_zero_iff.mpr (by rw [hempty]; decide)) h189
  have h203 := pqValidatorRegistrations_block_198_fallthrough (by simp) (by rw [hempty]) h198
  by_cases hv : I.weiValue = UInt256.ofNat 0
  · have hret := pqValidatorRegistrations_block_208 (by simp)
      (pqValidatorRegistrations_block_203_fallthrough (by simp) hv h203)
    rw [ret_word] at hret
    obtain ⟨s, hb⟩ := fb_getter (cd := I.calldata) hsys f.val.isLt hfee hempty hv
    exact refine_ret hcode hret (steleExec_of_body hb) rfl
  · exact refine_rev hcode
      (pqValidatorRegistrations_block_1293 (by simp)
        (pqValidatorRegistrations_block_203_taken (by simp) hv h203))
      (steleExec_of_body (fb_otherRevert (cd := I.calldata) hsys hfee (by omega) (Or.inr hv)))

/-- Any other calldata size from any other caller reverts, after the fee. -/
theorem otherSizePath (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsize : I.calldata.size < UInt256.size) (hsys : I.source ≠ systemAddress)
    (hreq : I.calldata.size ≠ 2014) (hempty : I.calldata.size ≠ 0) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  refine fee_split hcode hsys (fun f ⟨k, C, h189⟩ hfee => ?_)
  have h198 := pqValidatorRegistrations_block_189_fallthrough (by simp)
    (ueq_zero_iff.mpr (ofNat_size_ne (by unfold UInt256.size; norm_num) hsize (Ne.symm hreq))) h189
  exact refine_rev hcode
    (pqValidatorRegistrations_block_1293 (by simp)
      (pqValidatorRegistrations_block_198_taken (by simp)
        (ofNat_size_ne hsize (by unfold UInt256.size; norm_num) hempty) h198))
    (steleExec_of_body (fb_otherRevert (cd := I.calldata) hsys hfee hreq (Or.inl hempty)))

end

end LeanXMSS.PQValidatorRegistrations
