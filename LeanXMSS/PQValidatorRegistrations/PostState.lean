import LeanXMSS.Deployment
import LeanXMSS.PQValidatorRegistrations.Constructor
import LeanXMSS.PQValidatorRegistrations.PathRequest
import LeanXMSS.PQValidatorRegistrations.PathSystem

/-!
# The queue indices after a call, and after deployment

`storageWF` (`queueHead ≤ queueTail < 2^64`) is the precondition of the refinement. This file
shows what a successful call leaves: on every path, `queueHead ≤ queueTail ≤ tail₀ + 1`
(`QueueAfter`). So `queueHead ≤ queueTail ≤ 2^64` always holds after a call
(`pqValidatorRegistrationsQueueOrdered`), and `storageWF` holds again unless the call was a request at a tail of
`2^64 - 1` (`pqValidatorRegistrationsStorageWF`), the one case `HANDOFF.md` section 6 describes.

The statements are about the bytecode (`Ξ`), from its traces: the system call
(`trace_sys`, `sySysMap`), a request (`trace_request`, `reqMap`), the fee getter (the storage
is unchanged) and every revert, static halt or run out of gas (no post-state). The refinement
gives the same account map to the specification whenever the bytecode succeeds.

`pqValidatorRegistrationsDeployed` is where the induction starts: after a successful deployment, the
new account has the runtime code and `storageWF` holds.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

/-- `P` holds of the account map of every successful run. -/
def PostAll (fork : Ethereum.Fork) (P : AccountMap → Prop) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate)
    (I : ExecutionEnv) : Prop :=
  ∀ σ' g' A' o, Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o) → P σ'

section
variable {P : AccountMap → Prop} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}

-- LIBRARY CANDIDATE
theorem post_oog (hcode : I.code = pqValidatorRegistrationsBytecode)
    (h : X fork ((Sat256.ofUInt256 g).toNat + 1) (D_J pqValidatorRegistrationsBytecode 0)
      (initState σ σ₀ (.ofUInt256 g) A I) = .error .OutOfGass) :
    PostAll fork P σ σ₀ g A I := by
  intro σ' g' A' o hΞ
  rw [Xi_error_of_X (by rw [hcode]; exact h)] at hΞ; cases hΞ

-- LIBRARY CANDIDATE
theorem post_rev (hcode : I.code = pqValidatorRegistrationsBytecode)
    (h : RDrev fork pqValidatorRegistrationsBytecode (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I)) :
    PostAll fork P σ σ₀ g A I := by
  rcases h with hoog | ⟨g'', o', hX⟩
  · exact post_oog hcode hoog
  · intro σ' g' A' o hΞ
    rw [Xi_revert_of_X (by rw [hcode]; exact hX)] at hΞ; cases hΞ

-- LIBRARY CANDIDATE
theorem post_static (hcode : I.code = pqValidatorRegistrationsBytecode)
    (h : RDstatic fork pqValidatorRegistrationsBytecode (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I)) :
    PostAll fork P σ σ₀ g A I := by
  rcases h with hoog | hX
  · exact post_oog hcode hoog
  · intro σ' g' A' o hΞ
    rw [Xi_error_of_X (by rw [hcode]; exact hX)] at hΞ; cases hΞ

-- LIBRARY CANDIDATE
theorem post_ret (hcode : I.code = pqValidatorRegistrationsBytecode) {M : AccountMap} {out : ByteArray}
    (h : RDret fork pqValidatorRegistrationsBytecode (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I) M out)
    (hP : P M) : PostAll fork P σ σ₀ g A I := by
  rcases h with hoog | ⟨s', hX, hM⟩
  · exact post_oog hcode hoog
  · intro σ' g' A' o hΞ
    rw [Xi_success_of_X (by rw [hcode]; exact hX)] at hΞ
    simp only [Except.ok.injEq, ExecutionResult.success.injEq, Prod.mk.injEq] at hΞ
    rw [← hΞ.1.1, hM]; exact hP

end

/-! ## The queue indices after a call -/

/-- After a call from storage with tail `t`: `head ≤ tail` and the tail is at most `t + 1`. -/
def QueueAfter (σ : AccountMap) (I : ExecutionEnv) (M : AccountMap) : Prop :=
  (slotWord M I 2).toNat ≤ (slotWord M I 3).toNat ∧ (slotWord M I 3).toNat ≤ (slotWord σ I 3).toNat + 1

theorem slotWord_solc (M : AccountMap) (I : ExecutionEnv) (n : Nat) :
    slotWord M I n = solcSlotWord M I (UInt256.ofNat n) := by
  unfold slotWord solcSlotWord
  cases M.get? I.codeOwner with
  | none => simp only [Option.option, Option.getD_none]; exact Std.ExtTreeMap.getD_empty
  | some acc => rfl

-- LIBRARY CANDIDATE
theorem sstore_none {σ : AccountMap} {a : AccountAddress} (h : σ.get? a = none) (s v : UInt256) :
    sstoreAccountMap a σ s v = σ := by
  unfold sstoreAccountMap; rw [h]; rfl

-- LIBRARY CANDIDATE
theorem sstore_pres {σ : AccountMap} {a : AccountAddress} {s v : UInt256}
    (h : ∃ acc, σ.get? a = some acc) : ∃ acc, (sstoreAccountMap a σ s v).get? a = some acc :=
  let ⟨_, h⟩ := h; sstoreAccountMap_get?_owner_some_of_some _ _ _ _ h

-- LIBRARY CANDIDATE
theorem sstore_same {σ : AccountMap} {I : ExecutionEnv} {s v : UInt256}
    (h : ∃ acc, σ.get? I.codeOwner = some acc) : solcSlotWord (sstoreAccountMap I.codeOwner σ s v) I s = v :=
  let ⟨_, h⟩ := h; solcSlotWord_sstore_present σ I h s v

theorem ne_of_toNat_ne {a b : UInt256} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (e ▸ rfl)

theorem one_add_toNat (y : UInt256) (h : y.toNat < 2 ^ 255) : (UInt256.ofNat 1 + y).toNat = 1 + y.toNat :=
  uadd_lit_toNat 1 y (by omega)

theorem ofNat_small_toNat (n : Nat) (h : n < 2 ^ 64) : (UInt256.ofNat n).toNat = n := by
  rw [ofNat_toNat_mod, Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]

theorem queueAfter_self {σ : AccountMap} {I : ExecutionEnv} (hwf : storageWF σ I) : QueueAfter σ I σ :=
  ⟨hwf.1, by omega⟩

theorem queueAfter_req {σ : AccountMap} {I : ExecutionEnv} (hwf : storageWF σ I) :
    QueueAfter σ I (reqMap σ I) := by
  cases hacc : σ.get? I.codeOwner with
  | none =>
    simp only [reqMap, reqS1, sstore_none hacc]; exact queueAfter_self hwf
  | some acc =>
  have h0 : ∃ a, σ.get? I.codeOwner = some a := ⟨acc, hacc⟩
  have hT : reqT σ I = slotWord σ I 3 := by
    rw [reqT, reqS1, solcSlotWord_sstore_ne' _ _ _ _ _ (by decide), slotWord_solc]
  have ht := hwf.2
  have hm : (UInt256.mul (UInt256.ofNat 5) (reqT σ I)).toNat = 5 * (slotWord σ I 3).toNat := by
    rw [hT]; show (UInt256.ofNat 5 * slotWord σ I 3).toNat = _
    rw [umul_toNat _ _ (by rw [ofNat_small_toNat 5 (by decide)]; unfold UInt256.size; omega),
      ofNat_small_toNat 5 (by decide)]
  have hB : (reqB σ I).toNat = 4 + 5 * (slotWord σ I 3).toNat := by
    rw [reqB, uadd_lit_toNat 4 _ (by omega), hm]
  have h1 := one_add_toNat (reqB σ I) (by omega)
  have h2 := one_add_toNat (UInt256.ofNat 1 + reqB σ I) (by omega)
  have h3 := one_add_toNat (UInt256.ofNat 1 + (UInt256.ofNat 1 + reqB σ I)) (by omega)
  have h4 := one_add_toNat (UInt256.ofNat 1 + (UInt256.ofNat 1 + (UInt256.ofNat 1 + reqB σ I))) (by omega)
  have n2 : ∀ x : UInt256, 4 ≤ x.toNat → UInt256.ofNat 2 ≠ x := fun x hx =>
    ne_of_toNat_ne (by rw [ofNat_small_toNat 2 (by decide)]; omega)
  have hT1 : (UInt256.ofNat 1 + reqT σ I).toNat = 1 + (slotWord σ I 3).toNat := by
    rw [hT]; exact one_add_toNat _ (by omega)
  refine ⟨?_, ?_⟩ <;> rw [slotWord_solc, slotWord_solc (n := 3)] <;> unfold reqMap
  · rw [solcSlotWord_sstore_ne' _ _ _ _ _ (by decide),
      solcSlotWord_sstore_ne' _ _ _ _ _ (n2 _ (by omega)), solcSlotWord_sstore_ne' _ _ _ _ _ (n2 _ (by omega)),
      solcSlotWord_sstore_ne' _ _ _ _ _ (n2 _ (by omega)), solcSlotWord_sstore_ne' _ _ _ _ _ (n2 _ (by omega)),
      solcSlotWord_sstore_ne' _ _ _ _ _ (n2 _ (by omega)), solcSlotWord_sstore_ne' _ _ _ _ _ (by decide),
      sstore_same (sstore_pres (sstore_pres (sstore_pres (sstore_pres (sstore_pres (sstore_pres h0)))))),
      hT1, ← slotWord_solc]
    have := hwf.1; omega
  · rw [sstore_same (sstore_pres (sstore_pres (sstore_pres (sstore_pres (sstore_pres (sstore_pres h0)))))),
      hT1, ← slotWord_solc]
    omega

theorem queueAfter_sys {σ : AccountMap} {I : ExecutionEnv} (hwf : storageWF σ I) :
    QueueAfter σ I (sySysMap σ I) := by
  cases hacc : σ.get? I.codeOwner with
  | none =>
    unfold sySysMap syMap2
    split_ifs <;> (repeat rw [sstore_none hacc]) <;> exact queueAfter_self hwf
  | some acc =>
  have h0 : ∃ a, σ.get? I.codeOwner = some a := ⟨acc, hacc⟩
  have hh : syHead σ I = slotWord σ I 2 := (slotWord_solc _ _ _).symm
  have htl : syTail σ I = slotWord σ I 3 := (slotWord_solc _ _ _).symm
  have hle := hwf.1
  have ht := hwf.2
  have hN : (syN σ I).toNat ≤ (slotWord σ I 3).toNat - (slotWord σ I 2).toNat := by
    unfold syN
    split_ifs with hc
    · rw [htl, hh, usub_toNat hle]
    · have hk := ugt_eq_zero_to_le (not_not.mp hc)
      rw [htl, hh, usub_toNat hle, ofNat_small_toNat 1024 (by decide)] at hk
      rw [ofNat_small_toNat 1024 (by decide)]; exact hk
  have hs : (syHead σ I + syN σ I).toNat = (slotWord σ I 2).toNat + (syN σ I).toNat := by
    rw [uadd_toNat, hh, Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]
  have hW : ∀ n, n = 2 ∨ n = 3 →
      solcSlotWord (sySysMap σ I) I (UInt256.ofNat n) = solcSlotWord (syMap2 σ I) I (UInt256.ofNat n) := by
    rintro n (rfl | rfl) <;> unfold sySysMap <;>
      rw [solcSlotWord_sstore_ne' _ _ _ _ _ (by decide), solcSlotWord_sstore_ne' _ _ _ _ _ (by decide)]
  unfold QueueAfter
  rw [slotWord_solc, slotWord_solc (n := 3), hW 2 (.inl rfl), hW 3 (.inr rfl)]
  unfold syMap2; split_ifs
  · rw [sstore_same (sstore_pres h0), solcSlotWord_sstore_ne' _ _ _ _ _ (by decide), sstore_same h0]
    simp
  · rw [sstore_same h0, solcSlotWord_sstore_ne' _ _ _ _ _ (by decide), ← slotWord_solc, hs]
    omega

/-! ## The paths, on the bytecode's side -/

section
variable {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256} {P : AccountMap → Prop}

/-- `fee_split`, the bytecode's half only. -/
theorem post_fee (hcode : I.code = pqValidatorRegistrationsBytecode) (hsys : I.source ≠ systemAddress)
    (K : ∀ f : UInt256,
      (∃ k C, RD fork pqValidatorRegistrationsBytecode I (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I)
        (UInt256.ofNat 189) [f] ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ k C) →
      PostAll fork P σ σ₀ g A I) :
    PostAll fork P σ σ₀ g A I := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := Sat256.ofUInt256 g) hcode
  obtain ⟨hinh, hpre, hgen⟩ := trace_fee_start h0 hsys
  by_cases h1 : solcSlotWord σ I ⟨0⟩ = inhibitorW
  · exact post_rev hcode (hinh h1)
  by_cases h2 : solcSlotWord σ I ⟨0⟩ = preForkW
  · exact K _ (hpre h2)
  obtain ⟨k, C, h140⟩ := hgen h1 h2
  by_cases hex : ∃ n, n ≤ (Sat256.ofUInt256 g).toNat ∧ (fiter (feeE σ I) n).2.1 = ⟨0⟩
  · obtain ⟨n, -, hz⟩ := hex
    classical
    let m := Nat.find (⟨n, hz⟩ : ∃ n, (fiter (feeE σ I) n).2.1 = ⟨0⟩)
    exact K _ (fee_exit _ (by simp) (Nat.find_spec (⟨n, hz⟩ : ∃ n, (fiter (feeE σ I) n).2.1 = ⟨0⟩))
      (fee_iter _ (by simp) m k C (fun j hj => Nat.find_min _ hj) h140))
  · exact post_oog hcode (fee_oog _ (by simp) (fun m hm hz => hex ⟨m, hm, hz⟩) h140)

/-- Every successful call from storage with `storageWF` leaves `head ≤ tail ≤ tail₀ + 1`. -/
theorem queueAfter (hwf : storageWF σ I) (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsize : I.calldata.size < UInt256.size) : PostAll fork (QueueAfter σ I) σ σ₀ g A I := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := Sat256.ofUInt256 g) hcode
  by_cases hsys : I.source = systemAddress
  · obtain ⟨ht, hf⟩ := trace_sys h0 hsys
    cases hp : I.perm
    · exact post_static hcode (hf hp)
    · exact post_ret hcode (ht hp) (queueAfter_sys hwf)
  refine post_fee hcode hsys (fun f ⟨k, C, h189⟩ => ?_)
  by_cases hreq : I.calldata.size = 2014
  · obtain ⟨hlow, hok⟩ := trace_request hreq h189
    by_cases hlt : UInt256.lt I.weiValue f = UInt256.ofNat 0
    swap
    · exact post_rev hcode (hlow hlt)
    obtain ⟨hleafE, hlz⟩ := hok hlt
    by_cases hl : leafZero I.calldata
    swap
    · exact post_rev hcode (hleafE hl)
    obtain ⟨hrej, hacc⟩ := hlz hl
    cases ha : Model.accepts (vInput I.calldata.toList)
    · exact post_rev hcode (hrej ha)
    obtain ⟨hret, hst⟩ := hacc ha
    cases hp : I.perm
    · exact post_static hcode (hst hp)
    · exact post_ret hcode (hret hp) (queueAfter_req hwf)
  have h198 := pqValidatorRegistrations_block_189_fallthrough (by simp)
    (ueq_zero_iff.mpr (ofNat_size_ne (by unfold UInt256.size; norm_num) hsize (Ne.symm hreq))) h189
  by_cases hempty : I.calldata.size = 0
  · have h203 := pqValidatorRegistrations_block_198_fallthrough (by simp) (by rw [hempty]) h198
    by_cases hv : I.weiValue = UInt256.ofNat 0
    · have hret := pqValidatorRegistrations_block_208 (by simp)
        (pqValidatorRegistrations_block_203_fallthrough (by simp) hv h203)
      exact post_ret hcode hret (queueAfter_self hwf)
    · exact post_rev hcode (pqValidatorRegistrations_block_1293 (by simp)
        (pqValidatorRegistrations_block_203_taken (by simp) hv h203))
  · exact post_rev hcode (pqValidatorRegistrations_block_1293 (by simp)
      (pqValidatorRegistrations_block_198_taken (by simp)
        (ofNat_size_ne hsize (by unfold UInt256.size; norm_num) hempty) h198))

end

/-- After any successful call from storage with `storageWF`, `queueHead ≤ queueTail ≤ 2^64`. -/
theorem pqValidatorRegistrationsQueueOrdered {σ σ₀ σ' : AccountMap} {A A' : Substate} {I : ExecutionEnv}
    {g g' : UInt256} {o : ByteArray}
    (hwf : storageWF σ I) (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o)) :
    (slotWord σ' I 2).toNat ≤ (slotWord σ' I 3).toNat ∧ (slotWord σ' I 3).toNat ≤ 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := queueAfter hwf hcode hsize σ' g' A' o hΞ
  exact ⟨h1, by have := hwf.2; omega⟩

/-- `storageWF` holds after every successful call, unless the tail was `2^64 - 1`. -/
theorem pqValidatorRegistrationsStorageWF {σ σ₀ σ' : AccountMap} {A A' : Substate} {I : ExecutionEnv}
    {g g' : UInt256} {o : ByteArray}
    (hwf : storageWF σ I) (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsize : I.calldata.size < UInt256.size) (htail : (slotWord σ I 3).toNat ≠ 2 ^ 64 - 1)
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o)) :
    storageWF σ' I := by
  obtain ⟨h1, h2⟩ := queueAfter hwf hcode hsize σ' g' A' o hΞ
  exact ⟨h1, by have := hwf.2; omega⟩

/-! ## After deployment -/

/-- A successful run of the creation code stores `EXCESS_PRE_FORK` at slot 0, changes nothing
else, and returns the runtime code. -/
theorem ctor_post {σ σ₀ σ' : AccountMap} {A A' : Substate} {I : ExecutionEnv} {g g' : UInt256}
    {o : ByteArray} (hcode : I.code = pqValidatorRegistrationsCreationBytecode) (hperm : I.perm = true)
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o)) :
    σ' = sstoreAccountMap I.codeOwner σ ⟨0⟩ preForkWord ∧ o = pqValidatorRegistrationsBytecode := by
  have hinit : RD fork (pqValidatorRegistrationsCreationBytecode ++ ByteArray.empty) I
      (Sat256.ofUInt256 g) (initState σ σ₀ (Sat256.ofUInt256 g) A I) (UInt256.ofNat 0) []
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 := by
    simpa only [ByteArray.append_empty] using RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀)
      (A := A) (g := Sat256.ofUInt256 g) hcode
  have hret := pqValidatorRegistrationsCreationBlocks.pqValidatorRegistrationsCreation_block_0
    (by simp) hperm hinit
  rw [ctor_output, ByteArray.append_empty] at hret
  rcases hret with hoog | ⟨s', hX, hM⟩
  · rw [Xi_error_of_X (by rw [hcode]; exact hoog)] at hΞ; cases hΞ
  · rw [Xi_success_of_X (by rw [hcode]; exact hX)] at hΞ
    simp only [Except.ok.injEq, ExecutionResult.success.injEq, Prod.mk.injEq] at hΞ
    exact ⟨hΞ.1.1.symm.trans hM, hΞ.2.symm⟩

/-- After a successful deployment at `a`, the account `a` has the runtime code, and `storageWF`
holds of its storage: both queue indices are 0.  We assume that the storage is empty before the
constructor runs, as `Lambda` has it (`lambda_success`). -/
theorem pqValidatorRegistrationsDeployed {σ σ₀ σ' : AccountMap} {A A' : Substate}
    {s o a : AccountAddress} {g p v g' : UInt256} {out : ByteArray} {e : Fin 1025}
    {ζ : Option ByteArray} {H : BlockHeader} {bv : List ByteArray} {bs : ProcessedBlocks}
    (hΛ : Lambda fork σ σ₀ A s o g p v pqValidatorRegistrationsCreationBytecode e ζ H bv bs true =
      (a, σ', g', A', true, out)) :
    (σ'.getD a default).code = pqValidatorRegistrationsBytecode ∧
      ∀ I : ExecutionEnv, I.codeOwner = a → storageWF σ' I := by
  obtain ⟨σ₁, σ₂, A₁, A₂, g₂, J, r, hcode, rfl, hperm, hempty, hΞ, rfl⟩ := lambda_success hΛ
  obtain ⟨rfl, rfl⟩ := ctor_post hcode hperm hΞ
  refine ⟨by rw [Std.ExtTreeMap.getD_insert_self], fun I hI => ?_⟩
  have hget : ∀ M : AccountMap, (M.get? J.codeOwner).getD default = M.getD J.codeOwner default :=
    fun M => by rw [Std.ExtTreeMap.getD_eq_getD_getElem?]; rfl
  -- The queue indices are those of the storage before the constructor ran, which is empty.
  have hslot : ∀ n, UInt256.ofNat n ≠ ⟨0⟩ →
      slotWord ((sstoreAccountMap J.codeOwner σ₁ ⟨0⟩ preForkWord).insert J.codeOwner
        { (sstoreAccountMap J.codeOwner σ₁ ⟨0⟩ preForkWord).getD J.codeOwner default with
          code := pqValidatorRegistrationsBytecode }) I n = UInt256.ofNat 0 := by
    intro n hn
    have h1 := solcSlotWord_sstore_ne' σ₁ J (UInt256.ofNat n) ⟨0⟩ preForkWord hn
    rw [← slotWord_solc, ← slotWord_solc] at h1
    have h2 : slotWord σ₁ J n = UInt256.ofNat 0 := by
      unfold slotWord
      rw [hget, hempty]; exact Std.ExtTreeMap.getD_empty
    rw [← h2, ← h1]
    unfold slotWord
    rw [hI, hget, hget, Std.ExtTreeMap.getD_insert_self]
  unfold storageWF
  rw [hslot 2 (by decide), hslot 3 (by decide)]
  decide

end LeanXMSS.PQValidatorRegistrations
