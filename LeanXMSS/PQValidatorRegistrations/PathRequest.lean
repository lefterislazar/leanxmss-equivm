import LeanXMSS.PQValidatorRegistrations.PathFee
import LeanXMSS.PQValidatorRegistrations.TraceRequest
import LeanXMSS.PQValidatorRegistrations.SourceRequest

/-!
# The path of a request, joined

A request (calldata of 2014 bytes from a caller other than `SYSTEM_ADDRESS`): the fee
(`fee_split`), the bytecode's trace (`trace_request`), the specification's checks
(`addReq_pass`, `addReq_rev`) and its stores (`addTail`, `SourceReqTail.lean`).
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach LeanXMSS.Model
open pqValidatorRegistrationsBlocks

namespace LeanXMSS.PQValidatorRegistrations

variable {fork : Ethereum.Fork}

section
variable {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}

-- LIBRARY CANDIDATE: Stele.Refine
theorem refine_static (hcode : I.code = pqValidatorRegistrationsBytecode)
    (h : RDstatic fork pqValidatorRegistrationsBytecode (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I))
    (hs : steleExec fork config contract ∅ σ σ₀ g A I .staticViolation .rawBytes) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  rcases h with hoog | hX
  · exact refine_oog hoog hcode
  · exact .execution rfl hs (by rw [Xi_error_of_X (by rw [hcode]; exact hX)]; exact .staticHalt rfl rfl)

/-- The stores of a request, on the specification's side, as `SourceReqTail.lean` gives them. -/
def TailSpec (σ σ₀ : AccountMap) (A : Substate) (I : ExecutionEnv) (g : UInt256) (f : Nat) : Prop :=
  ∀ L', AddLocals (reqLocals I.calldata f) L' →
    (I.perm = true → ∃ s' evm', ExecBlock fork config (fr L' ∅) (initState σ σ₀ (.ofUInt256 g) A I) addTail
      (.ok s' evm') ∧ evm'.accountMap = reqMap σ I) ∧
    (I.perm = false →
      ExecBlock fork config (fr L' ∅) (initState σ σ₀ (.ofUInt256 g) A I) addTail .staticViolation)

theorem tailSpec (hwf : storageWF σ I) (hreq : I.calldata.size = 2014) (f : Nat) : TailSpec (fork := fork) σ σ₀ A I g f := by
  intro L' hL'
  have hn : ∀ x, x ≠ "leaf" → x ≠ "digest" → x ≠ "message" → x ≠ "accepted" → x ≠ "input" → x ≠ "fee" →
      L'.get? x = none := by
    intro x h1 h2 h3 h4 h5 h6
    rw [Std.HashMap.get?_eq_getElem?, hL' x h1 h2 h3 h4]
    simp [Ne.symm h5, Ne.symm h6]
  have hC := hn "count" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨fun hp => ?_, fun hp => addTail_static hp hC⟩
  have he1 : (initState σ σ₀ (.ofUInt256 g) A I).accountMap = σ := rfl
  have he2 : (initState σ σ₀ (.ofUInt256 g) A I).executionEnv = I := rfl
  have hin : L'["input"]? = some (.bytes (initState σ σ₀ (.ofUInt256 g) A I).executionEnv.calldata) := by
    rw [hL' "input" (by decide) (by decide) (by decide) (by decide), he2]; simp
  obtain ⟨L'', evm', hb, hσ, -⟩ := addTail_ok (fork := fork) (imms := ∅) hp hin (by rw [he2]; exact hreq) hC
    (hn "queue" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hn "queueTail" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by rw [he1, he2]; exact reqT_lt_of_slotWord hwf.2)
  rw [he1, he2] at hσ
  exact ⟨_, _, hb, hσ⟩

theorem requestPath_of_tail (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsys : I.source ≠ systemAddress) (hreq : I.calldata.size = 2014)
    (htail : ∀ f, TailSpec (fork := fork) σ σ₀ A I g f) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  refine fee_split hcode hsys (fun f ⟨k, C, h189⟩ ⟨s, hfee⟩ => ?_)
  obtain ⟨hlow, hok⟩ := trace_request hreq h189
  have hC : I.calldata.toList.length = 2014 := by
    rw [Reasoning.Theory.byteArray_toList_eq]; simpa using hreq
  have hI : (reqLocals I.calldata f.toNat)["input"]? = some (.bytes (bs I.calldata.toList)) := by
    rw [bs_toList_self]; lk
  have hF : (reqLocals I.calldata f.toNat)["fee"]? = some (.int (f.toNat : Int)) := by lk
  have hwv : (initState σ σ₀ (.ofUInt256 g) A I).executionEnv.weiValue.toNat = I.weiValue.toNat := rfl
  have hspec : ∀ {r}, ExecFuncBody fork config (fr (fbLocals I.calldata) ∅) (initState σ σ₀ (.ofUInt256 g) A I)
      fbBody r → steleExec fork config contract ∅ σ σ₀ g A I r .rawBytes := steleExec_of_body
  have hrev : ¬ (f.toNat ≤ I.weiValue.toNat ∧ leSum (sl (sl I.calldata.toList 120 2014) 0 4) 4 % 2 ^ 32 = 0 ∧
      accepts (vInput I.calldata.toList) = true) →
      RDrev fork pqValidatorRegistrationsBytecode (.ofUInt256 g) (initState σ σ₀ (.ofUInt256 g) A I) →
      runtimeRefinementFor fork config contract σ σ₀ g A I := fun hbad hR =>
    refine_rev hcode hR (hspec (fb_reqRev hsys hfee hreq (.execBlockRevert (addReq_rev hC hI hF hbad))))
  by_cases hlt : I.weiValue.toNat < f.toNat
  · exact hrev (fun h => absurd h.1 (by omega)) (hlow (by rw [ult_one hlt]; decide))
  obtain ⟨hleafE, hlz⟩ := hok (ult_zero (by omega))
  by_cases hl : leafZero I.calldata
  swap
  · exact hrev (fun h => hl ((leaf_spec _).mp h.2.1)) (hleafE hl)
  obtain ⟨hrej, hacc⟩ := hlz hl
  cases ha : accepts (vInput I.calldata.toList)
  · exact hrev (fun h => by rw [ha] at h; exact Bool.false_ne_true h.2.2) (hrej ha)
  obtain ⟨hret, hst⟩ := hacc ha
  have hleaf := (leaf_spec I.calldata).mpr hl
  have ht := htail f.toNat _ (addStore_locals _ I.calldata.toList)
  cases hp : I.perm
  · exact refine_static hcode (hst hp) (hspec (fb_reqStatic hsys hfee hreq (.execBlockStatic
      (addReq_pass hC hI hF (by omega) hleaf ha (ht.2 hp)))))
  · obtain ⟨s', evm', hb, hσ⟩ := ht.1 hp
    obtain ⟨s'', hfb⟩ := fb_reqOk hsys hfee hreq (.execBlockOK (addReq_pass hC hI hF (by omega) hleaf ha hb))
    exact refine_ret hcode (hret hp) (hspec hfb) hσ

/-- A request from a caller other than `SYSTEM_ADDRESS`. -/
theorem requestPath (hwf : storageWF σ I) (hcode : I.code = pqValidatorRegistrationsBytecode)
    (hsys : I.source ≠ systemAddress) (hreq : I.calldata.size = 2014) :
    runtimeRefinementFor fork config contract σ σ₀ g A I :=
  requestPath_of_tail hcode hsys hreq (tailSpec hwf hreq)

end

end LeanXMSS.PQValidatorRegistrations
