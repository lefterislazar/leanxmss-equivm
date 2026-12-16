import LeanXMSS.Verifier.TracePath

/-!
# The bytecode follows the model

`leanXmssVerifierBytecode_model`: run on any state, with any gas, the bytecode

* runs out of gas, or
* returns the word `1` and leaves the accounts as they were, when `Model.verifies` holds of
  the calldata, or
* reverts, when it does not.

The statement is about the EVM (`Ξ`) and the model alone, and this file does not import the
specification.  The proof is the composition of the traces of `Trace*.lean` over the block
summaries of `RuntimeBlocks_*.lean`.

pc ranges (`LeanXmssVerifier.report.md`): the size check `0..8`, the digest `9..122`, the
codeword check `123..209`, the buffers of the chain steps `210..260`, the 18 passes of 4 chains
`261..594`, the leaf `595..603`, the path `604..677`, the root check `678..689`, `RETURN` of the
word `1` at `690..697`, `REVERT` at `698..701`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanXMSS

set_option maxRecDepth 2000000

/-- The traces, joined: the run from the first instruction ends in `RETURN` of `Model.one` or in
`REVERT`, as `Model.verifies` says. -/
theorem leanXmssVerifierBytecode_trace {σ σ₀ A I} (g : Sat256)
    (hcode : I.code = leanXmssVerifierBytecode) (hsize : I.calldata.size < UInt256.size) :
    if Model.verifies I.calldata then
      RDret fork leanXmssVerifierBytecode g (initState σ σ₀ g A I) σ Model.one
    else RDrev fork leanXmssVerifierBytecode g (initState σ σ₀ g A I) := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  by_cases hs : I.calldata.size = 1966
  · obtain ⟨aw, k, C, h123⟩ := trace_digest h0 hs
    by_cases hd : Model.digitSum (Model.dig I.calldata.toList) = 147
    · obtain ⟨aw, k, C, h261⟩ := trace_to_loop h123 hs hd
      obtain ⟨m, hm, hr⟩ := (loop hs ⟨aw, k, C, h261⟩ 18 le_rfl).2 rfl
      obtain ⟨tacc, trej⟩ := trace_tail hs hm hr
      by_cases hroot : Model.reached I.calldata.toList = Model.pkRoot I.calldata.toList
      · obtain ⟨mem, hret⟩ := tacc hroot
        rw [ret_one] at hret
        have hv : Model.verifies I.calldata = true := by
          rw [Model.verifies_of_size hs]; simp [Model.accepts, hd, hroot]
        rw [if_pos hv]; exact hret
      · have hv : ¬ Model.verifies I.calldata = true := by
          rw [Model.verifies_of_size hs]; simp [Model.accepts, hroot]
        rw [if_neg hv]; exact trej hroot
    · have hv : ¬ Model.verifies I.calldata = true := by
        rw [Model.verifies_of_size hs]; simp [Model.accepts, hd]
      rw [if_neg hv]; exact trace_codeword_fail h123 hs hd
  · have hv : ¬ Model.verifies I.calldata = true := by
      rw [Model.verifies_of_size_ne hs]; simp
    rw [if_neg hv]; exact trace_badlen h0 hs hsize

/-- **The bytecode follows the model.** -/
theorem leanXmssVerifierBytecode_model {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanXmssVerifierBytecode) (hsize : I.calldata.size < UInt256.size) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      if Model.verifies I.calldata then
        ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') Model.one)
      else ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o) := by
  have h := leanXmssVerifierBytecode_trace (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A)
    (Sat256.ofUInt256 g) hcode hsize
  by_cases hv : Model.verifies I.calldata = true
  · rw [if_pos hv] at h ⊢
    rcases h with hoog | ⟨s, hX, hsacc⟩
    · exact .inl (Xi_error_of_X (g := g) (by rw [← hcode] at hoog; exact hoog))
    · exact .inr ⟨_, _, by
        rw [Xi_success_of_X (g := g) (by rw [← hcode] at hX; exact hX), hsacc]⟩
  · rw [if_neg hv] at h ⊢
    rcases h with hoog | ⟨g', o, hX⟩
    · exact .inl (Xi_error_of_X (g := g) (by rw [← hcode] at hoog; exact hoog))
    · exact .inr ⟨g', o, Xi_revert_of_X (g := g) (by rw [← hcode] at hX; exact hX)⟩

end LeanXMSS
