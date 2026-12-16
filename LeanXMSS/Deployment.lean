import Reasoning.Reach

/-!
# A successful contract creation

`lambda_success`: what a successful run of evmlean's contract creation (`Lambda`, the yellow
paper's `Λ`) says about the run of the creation code inside it.  It is independent of the
contracts, and the `PostState.lean` of each uses it for the storage after deployment.

The account at the new address may exist before the creation, with a balance.  If it has a nonce,
code or storage, `Lambda` runs an invalid opcode in place of the creation code (EIP-7610), so a
successful creation started from empty storage.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanXMSS

/-- Code that is one invalid opcode does not succeed or revert. -/
theorem Xi_invalidCode {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    (hcode : I.code = ⟨#[0xfe]⟩) (r : ExecutionResult (AccountMap × UInt256 × Substate)) :
    Ξ fork σ σ₀ g A I ≠ .ok r := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) rfl
  intro h
  rcases RD.invalidError h0 (by rw [hcode]; decide +kernel) with hX | hX
  · rw [Xi_error_of_X hX] at h; cases h
  · rw [Xi_error_of_X hX] at h; cases h

/-- A successful creation at `a` is a successful run of the creation code `i`, as `a`, from
accounts where the storage of `a` is empty; the accounts after it are those the run leaves, with
the returned data as the code of `a`. -/
theorem lambda_success {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o a : AccountAddress}
    {g p v g' : UInt256} {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray} {H : BlockHeader}
    {bv : List ByteArray} {bs : ProcessedBlocks} {w : Bool}
    (h : Lambda fork σ σ₀ A s o g p v i e ζ H bv bs w = (a, σ', g', A', true, out)) :
    ∃ (σ₁ σ₂ : AccountMap) (A₁ A₂ : Substate) (g₂ : UInt256) (I : ExecutionEnv) (r : ByteArray),
      I.code = i ∧ I.codeOwner = a ∧ I.perm = w ∧
      (σ₁.getD a default).storage = ∅ ∧
      Ξ fork σ₁ σ₀ g A₁ I = .ok (.success (σ₂, g₂, A₂) r) ∧
      σ' = σ₂.insert a { σ₂.getD a default with code := r } := by
  unfold Lambda at h
  extract_lets n lA a' AS ex nw sS at h
  split at h
  rename_i i' ca hi
  extract_lets AStar exEnv at h
  have hst : (sS.getD a' default).storage = ex.storage := by
    simp only [sS]
    split
    · rfl
    · rw [Std.ExtTreeMap.getD_insert_self]
  split at h
  · simp at h
  · simp at h
  · rename_i σ₂ g₂ A₂ r hΞ
    extract_lets c F₂ F₃ F₄ F acc σf gf Af z at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hσ, -, -, hz, -⟩ := h
    have hF : F = false := by simpa [z] using hz
    split at hi
    · simp only [Prod.mk.injEq] at hi
      exact absurd hΞ (Xi_invalidCode (by simp only [exEnv]; exact hi.1.symm) _)
    · rename_i hne
      simp only [Prod.mk.injEq] at hi
      refine ⟨sS, σ₂, AStar, A₂, g₂, exEnv, r, hi.1.symm, rfl, rfl, ?_, hΞ, ?_⟩
      · rw [hst]
        simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, not_not] at hne
        exact hne.2
      · rw [← hσ]; simp only [σf, hF]; rfl

end LeanXMSS
