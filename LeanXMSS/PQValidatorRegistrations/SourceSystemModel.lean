import LeanXMSS.Verifier.Bytes
import Reasoning.Solc
import Reasoning.WordArithmetic
import LeanXMSS.PQValidatorRegistrations.FeeModel

/-!
# What a call from `SYSTEM_ADDRESS` returns and stores

Both halves of the system-call path (`TraceSystem.lean`, the bytecode; `SourceSystem.lean`, the
specification) are stated over the definitions below.

* `syN σ I`: the number of records dequeued, `min(tail - head, 1024)`.
* `syRec σ I x`: the 140 bytes of record `x` (slots `4 + 5x .. 4 + 5x + 4`): the 20 bytes of the
  source address, three words, and the first 24 bytes of the fourth word.
* `syReqs σ I h i`: the records `h, …, h + i - 1`, concatenated.
* `sySysMap σ I`: the account map after the call: the head (and the tail, once the queue is
  empty), then the excess, then the count.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanXMSS.PQValidatorRegistrations

section
variable (σ : AccountMap) (I : ExecutionEnv)

/-- The word at slot `s` of the contract. -/
abbrev syW (s : UInt256) : UInt256 := solcSlotWord σ I s
abbrev syHead : UInt256 := syW σ I (UInt256.ofNat 2)
abbrev syTail : UInt256 := syW σ I (UInt256.ofNat 3)

/-- The number of records dequeued, as the bytecode computes it. -/
def syN : UInt256 :=
  if UInt256.gt (UInt256.ofNat 1024) (UInt256.sub (syTail σ I) (syHead σ I)) ≠ UInt256.ofNat 0 then
    UInt256.sub (syTail σ I) (syHead σ I)
  else UInt256.ofNat 1024

/-- The first slot of record `x`. -/
def syQ (x : UInt256) : UInt256 := UInt256.ofNat 4 + UInt256.mul (UInt256.ofNat 5) x

/-- The 32 bytes of a word, big-endian. -/
def wb (w : UInt256) : List UInt8 := (List.range 32).map fun j => UInt8.ofNat (wbyte w j)

/-- The 140 bytes of record `x`. -/
def syRec (x : UInt256) : List UInt8 :=
  (wb (UInt256.shiftLeft (syW σ I (syQ x)) (UInt256.ofNat 96))).take 20 ++
    (wb (syW σ I (UInt256.ofNat 1 + syQ x)) ++
    (wb (syW σ I (UInt256.ofNat 2 + syQ x)) ++
    (wb (syW σ I (UInt256.ofNat 3 + syQ x)) ++
    (wb (syW σ I (UInt256.ofNat 4 + syQ x))).take 24)))

/-- Records `h, …, h + i - 1`. -/
def syReqs (h : UInt256) : Nat → List UInt8
  | 0 => []
  | i + 1 => syReqs h i ++ syRec σ I (UInt256.ofNat i + h)

/-- The account map after the head (and tail) stores. -/
def syMap2 : AccountMap :=
  if UInt256.eq (syTail σ I) (syHead σ I + syN σ I) ≠ UInt256.ofNat 0 then
    sstoreAccountMap I.codeOwner (sstoreAccountMap I.codeOwner σ (UInt256.ofNat 2) ⟨0⟩)
      (UInt256.ofNat 3) ⟨0⟩
  else sstoreAccountMap I.codeOwner σ (UInt256.ofNat 2) (syHead σ I + syN σ I)

/-- The new excess, from the account map `σ` after the head stores. -/
def syExcess : UInt256 :=
  if UInt256.ofNat I.calldata.size ≠ UInt256.ofNat 0 then inhibitorW
  else if UInt256.isZero (UInt256.gt preForkW (syW σ I ⟨0⟩)) ≠ UInt256.ofNat 0 then ⟨0⟩
  else if UInt256.gt (syW σ I (UInt256.ofNat 1) + syW σ I ⟨0⟩) (UInt256.ofNat 512) ≠ UInt256.ofNat 0 then
    UInt256.sub (syW σ I (UInt256.ofNat 1) + syW σ I ⟨0⟩) (UInt256.ofNat 512)
  else ⟨0⟩

/-- The account map after a call from `SYSTEM_ADDRESS`. -/
def sySysMap : AccountMap :=
  sstoreAccountMap I.codeOwner
    (sstoreAccountMap I.codeOwner (syMap2 σ I) ⟨0⟩ (syExcess (syMap2 σ I) I)) (UInt256.ofNat 1) ⟨0⟩

end

-- LIBRARY CANDIDATE
theorem uadd_lit_toNat (c : Nat) (w : UInt256) (h : c + w.toNat < 2 ^ 256) :
    (UInt256.ofNat c + w).toNat = c + w.toNat := by
  rw [uadd_toNat, ofNat_toNat_mod, Nat.mod_eq_of_lt (show c < UInt256.size by unfold UInt256.size; omega),
    Nat.mod_eq_of_lt (by unfold UInt256.size; omega)]

theorem wb_length (w : UInt256) : (wb w).length = 32 := by simp [wb]

theorem syRec_length (σ I x) : (syRec σ I x).length = 140 := by
  simp [syRec, wb_length]

theorem syReqs_length (σ I h) : ∀ i, (syReqs σ I h i).length = 140 * i
  | 0 => rfl
  | i + 1 => by rw [syReqs, List.length_append, syReqs_length σ I h i, syRec_length]; ring

theorem wb_getD (w : UInt256) (t : Nat) :
    (wb w).getD t 0 = if t < 32 then UInt8.ofNat (wbyte w t) else 0 := by
  unfold wb
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

end LeanXMSS.PQValidatorRegistrations
