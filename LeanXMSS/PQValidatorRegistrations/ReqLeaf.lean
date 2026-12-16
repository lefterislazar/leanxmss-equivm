import LeanXMSS.Verifier.TraceMem
import LeanXMSS.Verifier.Bytes

/-!
# The leaf index of a request

The bytecode (block 221) and the specification (`leafIndex`) both test that the signature starts
at leaf 0: bytes 120 .. 123 of the calldata are zero.
-/
open Ethereum Ethereum.EVM LeanXMSS.Model
namespace LeanXMSS.PQValidatorRegistrations

/-- The leaf index of the signature is zero: bytes 120 .. 123 of the calldata. -/
def leafZero (cd : ByteArray) : Prop := ∀ j < 4, mb cd (120 + j) = 0

theorem leaf_evm (cd : ByteArray) :
    UInt256.shiftRight (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 120).toNat 32)) (UInt256.ofNat 224)
      = UInt256.ofNat 0 ↔ leafZero cd := by
  set w := uInt256OfByteArray (cd.readBytes (UInt256.ofNat 120).toNat 32)
  have h120 : (UInt256.ofNat 120).toNat = 120 := rfl
  have hb : ∀ j < 4, (mb cd (120 + j)).toNat = w.toNat / 2 ^ 224 / 256 ^ (3 - j) % 256 := by
    intro j hj
    rw [← wbyte_calldataload cd 120 j (by omega), ← h120]; unfold wbyte
    have he : (256 : Nat) ^ (31 - j) = 2 ^ 224 * 256 ^ (3 - j) := by
      rw [show (2 : Nat) ^ 224 = 256 ^ 28 by norm_num, ← pow_add]; congr 1; omega
    rw [Nat.div_div_eq_div_mul, he]
  have hq : w.toNat / 2 ^ 224 < 2 ^ 32 := by
    apply Nat.div_lt_of_lt_mul
    have := w.val.isLt; unfold UInt256.size at this; rw [← pow_add]; exact this
  constructor
  · intro h j hj
    have h0 : w.toNat / 2 ^ 224 = 0 := by
      have := congrArg UInt256.toNat h
      rwa [shiftRight_toNat _ _ (by omega)] at this
    apply UInt8.toNat_inj.mp; rw [hb j hj, h0]; simp
  · intro h
    have h0 := fun j hj => (hb j hj).symm.trans (congrArg UInt8.toNat (h j hj))
    have e0 := h0 0 (by omega); have e1 := h0 1 (by omega)
    have e2 := h0 2 (by omega); have e3 := h0 3 (by omega)
    norm_num at e0 e1 e2 e3
    exact Reasoning.Theory.uint256_toNat_eq_zero (by rw [shiftRight_toNat _ _ (by omega)]; omega)

theorem leaf_spec (cd : ByteArray) :
    leSum (sl (sl cd.toList 120 2014) 0 4) 4 % 2 ^ 32 = 0 ↔ leafZero cd := by
  have hb : ∀ j < 4, (sl (sl cd.toList 120 2014) 0 4).getD j 0 = mb cd (120 + j) := by
    intro j hj
    rw [getD_sl, if_pos (by omega), getD_sl, if_pos (by omega), mb_eq_getD]; simp
  have b0 : (sl (sl cd.toList 120 2014) 0 4).getD 0 0 = mb cd 120 := hb 0 (by omega)
  have b1 : (sl (sl cd.toList 120 2014) 0 4).getD 1 0 = mb cd 121 := hb 1 (by omega)
  have b2 : (sl (sl cd.toList 120 2014) 0 4).getD 2 0 = mb cd 122 := hb 2 (by omega)
  have b3 : (sl (sl cd.toList 120 2014) 0 4).getD 3 0 = mb cd 123 := hb 3 (by omega)
  simp only [leSum, b0, b1, b2, b3]; norm_num
  have l0 := (mb cd 120).toNat_lt; have l1 := (mb cd 121).toNat_lt
  have l2 := (mb cd 122).toNat_lt; have l3 := (mb cd 123).toNat_lt
  unfold leafZero
  constructor
  · intro h j hj
    apply UInt8.toNat_inj.mp
    interval_cases j <;> simp <;> omega
  · intro h
    have e0 := h 0 (by omega); have e1 := h 1 (by omega); have e2 := h 2 (by omega)
    have e3 := h 3 (by omega)
    norm_num at e0 e1 e2 e3
    simp [e0, e1, e2, e3]

end LeanXMSS.PQValidatorRegistrations
