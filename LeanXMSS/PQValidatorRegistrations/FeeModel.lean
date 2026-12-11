import Reasoning.EVMWord

/-!
# The fee, as words

`fake_exponential(1, e, 17)` as the words the bytecode computes: `fiter e n` is the loop's
`(output, accum, i)` after `n` iterations (block 148), `feeOf e n` the fee when the loop stops
there.  Both halves of the proof are stated over these: `TraceFee.lean` (the bytecode) and
`SourceFee.lean` (the specification, whose integers are the `toNat` of these words).
-/

open Ethereum

namespace LeanXMSS.PQValidatorRegistrations

/-- One iteration of `fake_exponential`'s loop on `(output, accum, i)`, as block 148 computes it. -/
def fstep (e : UInt256) (s : UInt256 × UInt256 × UInt256) : UInt256 × UInt256 × UInt256 :=
  (s.2.1 + s.1, UInt256.div (UInt256.mul e s.2.1) (UInt256.mul s.2.2 (UInt256.ofNat 17)),
    UInt256.ofNat 1 + s.2.2)

/-- `(output, accum, i)` after `n` iterations. -/
def fiter (e : UInt256) : Nat → UInt256 × UInt256 × UInt256
  | 0 => (⟨0⟩, UInt256.mul (UInt256.ofNat 17) (UInt256.ofNat 1), UInt256.ofNat 1)
  | n + 1 => fstep e (fiter e n)

/-- The fee when the loop stops after `n` iterations. -/
def feeOf (e : UInt256) (n : Nat) : UInt256 := UInt256.div (fiter e n).1 (UInt256.ofNat 17)

/-- `EXCESS_INHIBITOR` and `EXCESS_PRE_FORK`, as the bytecode pushes them. -/
abbrev inhibitorW : UInt256 :=
  UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935
abbrev preForkW : UInt256 :=
  UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639934

/-- The excess as `get_fee` uses it: the excess `e`, plus the count `c` above `TARGET_PER_BLOCK`. -/
def feeEW (e c : UInt256) : UInt256 :=
  if UInt256.gt c (UInt256.ofNat 512) ≠ UInt256.ofNat 0 then UInt256.sub c (UInt256.ofNat 512) + e else e

end LeanXMSS.PQValidatorRegistrations
