import Reasoning.Solc

/-!
# The storage a request leaves

`reqMap σ ee`: the account map after the stores of an accepted request (block 953): `count + 1`
at slot 1, then the record at slots `B .. B + 3` with `B = 4 + 4 tail` (the caller, calldata
words 0 and 32, and calldata word 64 with its last 12 bytes cleared), then `tail + 1` at slot 3.
Both halves are stated over it: `TraceRequest.lean` (the bytecode) and `SourceRequest.lean` (the
specification).
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanXMSS.PQBuilderRegistrations

section
variable (σ : AccountMap) (ee : ExecutionEnv)

/-- The count, before. -/
abbrev reqC : UInt256 := solcSlotWord σ ee (UInt256.ofNat 1)
/-- After the store of the count. -/
abbrev reqS1 : AccountMap := sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) (UInt256.ofNat 1 + reqC σ ee)
/-- The tail. -/
abbrev reqT : UInt256 := solcSlotWord (reqS1 σ ee) ee (UInt256.ofNat 3)
/-- The slot of the record. -/
abbrev reqB : UInt256 := UInt256.ofNat 4 + UInt256.mul (UInt256.ofNat 4) (reqT σ ee)
/-- The calldata word at `s`. -/
abbrev cdw (s : Nat) : UInt256 := uInt256OfByteArray (ee.calldata.readBytes s 32)

/-- The account map after an accepted request. -/
def reqMap : AccountMap :=
  sstoreAccountMap ee.codeOwner
    (sstoreAccountMap ee.codeOwner
      (sstoreAccountMap ee.codeOwner
        (sstoreAccountMap ee.codeOwner
          (sstoreAccountMap ee.codeOwner (reqS1 σ ee) (reqB σ ee) (UInt256.ofNat ee.source.val))
          (UInt256.ofNat 1 + reqB σ ee) (cdw ee 0))
        (UInt256.ofNat 1 + (UInt256.ofNat 1 + reqB σ ee)) (cdw ee 32))
      (UInt256.ofNat 1 + (UInt256.ofNat 1 + (UInt256.ofNat 1 + reqB σ ee)))
      (UInt256.shiftLeft (UInt256.shiftRight (cdw ee 64) (UInt256.ofNat 96)) (UInt256.ofNat 96)))
    (UInt256.ofNat 3) (UInt256.ofNat 1 + reqT σ ee)

end

end LeanXMSS.PQBuilderRegistrations
