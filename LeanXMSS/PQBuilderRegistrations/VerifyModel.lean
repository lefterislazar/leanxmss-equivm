import LeanXMSS.Verifier.Model

/-!
# The proof of possession, as a function of the calldata

A registration request is `REQUEST_SIZE = 1978` bytes: `builder_pubkey (48) ‖ pq_data (36) ‖
signature (1894)`.  The leanXMSS key is `pq_data` (calldata `48 .. 84`) and the message is
`keccak256(POP_DOMAIN ‖ chain_id ‖ calldata[0 : 84]) ‖ 0^4`.

`vInput cd` puts the three in the layout of the leanXMSS verifier's calldata,
`key (36) ‖ message (36) ‖ signature (1894)`, so `Model.accepts (vInput cd)` is the check of
both halves: the bytecode's verifier (pc 229–952, the verifier of `LeanXMSS/Verifier/` at pc + 262, with
its calldata loads of the key at + 48 and of the signature at + 12) and the specification's `verify`.
-/

namespace LeanXMSS.PQBuilderRegistrations

open LeanXMSS.Model

/-- `POP_DOMAIN = keccak256("leanXMSS registration proof of possession v1")` (`popDomain_eq`). -/
def popDomain : Nat := 0x2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed8589497

/-- The 148 bytes the bytecode hashes for the message (`%ProofMessage`). -/
def popPre (cd : Bytes) : Bytes := be 32 popDomain ++ be 32 Ethereum.chainId ++ sl cd 0 84

/-- The message: the hash, then `msg_lo = 0` as four zero bytes. -/
def vMsg (cd : Bytes) : Bytes := kec (popPre cd) ++ [0, 0, 0, 0]

/-- The verifier's input: `key ‖ message ‖ signature`. -/
def vInput (cd : Bytes) : Bytes := sl cd 48 84 ++ vMsg cd ++ sl cd 84 1978

theorem vMsg_length (cd : Bytes) : (vMsg cd).length = 36 := by simp [vMsg]

theorem vInput_length (cd : Bytes) (h : cd.length = 1978) : (vInput cd).length = 1966 := by
  simp [vInput, sl, vMsg, h]

end LeanXMSS.PQBuilderRegistrations
