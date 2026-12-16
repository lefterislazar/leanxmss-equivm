import LeanXMSS.PQValidatorRegistrations.Spec
import LeanXMSS.Verifier.Spec

/-!
# PQValidatorRegistrations: checks of the specification

Facts about the specification alone, checked when this file is compiled.

* The verifier is the one of the leanXMSS refinement: the last constants and functions of
  `contract` are those of `LeanXMSS/Verifier/SpecSyntax.lean` (`LeanXmssReference.sol`), unchanged, so its
  lemmas about `verify` and `leafIndex` carry over.
* The constants computed from others are the bytecode's numbers, and `POP_DOMAIN`, the keccak of
  its string, is the word that the bytecode pushes.
-/

open Stele Ethereum

namespace LeanXMSS.PQValidatorRegistrations

/-- The verifier's functions, after the contract's own six. -/
theorem verifierFunctions_eq :
    contract.functions.drop 6 = LeanXMSS.contract.functions := by
  rfl

/-- The verifier's constants, after the contract's own sixteen. -/
theorem verifierConstants_eq :
    contract.constants.drop 16 = LeanXMSS.contract.constants := by
  rfl

/-- The constants that are computed from others are the numbers of the bytecode: its calldata
size check, the offsets of its loads, and `INHIBITOR` and `PRE_FORK`. -/
theorem constantValues_eq :
    ["QUEUE_CAPACITY", "EXCESS_INHIBITOR", "EXCESS_PRE_FORK", "XMSS_PUBKEY_OFFSET", "SIGNED_LENGTH",
      "INPUT_SIZE", "REQUEST_SIZE"].map (constantValue? contract) =
      [.ok (.int (2 ^ 64)), .ok (.int (2 ^ 256 - 1)), .ok (.int (2 ^ 256 - 2)), .ok (.int 48),
        .ok (.int 84), .ok (.int 120), .ok (.int 2014)] := by
  decide +kernel

/-- `POP_DOMAIN`, `keccak256("leanXMSS registration proof of possession v1")`, is the word that the
bytecode pushes (`PUSH32` at pc 231, in `%ProofMessage`). -/
theorem popDomain_eq :
    constantValue? contract "POP_DOMAIN" =
      .ok (.fixedBytes ⟨31, by decide⟩
        (UInt256.toByteArray (UInt256.ofNat
          0x2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed8589497)).toList) := by
  decide +kernel

end LeanXMSS.PQValidatorRegistrations
