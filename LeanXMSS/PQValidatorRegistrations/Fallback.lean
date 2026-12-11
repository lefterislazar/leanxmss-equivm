import LeanXMSS.PQValidatorRegistrations.Dispatch
import LeanXMSS.PQValidatorRegistrations.PathFee
import LeanXMSS.PQValidatorRegistrations.PathRequest
import LeanXMSS.PQValidatorRegistrations.PathSystem

/-!
# PQValidatorRegistrations: the paths of the fallback

The bytecode has no selector: it dispatches on the caller and on the calldata size, and the
specification's `fallback` does the same.  Each theorem below is one path, under the storage
precondition `storageWF`; `Correct.lean` composes them.  They are the stubs of the proving
session.

| Path | Bytecode (pc, `PQValidatorRegistrations.report.md`) | Specification |
|---|---|---|
| system call | `CALLER == SYSTEM_ADDRESS` at pc 0, `read_requests` | `processRequests` |
| request | `CALLDATASIZE == 2014`, `handle_input` | `getFee`, `addRequest` |
| fee getter | empty calldata, no value | `getFee`, `abi.encodePacked(fee)` |
| other sizes | revert after the fee | `getFee`, `require(input.length == 0)` |

On the three user paths both sides first compute the fee, which reverts while the queue is
disabled and runs `fake_exponential`'s loop otherwise.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanXMSS.PQValidatorRegistrations

/-- A call from `SYSTEM_ADDRESS`, with any calldata: the records dequeued, the excess updated (or
set to `EXCESS_INHIBITOR` when the calldata is not empty) and the count reset. -/
theorem pqValidatorRegistrationsSystemCallBody {σ σ₀ A I} {g : UInt256} (hwf : storageWF σ I)
    (hcode : I.code = pqValidatorRegistrationsBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsys : I.source = systemAddress) :
    runtimeRefinementFor fork config contract σ σ₀ g A I :=
  systemCallPath hwf hcode hsize hsys

/-- A request of 2014 bytes from any other caller: the fee, the proof of possession (leaf 0, then
the leanXMSS verifier), and the validator's record queued. -/
theorem pqValidatorRegistrationsRequestBody {σ σ₀ A I} {g : UInt256} (hwf : storageWF σ I)
    (hcode : I.code = pqValidatorRegistrationsBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsys : I.source ≠ systemAddress) (hreq : I.calldata.size = 2014) :
    runtimeRefinementFor fork config contract σ σ₀ g A I :=
  requestPath hwf hcode hsys hreq

/-- The fee getter: empty calldata from any other caller returns the fee as a word, and reverts
with a value. -/
theorem pqValidatorRegistrationsFeeGetterBody {σ σ₀ A I} {g : UInt256} (hwf : storageWF σ I)
    (hcode : I.code = pqValidatorRegistrationsBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsys : I.source ≠ systemAddress) (hempty : I.calldata.size = 0) :
    runtimeRefinementFor fork config contract σ σ₀ g A I :=
  feeGetterPath hcode hsys hempty

/-- Any other calldata size from any other caller reverts, after the fee is computed. -/
theorem pqValidatorRegistrationsOtherSizeBody {σ σ₀ A I} {g : UInt256} (hwf : storageWF σ I)
    (hcode : I.code = pqValidatorRegistrationsBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsys : I.source ≠ systemAddress) (hreq : I.calldata.size ≠ 2014)
    (hempty : I.calldata.size ≠ 0) :
    runtimeRefinementFor fork config contract σ σ₀ g A I :=
  otherSizePath hcode hsize hsys hreq hempty

end LeanXMSS.PQValidatorRegistrations
