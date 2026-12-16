import LeanXMSS.Verifier.RuntimeBlocks_001
import LeanXMSS.Verifier.RuntimeBlocks_002
import LeanXMSS.Verifier.RuntimeBlocks_003
import Reasoning.WordArithmetic
import Reasoning.MemCascade
import Mathlib.Tactic.IntervalCases

/-!
# LeanXmssVerifier: the bytecode and its block summaries

The import point of the bytecode half of the proof (`Trace*.lean`, `BytecodeModel.lean`).  It
does not import the specification.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace LeanXMSS

set_option maxRecDepth 2000000

@[simp] theorem leanXmssVerifierBytecode_size : leanXmssVerifierBytecode.size = 702 := by
  decide +kernel

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination.
For a literal offset both hypotheses are `rfl`. -/
theorem leanXmssVerifierJumpdest {pc : UInt256} {s : List EVM.Disassembly.Instr}
    (h : Bytecode.tree.get? pc.toNat = some s) (hjd : EVM.Disassembly.startsJD s = true) :
    (D_J leanXmssVerifierBytecode 0).contains pc = true := by
  have hj := Bytecode.jumpdest_code h hjd pc.val.isLt
  rw [u256_ofNat_toNat] at hj
  exact hj

end LeanXMSS
