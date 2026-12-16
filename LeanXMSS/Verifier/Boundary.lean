import LeanXMSS.Verifier.BytecodeModel
import LeanXMSS.Verifier.SpecModel

/-!
# The boundary between the two halves, checked

The bytecode and the specification meet at the model (`Model.lean`) and nowhere else.  This
file fails to compile if that stops being true of the two theorems that state it:

* `leanXmssVerifierBytecode_model` depends on no definition of Stele and on nothing of the
  specification.  (A lemma in the `Stele` namespace about no definition of Stele, such as the
  size of an EVM word's bytes, is allowed: Stele's library is where EquiVM keeps a few of them.)
* `leanXmssVerifierSpec_model` depends neither on the bytecode nor on the EVM's execution
  function `Ξ`.

A dependency is any constant reached from the theorem through types and proofs.
-/

open Lean Elab Command

namespace LeanXMSS.Boundary

/-- Every constant that `root` depends on, through types, values and proofs. -/
partial def depsOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      let mut used := ci.type.getUsedConstantsAsSet
      if let some v := ci.value? (allowOpaque := true) then
        used := used.union v.getUsedConstantsAsSet
      if let .inductInfo i := ci then
        for c in i.ctors do used := used.insert c
      for u in used do
        unless seen.contains u do todo := todo.push u
  return seen

/-- Whether `n` is a theorem. -/
def isTheorem (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _) => true
  | _ => false

run_cmd do
  let env ← getEnv
  let bytecode := depsOf env ``LeanXMSS.leanXmssVerifierBytecode_model
  let spec := depsOf env ``LeanXMSS.leanXmssVerifierSpec_model
  -- Both are statements about the model.
  for (side, deps) in [("bytecode", bytecode), ("specification", spec)] do
    unless deps.contains ``LeanXMSS.Model.verifies do
      throwError "the {side} theorem does not mention `Model.verifies`"
  -- The bytecode half: no definition of Stele, nothing of the specification.
  let ofSpec := bytecode.toList.filter fun n =>
    ((`Stele).isPrefixOf n && !isTheorem env n) || (`LeanXMSS.Syntax).isPrefixOf n
      || n == ``LeanXMSS.contract || n == ``LeanXMSS.config
  unless ofSpec.isEmpty do
    throwError "`leanXmssVerifierBytecode_model` depends on Stele or on the specification: {ofSpec}"
  -- The specification half: no bytecode, no EVM execution.
  let ofCode := spec.toList.filter fun n =>
    n == ``LeanXMSS.leanXmssVerifierBytecode || n == ``Ethereum.EVM.Ξ || n == ``Ethereum.EVM.X
  unless ofCode.isEmpty do
    throwError "`leanXmssVerifierSpec_model` depends on the bytecode or on the EVM: {ofCode}"
  let steleLemmas := bytecode.toList.filter ((`Stele).isPrefixOf ·)
  logInfo m!"bytecode half: {bytecode.size} constants, no definition of Stele (its lemmas in the \
    `Stele` namespace: {steleLemmas}); specification half: {spec.size} constants, no bytecode and no `Ξ`"

end LeanXMSS.Boundary
