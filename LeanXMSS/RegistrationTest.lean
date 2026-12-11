import LeanXMSS.PQValidatorRegistrations.DiffTarget
import LeanXMSS.PQBuilderRegistrations.DiffTarget

/-!
# The registration contracts: the specifications against the bytecode

```
lake env lean --run LeanXMSS/RegistrationTest.lean [count]
```

The differential suite's own comparison (`Stele.DiffTest.runCase`: the bytecode in evmlean, the
specification in the executable Stele semantics, the results compared with the cases of
`runtimeRefinementFor`, storage included) on cases that the suite's generator cannot make:

* requests of 2014 (validator) and 1978 (builder) bytes, with proofs of possession that verify
  (`vectors/pop/requests.txt`, signed for chain 1 by `vectors/pop/sign_pop.py`) and with one
  byte changed in each of their parts;
* the fee getter and the request at every kind of excess (`EXCESS_PRE_FORK`, `EXCESS_INHIBITOR`,
  zero, a dynamic one) and request count (below, at and above the target);
* system calls on queues of 0 to 1100 items, at offsets, whose words are dirty where the record
  does not read them, with and without calldata;
* a request, then a system call, then the fee getter, each from the EVM's post-state of the one
  before.  The system call must return the record `caller ‖ input[0 : INPUT_SIZE]`, which is
  checked against the calldata as well as against the specification.

Storage satisfies `storageWF` (`Common.lean`): `queueHead ≤ queueTail < 2^64`.

Each case has an expected outcome, and passes when the two sides agree on it.  Then the suite's
generated cases run as well, `count` of each family (default 50), with `SYSTEM_ADDRESS` among the
callers.  Their storage is random and does not keep `storageWF`.

The exit status is nonzero when a targeted case fails.
-/

open Stele Stele.DiffTest Ethereum

namespace LeanXMSS.RegistrationTest

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Option ByteArray := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => return none
  return some out

/-! ## The two contracts -/

structure Layout where
  target : Target
  /-- the prefix of the names of its requests in `requests.txt` -/
  kind : String
  slotsPerItem : Nat
  inputSize : Nat
  requestSize : Nat
  targetPerBlock : Nat

def validator : Layout :=
  { target := PQValidatorRegistrations.diffTarget, kind := "validator", slotsPerItem := 5,
    inputSize := 120, requestSize := 2014, targetPerBlock := 512 }

def builder : Layout :=
  { target := PQBuilderRegistrations.diffTarget, kind := "builder", slotsPerItem := 4,
    inputSize := 84, requestSize := 1978, targetPerBlock := 2 }

def systemAddress : EVM.Address := EVM.address (2 ^ 160 - 2)
def user : EVM.Address := EVM.address 0x2000

def inhibitor : Nat := 2 ^ 256 - 1
def preFork : Nat := 2 ^ 256 - 2
def preForkFee : Nat := 500000000000000

/-- `fake_exponential(1, excess, 17)` with the bytecode's wrapping, for an excess small enough
    that the loop ends. -/
def fakeExp (numerator : Nat) : Nat := Id.run do
  let m := 2 ^ 256
  let mut i := 1
  let mut output := 0
  let mut accum := 17
  for _ in [:100000] do
    if accum == 0 then break
    output := (output + accum) % m
    accum := (accum * numerator % m) / (17 * i % m)
    i := i + 1
  return output / 17

/-- The fee at an excess and a count, as EIP-8483's `get_fee` gives it; `none` when disabled. -/
def fee (L : Layout) (excess count : Nat) : Option Nat :=
  if excess == inhibitor then none
  else if excess == preFork then some preForkFee
  else
    let e := if count > L.targetPerBlock then (excess + (count - L.targetPerBlock)) % 2 ^ 256
      else excess
    some (fakeExp e)

/-! ## Storage -/

/-- A dirty word, the same on every run. -/
def dirty (a b : Nat) : Nat :=
  (uInt256OfByteArray (KEC ⟨#[UInt8.ofNat a, UInt8.ofNat (a / 256), UInt8.ofNat (a / 65536),
    UInt8.ofNat b, 0x5a]⟩)).toNat

/-- Every slot of the queue items `head … tail - 1` set to a dirty word. -/
def queueSlots (L : Layout) (head tail : Nat) : List (Nat × Nat) :=
  (List.range (tail - head)).flatMap fun j =>
    (List.range L.slotsPerItem).map fun k =>
      (4 + L.slotsPerItem * (head + j) + k, dirty (head + j) k)

def setStorage (σ : AccountMap) (a : EVM.Address) (kvs : List (Nat × Nat)) : AccountMap :=
  let acct := (σ.get? a).getD default
  let st := kvs.foldl (fun st (k, v) =>
    if v == 0 then st.erase (UInt256.ofNat k) else st.insert (UInt256.ofNat k) (UInt256.ofNat v))
    acct.storage
  σ.insert a { acct with storage := st }

/-- The four words of slots 0 to 3. -/
def header (excess count head tail : Nat) : List (Nat × Nat) :=
  [(0, excess), (1, count), (2, head), (3, tail)]

/-! ## Cases -/

inductive Expect where
  | success
  | revert
  | staticHalt
  /-- the two sides agree, or the EVM runs out of gas: the fee loop at an excess near `2^256` -/
  | agreeOrOutOfGas
  deriving BEq

def Expect.how : Expect → String
  | .success => "success"
  | .revert => "revert"
  | .staticHalt => "static halt"
  | .agreeOrOutOfGas => "agreement or out of gas"

structure Case' where
  label : String
  caller : EVM.Address := user
  storage : List (Nat × Nat)
  calldata : ByteArray := .empty
  value : Nat := 0
  perm : Bool := true
  gas : Nat := 3000000
  expect : Expect

def runOn (L : Layout) (σ0 : AccountMap) (c : Case') : Run :=
  let t := { L.target with gas := c.gas, fuel := 1000000 }
  let σ := setStorage σ0 t.selfAddress c.storage
  let σ := transferValue σ c.caller t.selfAddress c.value
  runCase t { label := c.label, σ, I := t.env t.runtime c.caller c.value c.calldata c.perm }

def passes (c : Case') (v : Verdict) : Bool :=
  match v, c.expect with
  | .agree _, .agreeOrOutOfGas | .evmOutOfGas, .agreeOrOutOfGas => true
  | .agree how, e => how == e.how
  | _, _ => false

structure Request where
  name : String
  calldata : ByteArray

def parseRequest (line : String) : Except String Request :=
  match line.splitOn " " with
  | [name, bls, pq, sig] =>
      match parseHex bls, parseHex pq, parseHex sig with
      | some b, some p, some s => .ok { name, calldata := b ++ p ++ s }
      | _, _, _ => .error s!"{name}: not hex"
  | _ => .error s!"expected `<name> <bls> <pq_data> <signature>`: {line.take 60}"

def flip (b : ByteArray) (i : Nat) : ByteArray :=
  b.set! i (b.get! i ^^^ 1)

/-- The fee getter, and calldata of another size. -/
def feeCases (L : Layout) : List Case' := Id.run do
  let mut cs : List Case' := []
  let excesses := [0, 1, 17, 100, 1000, preFork, inhibitor, preFork - 1]
  let counts := [0, L.targetPerBlock, L.targetPerBlock + 1, L.targetPerBlock + 50, 3000]
  for e in excesses do
    for n in counts do
      let st := header e n 0 0
      let disabled := e == inhibitor
      -- the fee loop at an excess near `2^256` wraps, and may not end within the gas
      let adjusted := if n > L.targetPerBlock then (e + (n - L.targetPerBlock)) % 2 ^ 256 else e
      let huge := !disabled && e != preFork && adjusted > 2 ^ 128
      cs := cs ++ [
        { label := s!"fee excess={e} count={n}", storage := st,
          expect := if disabled then .revert else if huge then .agreeOrOutOfGas else .success },
        { label := s!"fee excess={e} count={n} value=1", storage := st, value := 1,
          expect := if huge then .agreeOrOutOfGas else .revert },
        { label := s!"fee excess={e} count={n} static", storage := st, perm := false,
          expect := if disabled then .revert else if huge then .agreeOrOutOfGas else .success }]
  for size in [1, 32, L.requestSize - 1, L.requestSize + 1] do
    cs := cs ++ [{ label := s!"size {size}", storage := header 0 0 0 0,
                   calldata := ⟨Array.replicate size 7⟩, expect := .revert }]
  return cs

/-- Requests: valid ones at several excesses and queue offsets, and each part changed. -/
def requestCases (L : Layout) (r : Request) : List Case' := Id.run do
  let mut cs : List Case' := []
  let cd := r.calldata
  -- (excess, count, head, tail)
  let states := [(preFork, 0, 0, 0), (preFork, 700, 3, 7), (0, 0, 0, 0), (0, L.targetPerBlock + 9, 5, 5),
    (20, 0, 2 ^ 64 - 9, 2 ^ 64 - 2), (inhibitor, 0, 0, 0)]
  for (e, n, h, tl) in states do
    let st := header e n h tl ++ queueSlots L tl (tl + 1)
    match fee L e n with
    | none =>
        cs := cs ++ [{ label := s!"{r.name} disabled", storage := st, calldata := cd,
                       value := preForkFee, expect := .revert }]
    | some f =>
        let tag := s!"excess={e} count={n} head={h} tail={tl} fee={f}"
        cs := cs ++ [
          { label := s!"{r.name} {tag}", storage := st, calldata := cd, value := f,
            expect := .success },
          { label := s!"{r.name} {tag} value=fee+3", storage := st, calldata := cd,
            value := f + 3, expect := .success },
          { label := s!"{r.name} {tag} static", storage := st, calldata := cd, value := f,
            perm := false, expect := .staticHalt }]
        if f > 0 then
          cs := cs ++ [{ label := s!"{r.name} {tag} value=fee-1", storage := st, calldata := cd,
                         value := f - 1, expect := .revert }]
  -- one byte changed in each part, at the fixed fee
  let st := header preFork 0 0 0
  let mut changes : List (String × Nat × Expect) := [
    ("bls_pubkey", 0, .revert), ("bls_pubkey end", 47, .revert),
    ("xmss key root", 48, .revert), ("xmss key parameter", 83, .revert),
    ("leaf index", L.inputSize, .revert), ("leaf index high byte", L.inputSize + 3, .revert),
    ("randomizer", L.inputSize + 4, .revert), ("chain value", L.inputSize + 22 + 18 * 40, .revert),
    ("last sibling", L.requestSize - 1, .revert)]
  if L.inputSize > 84 then
    -- the validator's `pq_data[36 : 72]` is not signed
    changes := changes ++ [("unsigned pq_data", 84, .success), ("unsigned pq_data end", 119, .success)]
  for (what, i, ex) in changes do
    cs := cs ++ [{ label := s!"{r.name} changed {what} (byte {i})", storage := st,
                   calldata := flip cd i, value := preForkFee, expect := ex }]
  -- from the system address, a request is a system call
  cs := cs ++ [{ label := s!"{r.name} from SYSTEM_ADDRESS", caller := systemAddress,
                 storage := st, calldata := cd, expect := .success }]
  return cs

/-- System calls. -/
def systemCases (L : Layout) : List Case' := Id.run do
  let mut cs : List Case' := []
  let queues := [(0, 0), (0, 1), (0, 3), (5, 9), (7, 7), (0, 1024), (0, 1025), (10, 1100)]
  let excesses := [(0, 0), (600, 3), (100, 1000), (preFork, 40), (inhibitor, 0), (preFork - 1, 7),
    (2 ^ 256 - 600, 1000)]
  for (h, tl) in queues do
    for (e, n) in (if tl - h ≤ 9 then excesses else excesses.take 2) do
      let st := header e n h tl ++ queueSlots L h tl
      for cd in [ByteArray.empty, ⟨#[1]⟩] do
        cs := cs ++ [{ label := s!"system head={h} tail={tl} excess={e} count={n} calldata={cd.size}",
                       caller := systemAddress, storage := st, calldata := cd, gas := 30000000,
                       expect := .success }]
  cs := cs ++ [{ label := "system static", caller := systemAddress, storage := header 0 0 0 1 ++
                   queueSlots L 0 1, perm := false, expect := .staticHalt }]
  return cs

/-- A request, a system call and the fee getter, each from the EVM's post-state of the one
    before; the system call returns `caller ‖ input[0 : INPUT_SIZE]`. -/
def sequence (L : Layout) (r : Request) : IO Bool := do
  let t := L.target
  let start := setStorage t.world t.selfAddress (header preFork 0 0 0)
  let req : Case' := { label := s!"{r.name} sequence: request", storage := [],
                       calldata := r.calldata, value := preForkFee, expect := .success }
  let run1 := runOn L start req
  let some σ1 := run1.postState
    | IO.println s!"FAIL {req.label}: {run1.verdict.describe}"; return false
  let sys : Case' := { label := s!"{r.name} sequence: system call", caller := systemAddress,
                       storage := [], expect := .success }
  let run2 := runOn L σ1 sys
  let record := (UInt256.ofNat user.val).toByteArray.extract 12 32 ++ r.calldata.extract 0 L.inputSize
  let returned := match run2.evmResult with
    | .ok (.success _ o) => o == record
    | _ => false
  let some σ2 := run2.postState
    | IO.println s!"FAIL {sys.label}: {run2.verdict.describe}"; return false
  let get : Case' := { label := s!"{r.name} sequence: fee", storage := [], expect := .success }
  let run3 := runOn L σ2 get
  let ok := passes req run1.verdict && passes sys run2.verdict && returned && passes get run3.verdict
  unless ok do
    IO.println s!"FAIL {r.name} sequence: request {run1.verdict.describe}, system call \
      {run2.verdict.describe} (record {if returned then "as expected" else "differs"}), fee \
      {run3.verdict.describe}"
  return ok

def runLayout (L : Layout) (requests : List Request) : IO Bool := do
  let mine := requests.filter (·.name.startsWith L.kind)
  let others := requests.filter (fun r => !r.name.startsWith L.kind)
  let cases := feeCases L ++ mine.flatMap (requestCases L) ++ systemCases L ++
    others.map fun r => { label := s!"{r.name} (the other contract's request)", storage := header preFork 0 0 0,
                          calldata := r.calldata, value := preForkFee, expect := .revert }
  let mut failed := 0
  let mut successful := 0
  let stderr ← IO.getStderr
  for c in cases do
    stderr.putStrLn s!"{L.target.name}: {c.label}"
    stderr.flush
    let v := (runOn L L.target.world c).verdict
    if passes c v then
      if c.expect == .success then successful := successful + 1
    else
      failed := failed + 1
      IO.println s!"FAIL {L.target.name} {c.label}: expected {c.expect.how}, {v.describe}"
      (← IO.getStdout).flush
  let mut seqs := 0
  for r in mine do
    seqs := seqs + 1
    unless ← sequence L r do failed := failed + 1
  IO.println s!"{L.target.name}: {cases.length + seqs} targeted cases, {cases.length + seqs - failed} pass \
    ({successful} successful, {seqs} sequences), {failed} fail"
  (← IO.getStdout).flush
  return failed == 0

def main (args : List String) : IO UInt32 := do
  let count := (args.head? >>= String.toNat?).getD 50
  let lines := (← IO.FS.lines "LeanXMSS/vectors/pop/requests.txt").toList.filter (· != "")
  let requests ← lines.mapM fun l => match parseRequest l with
    | .ok r => pure r
    | .error e => throw (IO.userError e)
  let ok1 ← runLayout validator requests
  let ok2 ← runLayout builder requests
  IO.println s!"generated cases (seed 2026, {count} per family):"
  let _ ← runTargets [validator.target, builder.target] 2026 count
  return if ok1 && ok2 then 0 else 1

end LeanXMSS.RegistrationTest

def main (args : List String) : IO UInt32 := LeanXMSS.RegistrationTest.main args
