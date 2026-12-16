# PQValidatorRegistrations — hand-off from the scaffolding session

The EIP-8483 contract for registrations of post-quantum material for validators, in Geas, from
[ethereum/sys-asm#60](https://github.com/ethereum/sys-asm/pull/60). Scaffolded with EquiVM's
`Misc/scaffold-prompt.md`, as `../Verifier/HANDOFF.md` did for the verifier: the contract is neither
Solidity nor Vyper, and section 7 lists the steps done by hand. `PQBuilderRegistrations` is the
same contract with other constants; its `HANDOFF.md` lists the differences and refers here for the
rest.

EquiVM's paths (`scripts/`, `Misc/`, `Stele/`) are under `.lake/packages/EquiVM/` from this
repository.

## 1. Compiler settings and provenance

| | |
|---|---|
| Bytecode | `bytecode/pq_validator_registrations/main.hex` (runtime, 1297 bytes) and `ctor.hex` (creation, 1342 bytes) of sys-asm#60 at its head `fa4dbd67441bbf3ef0dacccb1dbc3b3759b3bb1a` (2026-12-10) |
| Sources | `src/pq_validator_registrations/main.eas` and `ctor.eas`, which include `src/common/fake_expo.eas` and `src/common/leanxmss.eas` (same commit) |
| Assembler | geas v0.3.3 (the `Makefile`'s `GEAS_VERSION`), `#pragma target "prague"` |
| Specification | written here: there is no Solidity reference (section 3) |
| No metadata, no immutables | the creation code is 45 bytes that store `EXCESS_PRE_FORK` and return the runtime, which follows them verbatim |

The pinned copies are under [contracts](contracts/), with the upstream paths, and
[sources.sha256](sources.sha256) has their hashes. Both files reproduce from the pinned sources
(run from `contracts/sys-asm`, as the `Makefile` does; geas refuses an include above the file it
assembles):

```sh
cd LeanXMSS/PQValidatorRegistrations/contracts/sys-asm
geas -a -no-nl src/pq_validator_registrations/main.eas | cmp - bytecode/pq_validator_registrations/main.hex
geas -a -no-nl src/pq_validator_registrations/ctor.eas | cmp - bytecode/pq_validator_registrations/ctor.hex
```

The leanXMSS refinement (`../Verifier/HANDOFF.md`) pins sys-asm at `a38d73bc`. The PR has two commits
since: `e00c527` grows `pq_data` from 68 to 72 bytes in this contract (leanVM
`bindings-v0.23.0-beta.3`), and `fa4dbd6` syncs the test vectors. `leanxmss.eas` changed by one
comment line (`beta.2` → `beta.3`); `leanxmss_test/main.hex` and the builder contract are the
same at both commits. So the verifier these contracts include is the bytecode the leanXMSS
refinement is about, at other calldata offsets.

**The EIP text is behind the code.** EIP-8483 at ethereum/EIPs#12609's head `d64c79bc`
(2026-12-03) still has a 2404-byte signature, 64 bytes of `pq_data` with a 32-byte key, and 2516
bytes of calldata. sys-asm has 1894, 72, 36 and 2014. The specification follows sys-asm.

Generated, from the repository root:

```sh
D=LeanXMSS/PQValidatorRegistrations; N=PQValidatorRegistrations; M=LeanXMSS.$N; E=.lake/packages/EquiVM/scripts
python3 $E/scaffold.py lean     --dir $D --contract $N --module $M
python3 $E/scaffold.py blocks   --dir $D --contract $N --module $M
python3 $E/bytecode_report.py $D --name $N --output $D/$N.report.md
python3 $E/proof_skeleton.py    --dir $D --contract $N --module $M   # then section 7
python3 $E/scaffold.py difftest --dir $D --contract $N --module $M --no-register
python3 $E/scaffold.py check    --dir $D --contract $N --module $M   # 8 ok lines
```

`PQValidatorRegistrations.abi.json` is `[]`: there is no selector.

## 2. Differential run

`LeanXMSS/RegistrationTest.lean` runs EquiVM's comparison (`Stele.DiffTest.runCase`, which
compares results, return data and storage with the cases of `runtimeRefinementFor`) on cases
the suite's generator cannot make, for both registration contracts:

```
lake env lean --run LeanXMSS/RegistrationTest.lean 50
PQValidatorRegistrations: 277 targeted cases, 277 pass (172 successful, 2 sequences), 0 fail
PQBuilderRegistrations: 273 targeted cases, 273 pass (168 successful, 2 sequences), 0 fail
generated cases (seed 2026, 50 per family):
PQValidatorRegistrations: 225 cases: 156 agree (46 successful), 1 disagree, 0 stuck, 68 EVM out of gas, 0 spec out of fuel
  successful/cases: constructor 25/25, stray 9/100, () 12/100
PQBuilderRegistrations: 225 cases: 158 agree (51 successful), 3 disagree, 0 stuck, 64 EVM out of gas, 0 spec out of fuel
  successful/cases: constructor 25/25, stray 16/100, () 10/100
```

- **Requests that register.** evmlean's `CHAINID` is the constant 1, and the proof-of-possession
  vectors of leanxmss-evm-verifier are for chain `0x7a69`. So
  [vectors/sign_pop.py](../vectors/sign_pop.py) signs new ones for chain 1, with a
  leanXMSS key over leaf 0 only, from the specification (`../Verifier/SpecSyntax.lean`), with a Keccak of
  its own (checked against `POP_DOMAIN`). It checks each signature with its own `verify`; the
  run checks them on the bytecode, where they register. Two per contract, in
  [vectors/requests.txt](../vectors/requests.txt).
- **Targeted cases**, each with its expected outcome (at an excess near `2^256` the fee loop may
  not end within the gas, and running out of gas is then accepted): the fee getter at 8 excesses
  × 5 counts,
  with and without value and in static mode; calldata of 1, 32, 2013 and 2015 bytes; each request
  at six storage states (pre-fork, disabled, zero excess, an excess above the target, a queue at
  `2^64 - 2`), with the fee, the fee plus 3, the fee minus 1 and in static mode; each request with
  one byte changed in the BLS key, the leanXMSS key (root, parameter), the leaf index (low and high
  byte), the randomizer, a chain value and the last sibling (all revert), and in the 36 unsigned
  bytes of `pq_data` (registers); the builder's requests (wrong size); system calls on queues of
  0, 1, 3, 4, 0 (head = tail = 7), 1024, 1025 and 1090 items, at seven excess/count pairs, with
  and without calldata, and in static mode; and per request, a sequence request → system call →
  fee getter from the EVM's post-states, where the system call must return
  `caller ‖ input[0 : 120]`. Queue words are dirty where the record does not read them (the high
  12 bytes of the address word, the low 8 bytes of the last word).
- **Generated cases** (the suite's families, `SYSTEM_ADDRESS` among the callers). Their random
  storage does not keep `storageWF`: the four disagreements (one validator, three
  builder) are system calls on such storage. The EVM returns three records (420 or 312 bytes), or
  halts at its first write in static mode, and the specification reverts. On the system path the
  specification can only revert at the bounds check of `queue[head + i]` (every operation there
  is a `uint256(…)`, with no `require` and no division), so `head + i ≥ 2^64`, which `storageWF`
  excludes. They are the case section 6 is about, not a finding. The cases out of gas are the fee
  loop at a random excess near `2^256`. The run takes about 75 minutes, most of it in those
  loops, interpreted.

## 3. The specification

There is no Solidity of this contract. `SpecSyntax.lean` is written from EIP-8483's pseudocode,
with sys-asm's sizes, and from the bytecode where the two differ. Its functions are the EIP's:

| Specification | EIP-8483 | Bytecode |
|---|---|---|
| `fallback` | the three code paths of "PQ registration request contract" | the dispatch on `CALLER` and `CALLDATASIZE` |
| `addRequest` | `add_pq_registration_request`, `valid_proof_of_possession` | `handle_input` |
| `getFee` | `get_fee` | pc 27–189 |
| `fakeExponential` | `fake_exponential` | `fake_expo.eas` |
| `processRequests` | `process_pq_registration_requests` | `read_requests` … `RETURN` |
| `dequeue` | `dequeue_pq_registration_requests` | `read_requests` … `reset_queue` |
| `updateExcess` | `update_excess` | `update_excess` … `store_excess` |
| `verify`, `leafIndex`, … | `leanxmss_verify`, `signature_index` | `%LeanXmssVerify`, the leaf check |

**The verifier is shared.** `verify` and the eleven functions it calls, and the constants they
use, are those of `../Verifier/SpecSyntax.lean` (`LeanXmssReference.sol`), copied without change: a
contract cannot call a function it does not declare. `SpecChecks.lean` checks that the copy is
identical (`verifierFunctions_eq`, `verifierConstants_eq`, by `rfl`), so the lemmas of the
leanXMSS refinement about `verify` apply here.

**Constants.** The sizes are named and derived as in the Geas source: `XMSS_PUBKEY_OFFSET =
BLS_PUBKEY_LENGTH`, `SIGNED_LENGTH = XMSS_PUBKEY_OFFSET + KEY_LENGTH`, `INPUT_SIZE =
BLS_PUBKEY_LENGTH + PQ_DATA_LENGTH`, `REQUEST_SIZE = INPUT_SIZE + SIGNATURE_LENGTH`, the excess
markers are `2 ** 256 - 1` and `2 ** 256 - 2`, and `POP_DOMAIN` is
`keccak256("leanXMSS registration proof of possession v1")`, as in the EIP.
`SpecChecks.lean` checks that they evaluate to the bytecode's numbers (`constantValues_eq`) and
that `POP_DOMAIN` is the word the bytecode pushes at pc 231 (`popDomain_eq`). Two numbers stay
literals: the queue's length in its type (the notation takes a numeral there), and the 32-byte
word offsets of the stores (0, 32, 64, 96), which are the bytecode's `CALLDATALOAD`s.

**Storage** is the queue of EIP-7251 written as solc storage, not as raw slots:

```
uint256 excess;            // slot 0
uint256 count;             // slot 1
uint256 queueHead;         // slot 2
uint256 queueTail;         // slot 3
Registration[2^64] queue;  // slots 4 + 5 i … 8 + 5 i
struct Registration { uint256 sourceAddress; bytes32 word1; bytes32 word2; bytes32 word3; bytes32 word4; }
```

Every field is a whole word, because the bytecode writes and reads whole words. An `address`
field would be packed, with a read-modify-write that keeps the high 12 bytes; the bytecode
`SSTORE`s `CALLER` as a word, so the field is `uint256` and holds `uint256(uint160(msg.sender))`,
and the record reads it back as `bytes20(uint160(…))`, its low 20 bytes, as the bytecode's `SHL 96`
does. `bytes24`
would be stored in the low bytes; the bytecode keeps `pq_data[48 : 72]` in the high 24 bytes, so
`word4` is `bytes32` and the record takes `bytes24(word4)`. Reads therefore agree on any word in
storage, and the precondition (section 6) is only about the queue indices.

Where the specification follows the bytecode instead of the EIP pseudocode:

- **Sizes.** 72 bytes of `pq_data`, a 36-byte key at `pq_data[0 : 36]`, a 1894-byte signature,
  2014 bytes of calldata, 140-byte records, and the fifth word `pq_data[48 : 72] ‖ 0^8` (the EIP
  has `pq_data[48 : 64]`).
- **Order.** The bytecode computes the fee (and reverts while the queue is disabled) before it
  looks at the calldata size; the EIP's `get_fee` is called in the two paths. Both revert on the
  same inputs; the specification has the bytecode's order: `getFee` first in the `fallback`.
- **The leaf.** `valid_proof_of_possession` is `signature_index(signature) == 0 and verify(…)`.
  The bytecode checks the leaf first, as the four bytes `calldata[120 : 124]` (`>> 224`), before
  computing the message. The specification has `require(leafIndex(…) == 0)` before the message
  and `verify`. `leafIndex` is little-endian and the bytecode reads big-endian, which agree on
  zero.
- **Message.** `keccak256(POP_DOMAIN ‖ chain_id ‖ input[0 : 84]) ‖ 0^4`. The EIP has no padding
  (its message was 32 bytes); the bytecode passes `msg_lo = 0` (pc 280–286).
- **Wrapping.** Every operation that wraps in the bytecode is `uint256(…)` in the specification:
  the excess plus the count over the target, the sums and products of `fake_exponential`, the
  count plus one, the tail plus one, `tail - head`, `head + i`, the previous excess plus the count.
- **Results.** A request returns no data (`STOP`): the `fallback` returns `bytes("")`. The fee
  getter returns the fee as a word; the system call the records concatenated.
- **The log.** `LOG0` of `caller ‖ input[0 : 120]` after the five stores and before the tail
  write: `emit Registered(abi.encodePacked(address(msg.sender), bytes(input[0 : 120])))`, an
  `anonymous` event. Stele evaluates the arguments and halts in static mode, as the EVM does, but
  does not model the log, so the refinement does not check its data (section 5).

## 4. Audit against the bytecode

Every block of `PQValidatorRegistrations.report.md` was walked against the specification.

| pc | Bytecode | Specification |
|---|---|---|
| 0–26 | `CALLER == SYSTEM_ADDRESS`, jump to 1037 | `if (msg.sender == SYSTEM_ADDRESS)` |
| 27–67 | `SLOAD 0`, `== INHIBITOR` → revert | `getFee`: `e = excess; require(e != EXCESS_INHIBITOR)` |
| 68–105 | `== PRE_FORK` → 179 | `if (e == EXCESS_PRE_FORK) return PRE_FORK_FEE` |
| 106–127 | `SLOAD 1`, `count > 512` → `excess + (count - 512)` (wrapping `ADD`) | `if (c > TARGET_PER_BLOCK) e = uint256(e + (c - TARGET_PER_BLOCK))` |
| 128–178 | `fake_expo.eas` with factor 1, denominator 17 | `fakeExponential(MIN_FEE, e, FEE_UPDATE_FRACTION)`, the same wrapping `MUL`, `ADD` and `DIV` |
| 179–188 | `PUSH7 500000000000000` | `return PRE_FORK_FEE` |
| 189–197 | `CALLDATASIZE == 2014` → 214 | `if (input.length == REQUEST_SIZE)` |
| 198–213 | `CALLDATASIZE` ≠ 0 → revert; `CALLVALUE` ≠ 0 → revert; `RETURN` of the fee word | `require(input.length == 0); require(msg.value == 0); return abi.encodePacked(uint256(fee))` |
| 214–220 | `CALLVALUE < fee` → revert | `require(msg.value >= fee)` |
| 221–230 | `CALLDATALOAD(120) >> 224` ≠ 0 → revert | `require(leafIndex(input[120 : 2014]) == 0)` |
| 231–280 | `%ProofMessage`: `POP_DOMAIN`, `CHAINID`, `CALLDATACOPY` of 84 bytes, `KECCAK256` of 148; `msg_lo = 0` | `digest = keccak256(abi.encodePacked(POP_DOMAIN, block.chainid, input[0 : 84]))`, `message = digest ‖ bytes4(0)` |
| 281–954 | `%LeanXmssVerify(48, 120, @revert)`: the blocks of `../Verifier/HANDOFF.md` section 4 at the key offset 48 and the signature offset 120 | `verify(input[48 : 84], message, input[120 : 2014])`, `require(accepted)` |
| 955–963 | `SLOAD 1`, `+ 1`, `SSTORE 1` | `count = uint256(count + 1)` |
| 964–973 | `SLOAD 3`, `5 tail + 4` | `tail = queueTail`; the slot of `queue[tail]` |
| 974–1013 | five `SSTORE`s: `CALLER`, `CALLDATALOAD(0)`, `(32)`, `(64)`, `(96) >> 64 << 64` | `queue[tail].sourceAddress = uint256(uint160(msg.sender))`, `word1 = bytes32(input[0 : 32])`, `word2`, `word3`, `word4 = bytes32(input[96 : 120] ‖ bytes8(0))` |
| 1014–1029 | `CALLER << 96` at 0, `CALLDATACOPY` 120 bytes to 20, `LOG0` of 140 bytes | `emit Registered(…)` |
| 1030–1036 | `SSTORE 3` of `tail + 1`, `STOP` | `queueTail = uint256(tail + 1)`, `return bytes("")` |
| 1037–1061 | `SLOAD 3`, `SLOAD 2`, `tail - head`, `min(·, 1024)` | `dequeue`: `tail`, `head`, `n = uint256(tail - head)`, `if (n >= MAX_PER_BLOCK) n = MAX_PER_BLOCK` |
| 1062–1136 | the loop: five `SLOAD`s of item `head + i` at `140 i` in memory (`SHL 96` of the first) | `requests = bytes.concat(requests, bytes20(uint160(sourceAddress)), word1, word2, word3, bytes24(word4))` |
| 1137–1165 | `head + n == tail`: both 0, else `SSTORE 2` | `if (newHead == tail) { queueHead = 0; queueTail = 0; } else queueHead = newHead` |
| 1166–1171 | `CALLDATASIZE` ≠ 0 → 1247 | `updateExcess`: `if (input.length != 0)` |
| 1172–1246 | `SLOAD 0`, `SLOAD 1`; excess ≥ `PRE_FORK` → 0; sum > 512 → sum − 512; else 0 | `previous`, `added`; `if (previous < EXCESS_PRE_FORK)`, `sum = uint256(previous + added)`, `if (sum > TARGET_PER_BLOCK) next = sum - TARGET_PER_BLOCK` |
| 1247–1280 | `INHIBITOR` | `excess = EXCESS_INHIBITOR` |
| 1281–1292 | `SSTORE 0`, `SSTORE 1` of 0, `RETURN` of `140 n` bytes | `excess = next`; `count = 0`; `return requests` |
| 1293–1296 | `REVERT(0, 0)` | every `require` |

Checked in particular:

- **Storage order.** Every `SLOAD` and `SSTORE` has its read or write in the specification, in
  the same order, at the same slot: solc's layout puts `queue[i].field_k` at `4 + 5 i + k`, which
  is the bytecode's `4 + 5 i` (`PUSH1 5, MUL, PUSH1 4, ADD`) plus the `k` increments. The one
  exception is the order of two reads: the bytecode reads `queueTail` before `queueHead` in the
  system call, and so does the specification. Reads that the bytecode skips (the excess and the
  count when the calldata is not empty) are skipped by the specification too.
- **Records.** The memory record of item `i` is `140 i … 140 i + 140`: a 32-byte `MSTORE` of
  `addr << 96` whose 12 zero bytes the next `MSTORE` covers, three words, and the fifth word,
  whose 8 low bytes land at the start of the next record (overwritten by its first `MSTORE`) or
  past the `140 n` returned bytes. So the returned bytes are the concatenation, for any words in
  storage.
- **Static mode.** The first state-changing opcode of the request path is `SSTORE 1` (pc 963),
  after the fee, the size, the value and the proof; the specification's first write is
  `count = …`, after the same checks. The system path's first is `SSTORE 2` or `3`
  (`queueHead = …`). The fee getter writes nothing.
- **Environment.** `CALLER` (dispatch, the source address, the log), `CALLVALUE` (fee check, fee
  getter), `CHAINID` (message), `CALLDATASIZE`. The system call ignores `CALLVALUE`; the
  `fallback` is `payable` and only the fee getter checks the value. No `ORIGIN`, `TIMESTAMP`,
  `NUMBER`, `GAS`, call or create.
- **Arithmetic.** See *Wrapping* in section 3. The two `DIV`s: by `17 i`, which is zero only when
  `i ≡ 0` modulo `2^256` (unreachable: `i` starts at 1 and the loop would need `2^256` turns), and
  by 17. The specification's `/` reverts on zero, which the bytecode cannot reach.
- **Memory.** No statement models it. `%ProofMessage` writes `0 … 0x94`, the verifier
  `0 … 0x636`, the log record `0 … 140`, the system call `0 … 140 n + 32`.

No finding is left open.

## 5. For the proving session

- **Theorems.** `Correct.lean` has

  ```lean
  theorem pqValidatorRegistrationsCorrect :
      runtimeRefinementWithWF storageWF noGasBound config pqValidatorRegistrationsBytecode contract
  theorem pqValidatorRegistrationsContractCorrect :
      contractRefinementWF storageWF noGasBound config pqValidatorRegistrationsCreationBytecode contract
  ```

  both proved from the stubs. The runtime one is the case split of the dispatch (caller, then
  size) over the four theorems of `Fallback.lean` (stubs at hand-off, proved since: section 8):
  `…SystemCallBody`, `…RequestBody`, `…FeeGetterBody`, `…OtherSizeBody`. The constructor
  (`Constructor.lean`, proved since) stores `EXCESS_PRE_FORK` at slot 0 and returns the runtime: the
  generated `typedConstructorRefinement` statement fits it as it is.
- **The generated files.** `Selectors.lean` is an empty table and `Dispatch.lean` has no lemma.
  `Common.lean` is generated, with `storageWF`, `slotWord` and `systemAddress` added at its end;
  its `transitions_eq` warns that its `simp` does nothing. `Correct.lean` replaces the generated
  one, whose case split is over selectors.
- **Dispatch.** As in the leanXMSS refinement, every calldata reaches the `fallback`, its argument
  is the calldata, and it returns raw bytes. `../Verifier/SpecModel.lean` proves that for the verifier's
  contract (`dispatch_fallback`, `fallbackCallargs_eq`, `fallbackReturnConvention_eq`, and
  `returnDataEquiv.rawBytes` in `../Verifier/Correct.lean`); the same proofs apply here.
- **Reuse.** `verifierFunctions_eq` puts the leanXMSS lemmas about `verify` in reach. The bytecode
  half reads the key at calldata offset 48 and the signature at 120 instead of 0 and 72, with the
  message from the stack instead of calldata, and memory that is not zero
  (`leanxmss_validator_test` is sys-asm's wrapper for exactly that, and `leanxmss.eas` states that
  the verifier does not need zero memory). `../Verifier/BytecodeModel.lean`'s `Model.verifies` is stated on
  1966 bytes of calldata; `Model.accepts` is the part about the three fields, which the bytecode
  half here needs at the new offsets. The block summaries are generated for this bytecode;
  the verifier's blocks have the same shapes at other pcs.
- **Expected to be hard.**
  - *The system call loop* against the specification's `for`: the invariant relates memory
    `0 … 140 i` to `requests`, through the overlapping `MSTORE`s of section 4.
  - *`fake_exponential`*: a `while` with wrapping arithmetic on both sides, the same operations;
    the loop runs until `accum` is zero, which for a large excess can take many turns (or never
    end, on the bytecode side as on the specification side, which the `outOfGas` case covers).
  - *Storage slots.* The specification's `queue[k].word_j` resolves through solc's layout to
    `4 + 5 k + j` with `k < 2^64`; the bytecode's slot is `(4 + 5 k + j) mod 2^256`, equal under
    `storageWF`.
  - *Static mode* on the request path: both halt at the first write, after the proof.
- **A limit of the executable semantics.** `abi.encodePacked(address(uint160(w)))` and
  `abi.encodePacked(uint160(w))` are type errors in Stele's packed encoding (the differential run
  found the first in an earlier draft of `dequeue`). `bytes20(uint160(w))` is the same 20 bytes
  and evaluates, so the specification has that. `abi.encodePacked(address(msg.sender), …)` in the
  `emit` evaluates.
- **Not checked.** The log's data (Stele does not model events; the differential run does not
  compare logs either). Out of gas.

## 6. Gas bound and storage precondition

**Gas: `noGasBound`.** No `GAS`, no call, and every memory offset is bounded independently of
the starting gas (below `0x636` in the request path, `140 · 1024 + 32` in the system call).

**Storage: `storageWF`** (`Common.lean`): `queueHead ≤ queueTail < 2^64`, the words at slots 2 and
3 as numbers.

- *Why.* The bytecode's slot for item `k` is `4 + 5 k` modulo `2^256`, unchecked; past
  `(2^256 - 4) / 5` it wraps onto slots 0–3. No declaration aliases those, and an index past the
  declared length reverts in Stele. With `tail < 2^64` every index the request path uses
  (`tail`) is below `QUEUE_CAPACITY = 2^64`; with `head ≤ tail`, `tail - head` does not wrap and
  every index the system call uses (`head + i < tail`) is below it too.
- *Kept.* A system call keeps it (the new head is at most the tail, or both are 0). A request
  keeps it unless `queueTail` was `2^64 - 1`. The deployed contract starts at `0, 0`.
  `PostState.lean` proves the three. So the
  precondition fails only after `2^64 - 1` requests. Each runs the verifier (103 `KECCAK256`s)
  and changes the count and the tail, so it takes over 10,000 gas, and `2^64` of them more than
  `10^23` gas, which no chain reaches.
- *Not needed* on any other slot: reads and writes of the queue words are whole words, the excess
  and the count take every value (with the bytecode's wrapping).

`QUEUE_CAPACITY` can be raised up to `⌊(2^256 - 4) / 5⌋` without changing anything else.

## 7. Deviations from `Misc/scaffold-prompt.md`

- **Step 1.** No `scaffold.py compile`: the bytecode is assembled by geas and pinned with its
  sources (section 1). `scaffold.py all` was run as its `lean`, `blocks`, `difftest` and `check`
  parts.
- **Steps 3–4.** No `sol2stele.py`: there is no Solidity. `SpecSyntax.lean` was written by hand
  from the EIP, the bytecode, and `../Verifier/SpecSyntax.lean`, and has no hole.
- **Step 5.** `proof_skeleton.py --wf` is only for Vyper. The skeleton was generated without it;
  `storageWF` was added to `Common.lean`, `Correct.lean` was replaced to state the refinement
  with it, and `Fallback.lean` holds the per-path stubs. `SpecChecks.lean` is new.
- **Step 7.** The suite's generator makes at most 100 bytes of calldata and random storage, so
  `RegistrationTest.lean` adds the cases of section 2. `scaffold.py difftest` was run with
  `--no-register`, as for the verifier, and `SYSTEM_ADDRESS` and the contract's fees were added
  to the generated `DiffTarget.lean`'s callers and words.

## 8. The proof

Both theorems of `Correct.lean` are proved, with no unproved step and no new axiom. Each path of `Fallback.lean`
is a `*Path` theorem that joins a bytecode trace (`Trace*`) and a run of the specification
(`Source*`) over a shared model (`*Model`, `Req*`), through `refine_oog`/`refine_rev`/
`refine_ret`/`refine_static` (`PathFee.lean`, `PathRequest.lean`).

| Path | Joined in | Bytecode | Specification | Shared |
|---|---|---|---|---|
| fee (all other callers) | `PathFee.fee_split` | `TraceFee` | `SourceFee`, `SourceStorage` | `FeeModel` |
| fee getter, other sizes | `PathFee` | block summaries | `SourceFallback` | |
| request | `PathRequest` | `TraceRequest`, `TraceV*` (verifier at 231–955) | `SourceRequest`, `SourceReqTail`, `SourceVerifier` | `VerifyModel`, `ReqModel`, `ReqLeaf` |
| system call | `PathSystem` | `TraceSystem` | `SourceSystem`, `SourceSystemStorage` | `SourceSystemModel` |
| constructor | `Constructor` | `CreationBlocks_001` | | |

- *The fee.* Both sides iterate `fstep` (`FeeModel.lean`) on the same words. If the accumulator
  is not zero within `g` turns the bytecode runs out of gas (each turn costs 87); otherwise both
  return `feeOf e n` for the first `n` where it is zero.
- *The request.* `reqMap` (`ReqModel.lean`) is the account map block 955 leaves, by definition;
  `SourceReqTail.addTail_ok` shows the specification's stores leave the same. The leaf check is
  `leafZero` on both sides (`ReqLeaf.lean`); the verifier's message is `vMsg`, and the verifier's
  input `vInput` (`VerifyModel.lean`).
- *Static mode.* Both sides halt at the first store (block 955 / `count = …` on the request path,
  1147/1155 / `dequeue`'s stores on the system path).
- Contract-independent lemmas are tagged `-- LIBRARY CANDIDATE`.
