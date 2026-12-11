# PQBuilderRegistrations — hand-off from the scaffolding session

The EIP-8483 contract for registrations of post-quantum material for builders, in Geas, from
[ethereum/sys-asm#60](https://github.com/ethereum/sys-asm/pull/60). It is the validator contract
with other constants, and so is its scaffold: everything in
[`../PQValidatorRegistrations/HANDOFF.md`](../PQValidatorRegistrations/HANDOFF.md) holds here
with the differences below, and this note only lists those.

## 1. Compiler settings and provenance

| | |
|---|---|
| Bytecode | `bytecode/pq_builder_registrations/main.hex` (runtime, 1275 bytes) and `ctor.hex` (creation, 1320 bytes) of sys-asm#60 at `fa4dbd67441bbf3ef0dacccb1dbc3b3759b3bb1a` |
| Sources | `src/pq_builder_registrations/main.eas` and `ctor.eas`, with `src/common/fake_expo.eas` and `src/common/leanxmss.eas` |
| Assembler | geas v0.3.3, `#pragma target "prague"` |

```sh
cd LeanXMSS/PQBuilderRegistrations/contracts/sys-asm
geas -a -no-nl src/pq_builder_registrations/main.eas | cmp - bytecode/pq_builder_registrations/main.hex
geas -a -no-nl src/pq_builder_registrations/ctor.eas | cmp - bytecode/pq_builder_registrations/ctor.hex
```

This contract's sources and bytecode are the same at `a38d73bc` (the leanXMSS refinement's pin)
and at `fa4dbd67`. The generators were run as in the validator's section 1, with
`N=PQBuilderRegistrations`; `scaffold.py check` prints 8 `ok` lines.

The EIP text (ethereum/EIPs#12609 at `d64c79bc`) has a 32-byte `pq_data`, a 2404-byte signature
and 2484 bytes of calldata; sys-asm has 36, 1894 and 1978.

## 2. Differential run

The same run as the validator's (`lake env lean --run LeanXMSS/RegistrationTest.lean 50`), with
the two builder requests of `../vectors/pop/requests.txt`. There is no unsigned part of
`pq_data` to change, and the validator's requests are the wrong size here. The sequence checks
that the system call returns `caller ‖ input[0 : 84]`. The disagreements of the generated cases
are system calls on storage that breaks `storageWF`, as for the validator (its section 2).

```
PQValidatorRegistrations: 277 targeted cases, 277 pass (172 successful, 2 sequences), 0 fail
PQBuilderRegistrations: 273 targeted cases, 273 pass (168 successful, 2 sequences), 0 fail
generated cases (seed 2026, 50 per family):
PQValidatorRegistrations: 225 cases: 156 agree (46 successful), 1 disagree, 0 stuck, 68 EVM out of gas, 0 spec out of fuel
  successful/cases: constructor 25/25, stray 9/100, () 12/100
PQBuilderRegistrations: 225 cases: 158 agree (51 successful), 3 disagree, 0 stuck, 64 EVM out of gas, 0 spec out of fuel
  successful/cases: constructor 25/25, stray 16/100, () 10/100
```

## 3. The specification

`SpecSyntax.lean` is the validator's with these differences, which are EIP-8483's
("Builder PQ registration request contract") at sys-asm's sizes:

| | Validator | Builder |
|---|---|---|
| `pq_data` | 72 bytes, the key is `pq_data[0 : 36]` | 36 bytes, the key |
| `INPUT_SIZE`, `REQUEST_SIZE` | 120, 2014 | 84, 1978 |
| Record | 140 bytes | 104 bytes |
| Item | five words; the last `pq_data[48 : 72] ‖ 0^8` | four words; the last `pq_data[16 : 36] ‖ 0^12` (`CALLDATALOAD(64) >> 96 << 96`) |
| `TARGET_PER_BLOCK` | 512 | 2 |
| Signature | `input[120 : 2014]` | `input[84 : 1978]` |

`MAX_PER_BLOCK` (1024), the fees, the fee fraction, the storage slots and the excess markers are
the same. The message is the same: `keccak256(POP_DOMAIN ‖ chain_id ‖ input[0 : 84]) ‖ 0^4`, which
here is the whole input (`pq_data` is all signed). `SpecChecks.lean` checks the verifier copy, the
constants (`PQ_DATA_LENGTH = 36`, so `INPUT_SIZE = 84` and `REQUEST_SIZE = 1978`) and
`POP_DOMAIN` (pushed at pc 229) as for the validator.

## 4. Audit against the bytecode

The blocks are the validator's, 22 bytes shorter: the item has one `SSTORE` and one `SLOAD` fewer,
and the offsets and constants of the table above. Walked in the same way, with no finding.

| pc | Bytecode | Specification |
|---|---|---|
| 106–125 | `count > 2` → `excess + (count - 2)` | `getFee` with `TARGET_PER_BLOCK = 2` |
| 187–195 | `CALLDATASIZE == 1978` | `if (input.length == REQUEST_SIZE)` |
| 219–228 | `CALLDATALOAD(84) >> 224` ≠ 0 → revert | `require(leafIndex(input[84 : 1978]) == 0)` |
| 229–278, 279–952 | `%ProofMessage`, `%LeanXmssVerify(48, 84, @revert)` | the message; `verify(input[48 : 84], message, input[84 : 1978])` |
| 953–1026 | count; `4 tail + 4`; four `SSTORE`s, the last `CALLDATALOAD(64) >> 96 << 96`; `LOG0` of 104 bytes; tail | `addRequest`: `word3 = bytes32(input[64 : 84] ‖ bytes12(0))`, `emit`, `queueTail` |
| 1027–1116 | the loop over four words at `104 i`, `4 (head + i) + 4` | `dequeue`: `…, word2, bytes20(word3)` |
| 1197–1206 | `sum > 2` | `updateExcess` with `TARGET_PER_BLOCK = 2` |
| 1259–1270 | `RETURN` of `104 n` bytes | `return requests` |
| 1271–1274 | `REVERT(0, 0)` | every `require` |

The last word of a record is written with 12 bytes past it, which land at the start of the next
record (overwritten by its first `MSTORE`) or past the `104 n` returned bytes.

## 5. For the proving session

As for the validator: `Correct.lean` (`pqBuilderRegistrationsCorrect`,
`pqBuilderRegistrationsContractCorrect`) is proved from the four theorems of `Fallback.lean` and
the constructor (stubs at hand-off, proved since: section 8). The verifier runs with the key at 48 and the signature at 84
(`leanxmss_builder_test` is sys-asm's wrapper for those offsets).

## 6. Gas bound and storage precondition

`noGasBound`, and `storageWF` as for the validator: `queueHead ≤ queueTail < 2^64`. The slot of
item `k` is `4 + 4 k` modulo `2^256` in the bytecode, and solc's layout of the four-word
`Registration[2^64]` from slot 4.

## 7. Deviations from `Misc/scaffold-prompt.md`

The validator's.

## 8. The proof

Both theorems of `Correct.lean` are proved, with no unproved step and no new axiom. The proof is
the validator's (`../PQValidatorRegistrations/HANDOFF.md`, section 8), file for file, with:

- the pcs of this bytecode (the same blocks, shifted: 189 → 187, 231 → 229, 955 → 953, 1062 →
  1052, …);
- `TARGET_PER_BLOCK = 2` in the fee (`feeEW`) and in `updateExcess`;
- requests of 1978 bytes, the signature at calldata 84: `vInput cd = cd[48:84] ‖ vMsg cd ‖
  cd[84:1978]` (`VerifyModel.lean`), the leaf index at bytes 84 .. 87 (`ReqLeaf.lean`), and the
  verifier's signature loads 36 bytes lower (`TraceV*`: `vIn_sl` for the key, `vIn_slS` for the
  signature);
- four-word records: `reqMap` (`ReqModel.lean`) has the six stores of block 953, `word3` is
  `input[64:84] ‖ 0^12` (`SourceReqTail.lean`), and the system call returns 104-byte records
  (`SourceSystemModel.lean`, `TraceSystem.lean`);
- the runtime of 1275 bytes in the constructor.
