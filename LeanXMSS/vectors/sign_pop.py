"""Proofs of possession for the registration contracts, on chain 1.

    python3 -I LeanXMSS/vectors/sign_pop.py > LeanXMSS/vectors/requests.txt

The test vectors of `ethereum/leanxmss-evm-verifier` (`leanxmss_pop.json`) are for chain 0x7a69,
and evmlean's `CHAINID` is 1, so none of them registers in the differential run.  This signs new
ones with a leanXMSS key over the single leaf 0: random chain starts, their ends hashed three
times, the leaf, random siblings for the 32 levels and the root they reach.  The randomizer is
searched until the digest of the message is a codeword.  Everything follows the specification,
`LeanXMSS/Verifier/SpecSyntax.lean`; the script checks each signature with its own copy of `verify`, and
the differential run checks it on the bytecode.

Each output line is `<name> <bls_pubkey hex> <pq_data hex> <signature hex>`.  The randomness is
seeded, so the output is the same on every run.
"""
import multiprocessing
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from keccak import keccak256  # noqa: E402

N, CHAINS, TARGET_SUM, HEIGHT = 18, 72, 147, 32
FRAME = bytes.fromhex("001a6c65616e584d53533a6e31383a6833323a773476373254313437")
POP_DOMAIN = keccak256(b"leanXMSS registration proof of possession v1")
CHAIN_ID = 1

def be32(x): return x.to_bytes(4, "big")
def adrs(typ, keypair, w2, w3): return b"\x00" + bytes(8) + bytes([typ]) + be32(keypair) + be32(w2) + be32(w3)
def th(p, a, payload): return keccak256(p + a + payload)[:N]
def digest(r, p, root, message, e): return keccak256(r + p + root + FRAME + message + be32(e))[:N]
def digits(d): return [(d[i // 4] >> (6 - 2 * (i % 4))) & 3 for i in range(CHAINS)]
def step(p, e, i, pos, v): return th(p, adrs(0, e, i, pos), v)

def fold(p, e, leaf, path):
    node = leaf
    for level in range(HEIGHT):
        sib = path[N * level:N * level + N]
        a = adrs(2, 0, level + 1, e >> (level + 1))
        node = th(p, a, sib + node if (e >> level) & 1 else node + sib)
    return node

def verify(pk, message, sig):
    root, p = pk[:N], pk[N:]
    e = int.from_bytes(sig[:4], "little")
    r, values, path = sig[4:22], sig[22:1318], sig[1318:1894]
    x = digits(digest(r, p, root, message, e))
    ends = b""
    for i in range(CHAINS):
        v = values[N * i:N * i + N]
        for pos in range(x[i], 3):
            v = step(p, e, i, pos, v)
        ends += v
    leaf = th(p, adrs(1, e, 0, 0), ends)
    return sum(x) == TARGET_SUM and fold(p, e, leaf, path) == root

def search(args):
    """The first counter in `[start, start + count)` whose randomizer gives a codeword."""
    seed, p, root, message, start, count = args
    for k in range(start, start + count):
        r = keccak256(seed + k.to_bytes(8, "big"))[:N]
        if sum(digits(digest(r, p, root, message, 0))) == TARGET_SUM:
            return k
    return None

def keygen(rng):
    p = rng.randbytes(N)
    starts = [rng.randbytes(N) for _ in range(CHAINS)]
    chains = []
    for i, s in enumerate(starts):
        c = [s]
        for pos in range(3):
            c.append(step(p, 0, i, pos, c[-1]))
        chains.append(c)
    leaf = th(p, adrs(1, 0, 0, 0), b"".join(c[3] for c in chains))
    path = rng.randbytes(N * HEIGHT)
    root = fold(p, 0, leaf, path)
    return p, root, chains, path

def sign(pool, rng, p, root, chains, path, message):
    seed = rng.randbytes(32)
    chunk, start = 4096, 0
    while True:
        jobs = [(seed, p, root, message, start + j * chunk, chunk) for j in range(64)]
        found = [k for k in pool.map(search, jobs) if k is not None]
        if found:
            k = min(found)
            break
        start += 64 * chunk
    r = keccak256(seed + k.to_bytes(8, "big"))[:N]
    x = digits(digest(r, p, root, message, 0))
    values = b"".join(chains[i][x[i]] for i in range(CHAINS))
    return (0).to_bytes(4, "little") + r + values + path

def pop_message(bls, xmss_pk):
    return keccak256(POP_DOMAIN + CHAIN_ID.to_bytes(32, "big") + bls + xmss_pk) + bytes(4)

def main():
    rng = random.Random(8483)
    out = []
    with multiprocessing.Pool() as pool:
        # (name, length of pq_data): the validator's 72 bytes start with the key, the builder's
        # 36 are the key.  Two requests for each.
        for name, extra in [("validator0", 36), ("validator1", 36), ("builder0", 0), ("builder1", 0)]:
            p, root, chains, path = keygen(rng)
            pk = root + p
            bls = rng.randbytes(48)
            pq_data = pk + rng.randbytes(extra)
            sig = sign(pool, rng, p, root, chains, path, pop_message(bls, pk))
            assert len(sig) == 1894 and verify(pk, pop_message(bls, pk), sig), name
            out.append(f"{name} {bls.hex()} {pq_data.hex()} {sig.hex()}")
            print(f"signed {name}", file=sys.stderr)
    print("\n".join(out))

if __name__ == "__main__":
    main()
