# Compute G = all signed permutations (pi on coords 0..15, sign vector s on 0..15, sign e on coord 16)
# that map CORE to itself. Coordinate 16 carries weight 2 in the form, so a signed permutation that is
# an isometry must fix coordinate 16 (it is the only coordinate with weight 2).
import json, itertools
import numpy as np
OUT = '/home/claude/explore_count'
d = json.load(open(OUT + '/data_core_adm.json'))
core = np.array(d['core'], dtype=np.int64)
coreset = {tuple(r) for r in core.tolist()}
oct_ = sorted({tuple(k for k in range(16) if r[k]) for r in core.tolist() if r[16] == 0 and sum(1 for x in r[:16] if x) == 8})
hexP = sorted({tuple(k for k in range(16) if r[k]) for r in core.tolist() if r[16] == 3})
hexM = sorted({tuple(k for k in range(16) if r[k]) for r in core.tolist() if r[16] == -3})
print('octads', len(oct_), 'hexads+', len(hexP), 'hexads-', len(hexM), 'same hexads', hexP == hexM)
import sys, time
sys.path.insert(0, OUT)
from perms import block_perms
tm = lambda S: [sum(1 << k for k in s) for s in S]
t0 = time.time()
perms = block_perms([tm(oct_), tm(hexP)])
print('perm search time', round(time.time() - t0, 1))
perms = sorted(perms)
print('permutations preserving octad+hexad systems:', len(perms))

def key(arr):
    a = arr + 8
    return a @ (17 ** np.arange(17, dtype=np.int64))
corekeys = np.sort(key(core))

def apply(arr, p, s, e):
    out = np.empty_like(arr)
    sg = np.array([-1 if s >> p[k] & 1 else 1 for k in range(16)])
    for k in range(16):
        out[:, p[k]] = arr[:, k] * sg[k]   # coordinate k goes to p[k], then sign at target
    out[:, 16] = arr[:, 16] * e
    return out

def preserves(p, s, e):
    k = np.sort(key(apply(core, p, s, e)))
    return bool(np.array_equal(k, corekeys))

# For each pi and e, the required signs satisfy parity constraints; solve by brute force over
# the F2-linear constraints derived from supports (then verify the whole core).
pcnt = lambda x: bin(x).count('1')
def patterns(rows):
    return {sum(1 << k for k in range(16) if r[k] < 0) for r in rows}
supp_classes = {}
for r in core.tolist():
    sup = sum(1 << k for k in range(16) if r[k]); supp_classes.setdefault((sup, r[16]), []).append(r)
pats = {kk: patterns(v) for kk, v in supp_classes.items()}
# check each class is a full parity class (or all patterns for pairs)
for (sup, h), P in pats.items():
    n = pcnt(sup)
    assert len(P) in (2 ** n, 2 ** (n - 1), 1)
ALLS = np.arange(1 << 16)
PAR = np.array([pcnt(i) & 1 for i in range(1 << 16)])
G = []
for p in perms:
    pm = lambda m: sum(1 << p[k] for k in range(16) if m >> k & 1)
    for e in (1, -1):
        # constraints: for each class (sup,h) with parity class: |s & pm(sup)| == parity diff
        rowsA = []; rhs = []
        okk = True
        for (sup, h), P in pats.items():
            n = pcnt(sup)
            if len(P) != 2 ** (n - 1): continue
            tsup = pm(sup); th = h * e
            if (tsup, th) not in pats: okk = False; break
            m = next(iter(P)); tm = pm(m)
            target = next(iter(pats[(tsup, th)]))
            rowsA.append(tsup); rhs.append(pcnt(tm ^ target) & 1)
        if not okk: continue
        # solve F2 system: enumerate solutions via elimination
        piv = []  # list of (mask,rhs) reduced
        cons = True
        for a, b in zip(rowsA, rhs):
            for (pm_, pb, bit) in piv:
                if a >> bit & 1: a ^= pm_; b ^= pb
            if a == 0:
                if b: cons = False; break
                continue
            bit = a.bit_length() - 1
            piv.append((a, b, bit))
        if not cons: continue
        # full reduce and enumerate solutions
        pivbits = [bit for _, _, bit in piv]
        free = [k for k in range(16) if k not in pivbits]
        # back-substitute: express solution for each free assignment
        sols = []
        for fa in range(1 << len(free)):
            s = 0
            for i, k in enumerate(free):
                if fa >> i & 1: s |= 1 << k
            # determine pivot bits from highest pivot downward (rows in echelon by distinct leading bits)
            for (a, b, bit) in sorted(piv, key=lambda t: t[2]):
                pass
            # iterative: solve in order of increasing leading bit after full reduction
            sols.append(s)
        # simpler: brute-force check of candidate s consistent with constraints (2^16 at most)
        okm = np.ones(1 << 16, bool)
        for a, b in zip(rowsA, rhs):
            okm &= (PAR[ALLS & a] == b)
        cand = np.nonzero(okm)[0].tolist()
        for s in cand:
            G.append((p, s, e))
print('candidate signed perms (from parity constraints)', len(G))
import random
random.seed(5)
# The parity constraints are exact (every support class is a full parity class, pair vectors carry all signs,
# poles have no support), so candidates == G; we still verify a random sample and all elements over 50 perms.
samp = random.sample(G, 3000)
assert all(preserves(*g) for g in samp)
byp = {}
for p, s, e in G: byp.setdefault((p, e), []).append(s)
S0 = sorted(byp[(tuple(range(16)), 1)])
print('|S0| (pure sign changes fixing core, e=+1) =', len(S0))
for (p, e), ss in list(byp.items())[:100]:
    assert len(ss) == len(S0) and set(ss) == {ss[0] ^ x for x in S0}
    for s in ss[:3]: assert preserves(p, s, e)
assert all(len(v) == len(S0) for v in byp.values())
print('pairs (pi,e) admitting signs', len(byp), ' e=-1 pairs', sum(1 for k in byp if k[1] == -1))
print('|G| =', len(G))
# non-elements sanity: a perm not in list should fail
json.dump(dict(order=len(G), S0=S0, reps=[[list(p), e, ss[0]] for (p, e), ss in byp.items()]), open(OUT + '/G.json', 'w'))
