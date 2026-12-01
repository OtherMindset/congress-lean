# Step 1-2: load data, verify core, compute admissible patterns, block constraints.
import json, os, sys
import numpy as np
from collections import Counter
OUT = '/home/claude/explore_count'
CL = '/home/claude/congress-lean/lean/kissing-numbers/D17_lower_5730/py/config.json'
RB = '/home/claude/congress-lean/lean/kissing-numbers/D17_lower_5730/rebuilt/py/config.json'
W = np.array([1]*16 + [2], dtype=np.int64)

def load(p):
    V = np.array(json.load(open(p))['V'], dtype=np.int64)
    return V

def check_kissing(V):
    G = (V*W) @ V.T
    d = np.diag(G).copy()
    np.fill_diagonal(G, -10**9)
    return set(d.tolist()), int(G.max()), len({tuple(r) for r in V.tolist()})

def is_block(r):
    return all(abs(x) == 2 for x in r)

def split(V):
    core = [tuple(r) for r in V.tolist() if not is_block(r)]
    blk = [tuple(r) for r in V.tolist() if is_block(r)]
    return core, blk

def mask(r):  # bit k set iff coordinate k negative (c_k = 1)
    return sum(1 << k for k in range(16) if r[k] < 0)

if __name__ == '__main__':
    res = {}
    VA, VB = load(CL), load(RB)
    for name, V in (('cohn_li', VA), ('rebuilt', VB)):
        n, mx, dist = check_kissing(V)
        print(name, 'rows', len(V), 'norms', n, 'max offdiag ip', mx, 'distinct', dist)
        res[name + '_check'] = dict(rows=len(V), norms=sorted(n), max_ip=mx, distinct=dist)
    cA, bA = split(VA); cB, bB = split(VB)
    sa, sb = {tuple(r) for r in VA.tolist()}, {tuple(r) for r in VB.tolist()}
    print('shared rows', len(sa & sb), 'core sizes', len(cA), len(cB), 'core identical', set(cA) == set(cB))
    print('block sizes', len(bA), len(bB), 'differences in block only', (sa ^ sb) <= (set(bA) | set(bB)))
    res.update(shared_rows=len(sa & sb), core_size=len(cA), core_identical=set(cA) == set(cB),
               sym_diff=len(sa ^ sb), diffs_all_in_block=(sa ^ sb) <= (set(bA) | set(bB)))
    core = np.array(sorted(cA), dtype=np.int64)
    # all 65536 sign patterns
    c = np.arange(1 << 16)
    bits = ((c[:, None] >> np.arange(16)) & 1).astype(np.int64)
    S = 2 * (1 - 2 * bits)  # 65536 x 16
    adm = {}
    for h in (2, -2):
        best = np.full(1 << 16, -10**9, dtype=np.int64)
        for i in range(0, len(core), 512):
            X = core[i:i+512]
            ip = S @ X[:, :16].T + 2 * h * X[:, 16][None, :]
            best = np.maximum(best, ip.max(axis=1))
        A = np.nonzero(best <= 36)[0].tolist()
        adm[h] = A
        print('height', h, 'admissible', len(A), 'max-ip histogram of admissible', Counter(best[A].tolist()))
    res['admissible_plus'] = len(adm[2]); res['admissible_minus'] = len(adm[-2])
    res['admissible_equal_sets'] = adm[2] == adm[-2]
    print('admissible sets equal at both heights:', adm[2] == adm[-2])
    # coset-of-linear-code structure
    for h in (2, -2):
        A = adm[h]; a0 = A[0]; K = sorted({a ^ a0 for a in A}); Ks = set(K)
        lin = all((x ^ y) in Ks for x in K[:64] for y in K)  # spot; full check below
        lin = all(((x ^ y) in Ks) for x in K for y in K[::7])
        wt = Counter(bin(x).count('1') for x in K)
        print('h', h, 'K closed under xor (sampled)', lin, 'weights', sorted(wt.items()))
    # full linearity check
    K = np.array(sorted({a ^ adm[2][0] for a in adm[2]}), dtype=np.int64)
    Kset = np.zeros(1 << 16, bool); Kset[K] = True
    full = bool(Kset[(K[:, None] ^ K[None, :]).ravel()].all())
    print('K linear (full check):', full, '|K|', len(K))
    res['K_linear'] = full
    res['K_weight_distribution'] = {str(k): v for k, v in sorted(Counter(bin(int(x)).count('1') for x in K).items())}
    # both admissible sets are cosets of the same K?
    res['minus_is_coset_of_same_K'] = bool(Kset[np.array(adm[-2]) ^ adm[-2][0]].all())
    res['plus_minus_same_coset'] = bool(Kset[adm[2][0] ^ adm[-2][0]])
    # Step 2: block-block inner products vs Hamming distance d
    # same height: 4(16-2d)+2*4 = 72-8d ; opposite: 64-16d... computed numerically
    rows = []
    rng = np.random.default_rng(1)
    for _ in range(20000):
        x, y = int(rng.integers(1 << 16)), int(rng.integers(1 << 16))
        d = bin(x ^ y).count('1')
        for hx, hy in ((2, 2), (2, -2)):
            vx = np.array([2*(1-2*((x >> k) & 1)) for k in range(16)] + [hx])
            vy = np.array([2*(1-2*((y >> k) & 1)) for k in range(16)] + [hy])
            rows.append((hx*hy > 0, d, int((vx*W) @ vy)))
    same = {d: ip for s, d, ip in rows if s}; opp = {d: ip for s, d, ip in rows if not s}
    assert all(same[d] == 72 - 8*d for d in same) and all(opp[d] == 56 - 8*d for d in opp)
    print('same height ip = 72-8d  -> compatible iff d>=5 ; opposite: ip = 56-8d -> compatible iff d>=3')
    res['blk_rule'] = 'same height: ip=72-8d, compatible iff d>=5; opposite heights: ip=56-8d, compatible iff d>=3 (verified on 40000 random pairs)'
    # Cohn-Li and rebuilt P,N
    for name, blk in (('cohn_li', bA), ('rebuilt', bB)):
        P = sorted(mask(r) for r in blk if r[16] == 2); N = sorted(mask(r) for r in blk if r[16] == -2)
        res[name + '_P'] = P; res[name + '_N'] = N
        print(name, '|P|', len(P), '|N|', len(N), 'P subset adm+', set(P) <= set(adm[2]), 'N subset adm-', set(N) <= set(adm[-2]))
    json.dump(dict(core=core.tolist(), adm_plus=adm[2], adm_minus=adm[-2]), open(OUT + '/data_core_adm.json', 'w'))
    json.dump(res, open(OUT + '/results_s1.json', 'w'), indent=1)
