# Explore structure of K, W4, candidate fibre subgroups H (RM(1,4) copies), quotient graph.
import json
import numpy as np
from collections import Counter
from itertools import combinations
OUT = '/home/claude/explore_count'
d = json.load(open(OUT + '/data_core_adm.json'))
A = d['adm_plus']; a0 = A[0]
K = sorted({a ^ a0 for a in A}); Ks = set(K)
pc = lambda x: bin(x).count('1')
W4 = [x for x in K if pc(x) == 4]
print('a0', a0, 'a0 in K?', a0 in Ks, '|W4|', len(W4))
# basis of K
def basis(vecs):
    B = []
    for v in vecs:
        w = v
        for b in B:
            w = min(w, w ^ b)
        if w:
            B.append(w); B.sort(reverse=True)
    return B
BK = basis(K); print('dim K', len(BK))
# subgroups H of order 32 with all nonzero weights in {8,16}: span of weight-8 words
W8 = [x for x in K if pc(x) == 8]
allones = (1 << 16) - 1
print('all-ones in K', allones in Ks)
# Find all 5-dim subspaces with weights in {0,8,16}: graph on W8 where x^y has weight 8 or 16 (i.e. |x&y|=4 or complement)
ok = lambda x, y: pc(x ^ y) in (8, 16)
Hs = set()
W8s = set(W8)
for x in W8:
    pass
# grow subspaces by DFS over basis vectors with canonical ordering
def span(B):
    S = {0}
    for b in B:
        S |= {s ^ b for s in S}
    return S
found = set()
def grow(S, cands):
    if len(S) == 32:
        found.add(frozenset(S)); return
    for i, v in enumerate(cands):
        if v in S: continue
        T = S | {s ^ v for s in S}
        if all(pc(t) in (0, 8, 16) for t in T):
            grow(T, [u for u in cands[i+1:] if u not in T])
            # canonical: smallest vector not in S must be included? fine but exhaustive anyway
# start from {0, allones}
base = {0, allones}
cand = sorted(x for x in W8 if x < (x ^ allones))
grow(base, cand)
print('number of RM(1,4)-like 5-dim subspaces (containing all-ones, weights 0/8/16)', len(found))
json.dump([sorted(h) for h in found], open(OUT + '/Hs.json', 'w'))
for H in list(found)[:50]:
    Hs_ = set(H)
    cos = {}
    for x in K:
        r = min(x ^ h for h in Hs_); cos.setdefault(r, []).append(x)
    reps = sorted(cos)
    w4c = Counter()
    for r in reps:
        w4c[sum(1 for x in cos[r] if pc(x) == 4)] += 1
    print('H cosets W4-count histogram', sorted(w4c.items()))
