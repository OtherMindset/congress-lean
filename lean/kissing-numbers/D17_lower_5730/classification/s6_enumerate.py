# Enumerate all maximum independent sets (size 192) per height and all valid (P, N) pairs.
# Uses the exact LP consequence (s5): every independent set of size 192 has Fourier support in T,
# hence is a union of cosets of H0 = annihilator(T) (|H0| = 32), i.e. of exactly 6 cosets.
import json, itertools
import numpy as np
from collections import Counter
OUT = '/home/claude/explore_count'
d = json.load(open(OUT + '/data_core_adm.json'))
K = sorted(d['adm_plus']); Ks = set(K)
assert d['adm_plus'] == d['adm_minus']
lp = json.load(open(OUT + '/lp_sym.json'))
H0 = sorted(lp['annT']); H0s = set(H0)
pc = lambda x: bin(x).count('1')
assert len(H0) == 32 and all((a ^ b) in H0s for a in H0 for b in H0)
# cosets of H0 in K
cos = {}
for x in K:
    r = min(x ^ h for h in H0); cos.setdefault(r, []).append(x)
reps = sorted(cos); assert len(reps) == 32
cid = {x: i for i, r in enumerate(reps) for x in cos[r]}
W4 = [x for x in K if pc(x) == 4]
bad = set(cid[w] for w in W4)                    # quotient connection set: cosets of K/H0 containing W4
# Q: i ~ j iff reps[i]^reps[j] lies in a coset containing a weight-4 word
adj = [[(cid[reps[i] ^ reps[j]] in bad) for j in range(32)] for i in range(32)]
print('quotient connection set size', len(bad), ' degree of Q', sum(adj[0]))
print('W4 per bad coset', sorted(Counter(cid[w] for w in W4).values()))
# within one coset: differences in H0 (weights 0,8,16) -> never adjacent
assert all(not adj[i][i] for i in range(32))
indep6 = [S for S in itertools.combinations(range(32), 6) if all(not adj[a][b] for a, b in itertools.combinations(S, 2))]
print('independent 6-sets of cosets (= all maximum independent sets, per height):', len(indep6))
# sanity: independent 7-sets should not exist (alpha = 192)
n7 = sum(1 for S in itertools.combinations(range(32), 7) if all(not adj[a][b] for a, b in itertools.combinations(S, 2)))
print('independent 7-sets of cosets:', n7)
# verify directly (on the 1024-vertex graph) that each is independent of size 192
def members(S): return sorted(x for i in S for x in cos[reps[i]])
for S in indep6:
    M = members(S)
    assert len(M) == 192 and all(pc(a ^ b) != 4 for a, b in itertools.combinations(M, 2))
# valid (P,N): P, N maximum independent sets (heights +2, -2), pairwise compatible across heights:
# opposite heights need Hamming distance >= 3; inside K distances are 0 or >= 4, so the only
# cross condition is P and N disjoint. Verify that claim numerically on the K-distance set.
assert min(pc(x) for x in K if x) == 4
pairs = [(P, N) for P in indep6 for N in indep6 if not set(P) & set(N)]
print('valid (P, N) pairs:', len(pairs))
# Cohn-Li and rebuilt
r1 = json.load(open(OUT + '/results_s1.json'))
def tocos(masks):
    s = sorted({cid[m] for m in masks})
    assert len(masks) == 32 * len(s) and set(members(s)) == set(masks)
    return tuple(s)
CL = (tocos(r1['cohn_li_P']), tocos(r1['cohn_li_N'])); RB = (tocos(r1['rebuilt_P']), tocos(r1['rebuilt_N']))
pset = set(pairs)
print('Cohn-Li pair among them:', CL in pset, CL, ' rebuilt among them:', RB in pset, RB)
json.dump(dict(H0=H0, reps=reps, adj=adj, indep6=indep6, pairs=pairs, CL=CL, RB=RB,
               n_indep6=len(indep6), n_indep7=n7, n_pairs=len(pairs)), open(OUT + '/enum.json', 'w'))
