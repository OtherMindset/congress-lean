# Delsarte / Lovasz-theta' LP for Cay(K, W4), symmetrised under the linear automorphisms Pi
# (coordinate permutations from G; they preserve K and W4). Exact rational certificate with
# maximal support, verified in integer arithmetic over all 1024 x 1024 character values.
import json, sys, itertools
import numpy as np
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
OUT = '/home/claude/explore_count'
d = json.load(open(OUT + '/data_core_adm.json'))
K = np.array(sorted(d['adm_plus']), dtype=np.int64)
Gd = json.load(open(OUT + '/G.json'))
perms = sorted({tuple(p) for p, e, s in Gd['reps']})
print('linear parts |Pi| =', len(perms))
pc = np.vectorize(lambda x: bin(int(x)).count('1'))
BITS = ((K[:, None] >> np.arange(16)) & 1)
Kidx = {int(x): i for i, x in enumerate(K)}
# basis of K
B = []
for v in K.tolist():
    w = v
    for b in B: w = min(w, w ^ b)
    if w: B.append(w); B.sort(reverse=True)
B = np.array(sorted(B), dtype=np.int64); assert len(B) == 10
# characters: signature over basis of y in F2^16; all 1024 signatures realised by y = unit-vector combos
par16 = lambda a: np.array([bin(int(t)).count('1') & 1 for t in a])
def sig(y):  # y: 16-bit int
    return sum(((bin(int(y) & int(b)).count('1') & 1) << i) for i, b in enumerate(B))
reps = {}
for y in range(1 << 16):
    s = sig(y)
    if s not in reps: reps[s] = y
    if len(reps) == 1024: break
Y = np.array([reps[s] for s in range(1024)], dtype=np.int64)
CH = np.array([[1 - 2 * (bin(int(x) & int(y)).count('1') & 1) for y in Y] for x in K], dtype=np.int64)  # [x, char]
# orbits of Pi on K and on characters
def permute(vals, p):
    out = np.zeros_like(vals)
    for k in range(16): out |= ((vals >> k) & 1) << p[k]
    return out
parentK = list(range(1024)); parentY = list(range(1024))
def find(par, i):
    while par[i] != i: par[i] = par[par[i]]; i = par[i]
    return i
sigarr = lambda ys: np.array([sig(t) for t in ys])
# generators suffice for orbits: use a random subset of 40 perms (orbits under generated subgroup;
# checked afterwards to be invariant under ALL perms)
rng = np.random.default_rng(0)
gens = [perms[i] for i in rng.choice(len(perms), 40, replace=False)]
for p in gens:
    imK = permute(K, p); imY = permute(Y, p)
    for i, x in enumerate(imK.tolist()):
        a, b = find(parentK, i), find(parentK, Kidx[x]);  parentK[a] = b
    for i, s in enumerate(sigarr(imY).tolist()):
        a, b = find(parentY, i), find(parentY, s); parentY[a] = b
oK = np.array([find(parentK, i) for i in range(1024)]); oY = np.array([find(parentY, i) for i in range(1024)])
# verify invariance under every perm
labK = {r: j for j, r in enumerate(sorted(set(oK.tolist())))}; labY = {r: j for j, r in enumerate(sorted(set(oY.tolist())))}
oK = np.array([labK[r] for r in oK]); oY = np.array([labY[r] for r in oY])
for p in perms:
    imK = permute(K, p)
    assert np.array_equal(oK[[Kidx[x] for x in imK.tolist()]], oK)
print('orbits on K:', len(labK), ' orbits on characters:', len(labY))
wt = np.array([bin(int(x)).count('1') for x in K])
nK, nY = len(labK), len(labY)
# orbit LP: M[X, O] = sum_{y in O} chi_y(x) for any x in X
xrep = [int(np.nonzero(oK == X)[0][0]) for X in range(nK)]
M = np.array([[CH[xrep[X], oY == O].sum() for O in range(nY)] for X in range(nK)], dtype=np.int64)
sizeY = np.array([(oY == O).sum() for O in range(nY)])
zeroX = oK[Kidx[0]]
w4X = sorted(set(oK[wt == 4].tolist()))
assert all(set(np.nonzero(oK == X)[0].tolist()) <= set(np.nonzero(wt == 4)[0].tolist()) for X in w4X)
otherX = [X for X in range(nK) if X != zeroX and X not in w4X]
r = linprog(M[zeroX].astype(float), A_ub=M[otherX].astype(float), b_ub=-np.ones(len(otherX)), bounds=(0, None), method='highs')
print('orbit LP optimum g(0) =', r.fun, '-> alpha <=', 1 + r.fun)
opt = round(r.fun)
# maximal support: for each orbit O, maximise b_O on the optimal face; average the optima.
sols = []
for O in range(nY):
    c = np.zeros(nY); c[O] = -1
    rr = linprog(c, A_ub=np.vstack([M[otherX], M[zeroX][None]]).astype(float),
                 b_ub=np.concatenate([-np.ones(len(otherX)), [opt]]), bounds=(0, 50), method='highs')
    sols.append(rr.x)
forced_zero = [O for O in range(nY) if max(s[O] for s in sols) < 1e-9]
print('char orbits forced zero on optimal face:', len(forced_zero), 'sizes', [int(sizeY[O]) for O in forced_zero])
# Exact certificate: re-solve each vertex exactly. Simpler: take each vertex, snap to rationals by
# solving its tight system exactly.
def exact_vertex(x):
    x = np.asarray(x)
    pos = [O for O in range(nY) if x[O] > 1e-9]
    rowsX = [X for X in otherX if abs(M[X] @ x + 1) < 1e-7]
    # equations: M[X, pos] b = -1 for tight X; M[zero,pos] b = opt
    A = [[Fraction(int(M[X, O])) for O in pos] for X in rowsX] + [[Fraction(int(M[zeroX, O])) for O in pos]]
    bvec = [Fraction(-1)] * len(rowsX) + [Fraction(opt)]
    # least-squares not available exactly; do Gaussian elimination, expecting a unique solution
    n = len(pos); Mx = [row[:] + [bb] for row, bb in zip(A, bvec)]
    r_ = 0; pivc = []
    for cidx in range(n):
        piv = next((i for i in range(r_, len(Mx)) if Mx[i][cidx] != 0), None)
        if piv is None: continue
        Mx[r_], Mx[piv] = Mx[piv], Mx[r_]
        pv = Mx[r_][cidx]; Mx[r_] = [v / pv for v in Mx[r_]]
        for i in range(len(Mx)):
            if i != r_ and Mx[i][cidx] != 0:
                f = Mx[i][cidx]; Mx[i] = [a - f * b for a, b in zip(Mx[i], Mx[r_])]
        pivc.append(cidx); r_ += 1
    if r_ < n: return None
    if any(all(v == 0 for v in row[:-1]) and row[-1] != 0 for row in Mx): return None
    sol = [Fraction(0)] * nY
    for i, cidx in enumerate(pivc): sol[pos[cidx]] = Mx[i][-1]
    return sol
ex = []
for s in sols:
    e = exact_vertex(s)
    if e is not None: ex.append(e)
print('exact vertices recovered', len(ex), 'of', len(sols))
bq = [sum(e[O] for e in ex) / len(ex) for O in range(nY)]
# exact verification on full 1024 x 1024 table, integers after scaling
L = lcm(*[v.denominator for v in bq])
bint = np.array([int(v * L) for v in bq], dtype=object)
assert all(v >= 0 for v in bint)
bfull = np.array([bint[oY[y]] for y in range(1024)], dtype=object)
g = CH.astype(object) @ bfull          # exact (python ints)
g0 = g[Kidx[0]]
assert g0 == opt * L, (g0, opt * L)
oth = [i for i in range(1024) if wt[i] not in (0, 4)]
assert all(g[i] <= -L for i in oth)
strict = [int(K[i]) for i in oth if g[i] < -L]
supp = [y for y in range(1024) if bfull[y] > 0]
T = [y for y in range(1024) if bfull[y] == 0]
print('EXACT certificate verified: g(0) =', opt, '(alpha <= %d)' % (opt + 1), ' support', len(supp), ' zero chars', len(T),
      ' x with g(x) < -1:', len(strict))
# Is T (the characters where 1_C may be nonzero) inside the annihilator of a subgroup?
# annihilator of T in K: {x : chi_y(x) = 1 for all y in T}
ann = [int(K[i]) for i in range(1024) if all(CH[i, y] == 1 for y in T)]
print('annihilator of T in K: size', len(ann), 'weights', sorted(set(bin(a).count('1') for a in ann)))
json.dump(dict(opt=opt, L=int(L), b_orbit=[str(v) for v in bq], char_orbit=oY.tolist(), Ysig_reps=Y.tolist(),
               T=T, strict=strict, annT=ann, basis=B.tolist()), open(OUT + '/lp_sym.json', 'w'))
