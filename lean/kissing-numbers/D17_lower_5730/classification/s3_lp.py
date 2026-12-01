# Delsarte / theta' LP on the abelian group K = F_2^10 with connection set W4.
# Dual certificate: b_y >= 0 over characters y, g(x) = sum_y b_y chi_y(x),
#   g(x) <= -1 for x not in W4 u {0};  then |C| <= 1 + g(0) for any independent C.
# We solve it, then find a maximum-support optimal certificate (average of several optima),
# verify it EXACTLY in rationals, and record the complementary-slackness consequences:
#   (i) chi_y-sum over C is 0 whenever b_y > 0,  (ii) g(c-c') = -1 for all distinct c,c' in C.
import json
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
OUT = '/home/claude/explore_count'
d = json.load(open(OUT + '/data_core_adm.json'))
K = sorted(d['adm_plus']); assert K[0] == 0
pc = lambda x: bin(x).count('1')
idx = {x: i for i, x in enumerate(K)}
# coordinates of K: basis by elimination
B = []
for v in K:
    w = v
    for b in B:
        w = min(w, w ^ b)
    if w:
        B.append(w); B.sort(reverse=True)
B = sorted(B)
assert len(B) == 10
# express each x in K as 10-bit vector over basis (brute force over 1024 combos)
coord = {}
for m in range(1024):
    x = 0
    for i in range(10):
        if m >> i & 1: x ^= B[i]
    coord[x] = m
assert len(coord) == 1024 and set(coord) == set(K)
X = np.array([coord[x] for x in K])          # coordinate bits of group element
Y = np.arange(1024)                          # characters
par = np.array([[pc(int(x) & int(y)) & 1 for y in Y] for x in X])
CH = 1 - 2 * par                             # CH[x_index, y] = chi_y(x)
w4 = np.array([pc(x) == 4 for x in K]); zero = np.array([x == 0 for x in K])
other = ~(w4 | zero)
Aub = CH[other]; bub = -np.ones(other.sum())
c = np.ones(1024)
r = linprog(c, A_ub=Aub, b_ub=bub, bounds=(0, None), method='highs')
print('LP status', r.status, 'g(0) =', r.fun, ' => alpha <=', 1 + r.fun)
opt = r.fun
# max-support optimal: average of optima with random objectives on the optimal face
rng = np.random.default_rng(0)
sols = [r.x]
for t in range(40):
    cc = rng.random(1024)
    rr = linprog(cc, A_ub=np.vstack([Aub, np.ones((1, 1024))]), b_ub=np.concatenate([bub, [opt + 1e-9]]),
                 bounds=(0, None), method='highs')
    sols.append(rr.x)
# also maximize each class
bavg = np.mean(sols, axis=0)
g = CH @ bavg
print('avg certificate: g(0)=', g[zero][0], 'support size', (bavg > 1e-9).sum(),
      'max g outside', g[other].max(), '#x with g<-1-1e-7', (g[other] < -1 - 1e-7).sum())
# Rationalize: group characters by value -> exact check. Use Fraction rounding with limit.
bq = [Fraction(float(v)).limit_denominator(10**6) if v > 1e-9 else Fraction(0) for v in bavg]
# exact verification
ok = True
gq = []
for i in range(1024):
    s = sum((bq[y] if CH[i, y] > 0 else -bq[y]) for y in range(1024) if bq[y] != 0)
    gq.append(s)
g0 = gq[int(np.nonzero(zero)[0][0])]
viol = [i for i in range(1024) if other[i] and gq[i] > -1]
print('exact: g(0) =', g0, 'violations', len(viol))
supp = [int(y) for y in range(1024) if bq[y] != 0]
strict = [int(K[i]) for i in range(1024) if other[i] and gq[i] < -1]
res = dict(lp_value=float(1 + opt), exact_g0=str(g0), exact_violations=len(viol),
           support_chars=len(supp), forbidden_extra_diffs=len(strict))
print(res)
json.dump(dict(basis=B, support_chars=supp, strict=strict, res=res,
               b={str(y): str(bq[y]) for y in supp}), open(OUT + '/lp_cert.json', 'w'))
