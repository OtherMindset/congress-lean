# Orbits of G on the 512 valid (P, N) pairs.
# g = (pi, s, e) maps block vector v(c, h) to v(pi(c) xor s, e*h)  (the action on rows of the
# configuration; sign at target coordinate). So (P, N) -> (pi(P)^s, pi(N)^s) if e = +1, swapped if e = -1.
import json
import numpy as np
OUT = '/home/claude/explore_count'
E = json.load(open(OUT + '/enum.json'))
Gd = json.load(open(OUT + '/G.json'))
K = sorted(json.load(open(OUT + '/data_core_adm.json'))['adm_plus'])
H0 = set(E['H0']); reps = E['reps']
cid = {}
for i, r in enumerate(reps):
    for h in H0: cid[r ^ h] = i
S0 = Gd['S0']
assert set(S0) == set(K), 'pure sign group equals K?'
def pm(p, m): return sum(1 << p[k] for k in range(16) if m >> k & 1)
pairs = [tuple(map(tuple, pr)) for pr in E['pairs']]
pidx = {pr: i for i, pr in enumerate(pairs)}
actions = {}   # coset permutation + swap -> multiplicity (number of G elements inducing it)
# every (pi, e) coset of G is {(pi, s0 ^ k, e) : k in K}; s matters only mod H0 for the coset action
transl = {}
for k in K: transl.setdefault(cid[k], k)
for p, e, s0 in Gd['reps']:
    assert {pm(p, h) for h in H0} == H0
    base = [cid[pm(p, r) ^ s0] for r in reps]
    for t, k in transl.items():
        perm = tuple(cid[reps[b] ^ k] for b in base)
        key = (perm, e)
        actions[key] = actions.get(key, 0) + len(H0)   # each coset-translation class has |H0| sign vectors
print('distinct actions on (coset, height) data:', len(actions), ' total G elements accounted:', sum(actions.values()))
def act(a, pr):
    perm, e = a
    P = tuple(sorted(perm[i] for i in pr[0])); N = tuple(sorted(perm[i] for i in pr[1]))
    return (P, N) if e == 1 else (N, P)
parent = list(range(len(pairs)))
def find(i):
    while parent[i] != i: parent[i] = parent[parent[i]]; i = parent[i]
    return i
acts = list(actions)
for i, pr in enumerate(pairs):
    for a in acts[:200]:
        j = pidx[act(a, pr)]
        ri, rj = find(i), find(j)
        if ri != rj: parent[ri] = rj
orbs = {}
for i in range(len(pairs)): orbs.setdefault(find(i), []).append(i)
# make orbits exact: full orbit of each representative under ALL actions
exact = []
seen = set()
for r in sorted(orbs, key=lambda r: min(orbs[r])):
    rep = pairs[min(orbs[r])]
    if pidx[rep] in seen: continue
    orbit = {pidx[act(a, rep)] for a in acts}
    seen |= orbit
    # stabiliser order in G
    stab = sum(m for a, m in actions.items() if act(a, rep) == rep)
    exact.append(dict(rep=rep, size=len(orbit), stab=stab, members=sorted(orbit)))
assert len(seen) == len(pairs)
order = Gd['order']
for o in exact:
    assert o['size'] * o['stab'] == order
print('number of G-orbits on valid pairs:', len(exact))
for o in exact: print(' orbit size', o['size'], ' stabiliser order', o['stab'], ' rep', o['rep'])
CL = tuple(map(tuple, E['CL'])); RB = tuple(map(tuple, E['RB']))
for name, pr in (('Cohn-Li', CL), ('rebuilt', RB)):
    print(name, 'is in orbit', [n for n, o in enumerate(exact) if pidx[pr] in o['members']])
# antipodal map and height swap
anti = [m for a, m in actions.items() if a[1] == -1 and a[0] == tuple(cid[reps[i] ^ ((1 << 16) - 1)] for i in range(32))]
print('-I in G (pi=id, s=all ones, e=-1):', ((1 << 16) - 1) in set(K))
json.dump(dict(orbits=[dict(rep=o['rep'], size=o['size'], stab=o['stab']) for o in exact],
               orbit_of=[next(n for n, o in enumerate(exact) if i in o['members']) for i in range(len(pairs))],
               CL_orbit=[n for n, o in enumerate(exact) if pidx[CL] in o['members']][0],
               RB_orbit=[n for n, o in enumerate(exact) if pidx[RB] in o['members']][0],
               n_actions=len(actions)), open(OUT + '/orbits.json', 'w'))
