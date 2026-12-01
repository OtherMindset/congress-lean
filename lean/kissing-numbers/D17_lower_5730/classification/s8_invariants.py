# Isometry invariants for one configuration per G-orbit (and for the two given files).
import json, hashlib
import numpy as np
from collections import Counter
OUT = '/home/claude/explore_count'
E = json.load(open(OUT + '/enum.json')); O = json.load(open(OUT + '/orbits.json'))
d = json.load(open(OUT + '/data_core_adm.json'))
core = np.array(d['core'], dtype=np.int64)
H0 = E['H0']; reps = E['reps']
W = np.array([1] * 16 + [2], dtype=np.int64)
def block(P, N):
    rows = []
    for S, h in ((P, 2), (N, -2)):
        for i in S:
            for hh in H0:
                m = reps[i] ^ hh
                rows.append([(-2 if m >> k & 1 else 2) for k in range(16)] + [h])
    return np.array(rows, dtype=np.int64)
def config(P, N): return np.vstack([core, block(P, N)])
def invariants(V):
    n = len(V); glob = Counter(); per = Counter(); tri = Counter()
    vals = None
    for i in range(0, n, 500):
        G = (V[i:i+500] * W) @ V.T
        for r, row in enumerate(G):
            row = np.delete(row, i + r)
            u, c = np.unique(row, return_counts=True)
            h = tuple(zip(u.tolist(), c.tolist()))
            per[h] += 1
            for a, b in h: glob[a] += b
    assert max(glob) <= 36
    glob = {k: v // 2 for k, v in sorted(glob.items())}   # unordered pairs
    perl = sorted(per.items())
    hsh = hashlib.sha256(repr(perl).encode()).hexdigest()[:16]
    return glob, perl, hsh
res = {}
files = {'cohn_li_file': '/home/claude/congress-lean/lean/kissing-numbers/D17_lower_5730/py/config.json',
         'rebuilt_file': '/home/claude/congress-lean/lean/kissing-numbers/D17_lower_5730/rebuilt/py/config.json'}
for k, o in enumerate(O['orbits']):
    V = config(*o['rep'])
    assert len({tuple(r) for r in V.tolist()}) == 5730
    glob, perl, hsh = invariants(V)
    res['orbit%d' % k] = dict(glob=glob, per_vector_classes=len(perl), per_hash=hsh, per=perl)
    print('orbit', k, 'size', o['size'], 'stab', o['stab'], 'global', glob, 'distinct vector-histograms', len(perl), 'hash', hsh)
for name, p in files.items():
    V = np.array(json.load(open(p))['V'], dtype=np.int64)
    glob, perl, hsh = invariants(V)
    res[name] = dict(glob=glob, per_vector_classes=len(perl), per_hash=hsh)
    print(name, 'global', glob, 'distinct vector-histograms', len(perl), 'hash', hsh)
for k in range(len(O['orbits'])):
    for j in range(k):
        a, b = res['orbit%d' % k], res['orbit%d' % j]
        print('orbits', j, k, 'global differ:', a['glob'] != b['glob'], ' per-vector multiset differ:', a['per'] != b['per'])
for k in range(len(O['orbits'])):
    res['orbit%d' % k]['per'] = [[list(map(list, h)), c] for h, c in res['orbit%d' % k]['per']]
json.dump(res, open(OUT + '/invariants.json', 'w'), indent=1)
