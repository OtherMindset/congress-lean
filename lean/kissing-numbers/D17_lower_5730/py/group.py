import itertools, json
from collections import Counter
from pathlib import Path
HERE=Path(__file__).resolve().parent  # this py/ folder
cfg=json.load(open(str(HERE/'config.json'))); V=[tuple(v) for v in cfg['V']]; Vs=set(V)
pc=lambda x: bin(x).count('1')
# G: row perms, col perms, transpose acting on index 4r+c
perms=[]
for rp in itertools.permutations(range(4)):
    for cp in itertools.permutations(range(4)):
        for t in (0,1):
            p=[0]*16
            for r in range(4):
                for c in range(4):
                    rr,cc=rp[r],cp[c]
                    if t: rr,cc=cc,rr
                    p[4*r+c]=4*rr+cc   # coordinate 4r+c goes to p[..]
            perms.append(tuple(p))
def pmask(p,m): return sum(1<<p[k] for k in range(16) if m>>k&1)
# deep-hole codes
A=set(); B=set()
for v in V:
    if abs(v[16])==2:
        c=sum(1<<k for k in range(16) if v[k]<0)
        (A if v[16]>0 else B).add(c)
C10=[m for m in range(1<<16) if len({pc(m&(15<<(4*i)))%2 for i in range(4)}|{pc(m&(0x1111<<j))%2 for j in range(4)})==1]
grp=[]
for p in perms:
    pA={pmask(p,c) for c in A}; pB={pmask(p,c) for c in B}
    a0=min(A)
    for x in pA:  # s must map x to some element; try s = x^a for a in A and B
        pass
    cand=set()
    for a in A: cand.add((next(iter(pA))^a,1))
    for b in B: cand.add((next(iter(pA))^b,-1))
    for s,e in cand:
        tA={c^s for c in pA}; tB={c^s for c in pB}
        if (e==1 and tA==A and tB==B) or (e==-1 and tA==B and tB==A):
            grp.append((p,s,e))
print('group order (signed perms in G x C10-signs x eps)',len(grp))
print('perm parts',len({g[0] for g in grp}))
def act(g,v):
    p,s,e=g; w=[0]*17
    for k in range(16): w[p[k]]=v[k]*(-1 if s>>p[k]&1 else 1)
    w[16]=v[16]*e; return tuple(w)
# verify all elements preserve V (sample all)
bad=sum(1 for g in grp if {act(g,v) for v in V}!=Vs); print('bad',bad)
# orbits
seen=set(); orbs=[]
for v in V:
    if v in seen: continue
    o={act(g,v) for g in grp}; seen|=o; orbs.append((v,len(o)))
print('orbits',len(orbs),sorted(Counter(l for _,l in orbs).items()))
json.dump({'grp':[[list(p),s,e] for p,s,e in grp]},open(str(HERE/'grp.json'),'w'))
