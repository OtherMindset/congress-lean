import json, itertools
from collections import Counter
cfg=json.load(open('config.json')); V=[tuple(v) for v in cfg['V']]
B=[v for v in V if v[16]==0 and any(v[:16])][:]  # 4320 odd BW16 vectors (scaled by 3)
B=[v[:16] for v in B]; print(len(B)); Bs=set(B)
pc=lambda x: bin(x).count('1')
C10=[m for m in range(1<<16) if len({pc(m&(15<<(4*i)))%2 for i in range(4)}|{pc(m&(0x1111<<j))%2 for j in range(4)})==1]
C6=[m for m in range(1<<16) if all(pc(m&c)%2==0 for c in C10)]
C5=sorted(set([0,(1<<16)-1]+[m for m in C6 if pc(m)==8]))
C5perp=[m for m in range(1<<16) if all(pc(m&c)%2==0 for c in C5)]
print('C5perp',len(C5perp))
# group: G perms (1152) x signs in C5perp; orbits
perms=[]
for rp in itertools.permutations(range(4)):
    for cp in itertools.permutations(range(4)):
        for t in (0,1):
            p=[0]*16
            for r in range(4):
                for c in range(4):
                    rr,cc=rp[r],cp[c]
                    if t: rr,cc=cc,rr
                    p[4*r+c]=4*rr+cc
            perms.append(p)
def act(p,s,v):
    w=[0]*16
    for k in range(16): w[p[k]]=v[k]*(-1 if s>>p[k]&1 else 1)
    return tuple(w)
# check preserved
import random
for _ in range(20):
    p=random.choice(perms); s=random.choice(C5perp); assert all(act(p,s,v) in Bs for v in B)
# orbits via union-find with generators: a few perms + sign basis
gens=[(random.choice(perms),0) for _ in range(6)]+[(list(range(16)),s) for s in C5perp[1:40]]
par={v:v for v in B}
def f(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
for p,s in gens:
    for v in B:
        a,b=f(v),f(act(p,s,v))
        if a!=b: par[a]=b
print('orbits of 4320 under (row/col/transpose perms) x C5perp signs:',Counter(Counter(f(v) for v in B).values()))
