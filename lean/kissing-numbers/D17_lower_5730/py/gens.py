import json, random
from collections import Counter
from pathlib import Path
HERE=Path(__file__).resolve().parent  # this py/ folder
cfg=json.load(open(str(HERE/'config.json'))); V=[tuple(v) for v in cfg['V']]; idx={v:i for i,v in enumerate(V)}
grp=[(tuple(p),s,e) for p,s,e in json.load(open(str(HERE/'grp.json')))['grp']]
def act(g,v):
    p,s,e=g; w=[0]*17
    for k in range(16): w[p[k]]=v[k]*(-1 if s>>p[k]&1 else 1)
    w[16]=v[16]*e; return tuple(w)
N=len(V)
permof=lambda g: tuple(idx[act(g,v)] for v in V)
def gen_order(gs):
    P=[permof(g) for g in gs]; e=tuple(range(N)); seen={e}; fr=[e]
    while fr:
        nf=[]
        for x in fr:
            for p in P:
                y=tuple(p[i] for i in x)
                if y not in seen: seen.add(y); nf.append(y)
        fr=nf
        if len(seen)>9000: break
    return len(seen)
random.seed(1)
def orbit_depths(P):
    depth={}; reps=0
    for r in range(N):
        if r in depth: continue
        reps+=1; depth[r]=0; fr=[r]
        while fr:
            nf=[]
            for x in fr:
                for q in P:
                    y=q[x]
                    if y not in depth: depth[y]=depth[x]+1; nf.append(y)
            fr=nf
    return reps, depth
best=None
for k in (2,3,4):
    for trial in range(40):
        gs=random.sample(grp,k); P=[permof(g) for g in gs]
        reps,depth=orbit_depths(P)
        if reps!=7: continue   # must give the group's 7 orbits
        tot=sum(depth.values()); mx=max(depth.values())
        if best is None or tot<best[0]: best=(tot,mx,k,gs)
    print(k, best[:3] if best else None, flush=True)
json.dump({'gens':[[list(p),s,e] for p,s,e in best[3]]},open(str(HERE/'gens.json'),'w'))
