import itertools, sys, json
import numpy as np
# 4x4 grid, coordinate index 4*r+c. Bits as int masks.
def bit(r,c): return 1<<(4*r+c)
ALL=(1<<16)-1
rows=[sum(bit(r,c) for c in range(4)) for r in range(4)]
cols=[sum(bit(r,c) for r in range(4)) for c in range(4)]
pc=lambda x: bin(x).count('1')
C10=[m for m in range(1<<16) if len({pc(m&rows[i])%2 for i in range(4)}|{pc(m&cols[j])%2 for j in range(4)})==1]
assert len(C10)==1024
C6=[m for m in range(1<<16) if all(pc(m&c)%2==0 for c in C10)]
assert len(C6)==64
from collections import Counter
print('C6 weights',Counter(pc(m) for m in C6))
w8=[m for m in C6 if pc(m)==8]; cross=[m for m in C6 if pc(m)==6]
C5=sorted(set([0,ALL]+w8)); assert len(C5)==32
# closure of C5 under xor
assert all((a^b) in set(C5) for a in C5 for b in C5)
# cosets of C5 in C10
cos={}; 
for m in C10:
    k=min(m^c for c in C5); cos.setdefault(k,[]).append(m)
reps=sorted(cos); assert len(reps)==32
def cdist(a,b): return min(pc(x^y) for x in cos[a] for y in cos[b])
D=[[cdist(a,b) for b in reps] for a in reps]
print('coset dist values',Counter(D[i][j] for i in range(32) for j in range(32) if i!=j))
# find A: 6 cosets pairwise dist>=6 ; B: 6 cosets pairwise >=6, disjoint from A, cross >=4
good=[[D[i][j]>=6 for j in range(32)] for i in range(32)]
cl=[]
def ext(cur,start):
    if len(cur)==6: cl.append(tuple(cur)); return
    for j in range(start,32):
        if all(good[i][j] for i in cur): ext(cur+[j],j+1)
ext([],0); print('6-sets',len(cl))
sol=None
for A in cl:
    for B in cl:
        if set(A)&set(B): continue
        if all(D[a][b]>=4 for a in A for b in B): sol=(A,B); break
    if sol: break
print('sol',sol)
A=[m for i in sol[0] for m in cos[reps[i]]]; B=[m for i in sol[1] for m in cos[reps[i]]]
# configuration, scaled by 3; coordinate 16 holds t with real value t*sqrt2
V=[]
for i,j in itertools.combinations(range(16),2):
    for si in (1,-1):
        for sj in (1,-1):
            v=[0]*17; v[i]=6*si; v[j]=6*sj; V.append(v)
def signed(support, val, parity):
    pos=[k for k in range(16) if support>>k&1]
    out=[]
    for signs in itertools.product((1,-1),repeat=len(pos)):
        if sum(s<0 for s in signs)%2==parity:
            v=[0]*17
            for k,s in zip(pos,signs): v[k]=val*s
            out.append(v)
    return out
for w in w8: V+=signed(w,3,1)
for w in cross:
    for v in signed(w,3,1):
        for t in (3,-3): V.append(v[:16]+[t])
V.append([0]*16+[6]); V.append([0]*16+[-6])
for code,t in ((A,2),(B,-2)):
    for c in code: V.append([(-2 if c>>k&1 else 2) for k in range(16)]+[t])
print('N',len(V))
X=np.array(V,dtype=np.int64)
W=np.array([1]*16+[2],dtype=np.int64)
G=(X*W)@X.T
n=np.diag(G); print('norms',set(n.tolist()))
np.fill_diagonal(G,-999)
print('max inner',G.max(), 'distinct', len(set(map(tuple,V))))
json.dump({'V':V,'A':sol[0],'B':sol[1]},open('/home/claude/explore_sym/py/config.json','w'))
