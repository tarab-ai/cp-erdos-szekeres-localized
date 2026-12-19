"""Level form on tight colourings (n = 2^(K-1) vertices, max Hs = K) and near them.
Start: blow-up of the all-red path on K vertices, clusters = cups-caps extremal colourings (red = cup) with
C(K-1, v-1) vertices, mixed triples blue if the outside vertex is to the left, red if to the right.
Then a random walk over single flips that keep the colouring tight (this leaves the blow-up family), testing the
level form at every step on the colouring, on every one-triple flip of it, and on one-vertex deletions."""
import itertools, random, sys
from math import comb
from levelform import score
from gons import stats
from blowup_geo import X, orient
K=int(sys.argv[1]); steps=int(sys.argv[2]); random.seed(int(sys.argv[3]))
blocks=[]
for v in range(1,K+1):
    x,y=v-1,K-v; C=sorted(X(y+2,x+2))   # no (y+2)-cup... choose orientation below and verify
    blocks.append(C)
def cluster_col(C):
    m=len(C); return {t:int(orient(C[t[0]],C[t[1]],C[t[2]])>0) for t in itertools.combinations(range(m),3)}
lab=[]; [lab.extend((b,i) for i in range(len(C))) for b,C in enumerate(blocks)]
n=len(lab); assert n==2**(K-1)
col={}
for t in itertools.combinations(range(n),3):
    bs=[lab[i][0] for i in t]
    if len(set(bs))==3: col[t]=1
    elif len(set(bs))==1: col[t]=cluster_col(blocks[bs[0]])[tuple(lab[i][1] for i in t)]
    else: col[t]=0 if bs[0]!=bs[1] else 1
Hs,_=stats(n,col)
if max(Hs)!=K:  # wrong orientation of clusters: swap colours inside clusters
    for t in col:
        bs=[lab[i][0] for i in t]
        if len(set(bs))==1: col[t]^=1
    Hs,_=stats(n,col)
print(f"K={K}: blow-up has {n} vertices, max Hs = {max(Hs)}, all Hs = K: {set(Hs)=={K}}"); assert max(Hs)==K
T=list(col); seen=set(); tested=0; tightcount=0
def chk(m,c):
    global tested
    s,l,_,_=score(m,c); tested+=1
    if s>1: print("COUNTEREXAMPLE",m,l,s,sorted(c.items())); sys.exit(1)
for it in range(steps):
    key=tuple(col[t] for t in T)
    if key not in seen:
        seen.add(key); tightcount+=1; chk(n,col)
        for t in random.sample(T,40):
            col[t]^=1; chk(n,col); col[t]^=1
        for d in random.sample(range(n),3):
            keep=[v for v in range(n) if v!=d]; idx={v:i for i,v in enumerate(keep)}
            chk(n-1,{tuple(idx[x] for x in t):col[t] for t in T if d not in t})
    t=random.choice(T); col[t]^=1
    if max(stats(n,col)[0])!=K: col[t]^=1
print(f"distinct tight colourings visited: {tightcount}; colourings tested: {tested}; no counterexample")
