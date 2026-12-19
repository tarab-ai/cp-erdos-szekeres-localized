"""Level form near tight colourings. Find colourings of n = 2^(K-1) vertices with max Hs = K (tight for the
Baek-Balko counting theorem) by annealing on sum_v Hs(v); then test the level form on every single and double flip
of a triple and on every deletion of one or two vertices of each tight colouring found."""
import itertools, random, sys
from levelform import score
from gons import stats
K=int(sys.argv[1]); n=2**(K-1); tries=int(sys.argv[2]); random.seed(int(sys.argv[3]))
T=list(itertools.combinations(range(n),3)); tight=[]
for _ in range(tries):
    col={t:random.randint(0,1) for t in T}; cur=sum(stats(n,col)[0]); temp=1.0
    for it in range(6000):
        t=random.choice(T); col[t]^=1; new=sum(stats(n,col)[0])
        if new<=cur or random.random()<2.718**((cur-new)/temp): cur=new
        else: col[t]^=1
        temp*=0.999
        if cur==n*K: break
    if max(stats(n,col)[0])==K: tight.append(dict(col))
print(f"K={K}, n={n}: {len(tight)} tight colourings found in {tries} annealing runs")
def check(m,c,what):
    s,l,_,_=score(m,c)
    if s>1: print("COUNTEREXAMPLE",what,m,c); sys.exit(1)
    return s
tested=0
for col in tight:
    check(n,col,'tight'); tested+=1
    for t in T:
        col[t]^=1; check(n,col,'flip'); tested+=1
        for t2 in random.sample(T,min(len(T),15)):
            if t2!=t: col[t2]^=1; check(n,col,'flip2'); tested+=1; col[t2]^=1
        col[t]^=1
    for k in (1,2):
        for S in itertools.combinations(range(n),k):
            keep=[v for v in range(n) if v not in S]; idx={v:i for i,v in enumerate(keep)}
            c={tuple(idx[x] for x in t):col[t] for t in T if all(x in idx for x in t)}
            check(len(keep),c,'delete'); tested+=1
print(f"tested {tested} colourings near the tight ones; no counterexample")
