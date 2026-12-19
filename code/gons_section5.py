"""Independent checks of note 345, section 5 (split polygons), with gons.py.
(1) Level count (inside Baek-Balko's argument): #{v : aE(v) = i} <= C(K-1, i-1), K = max Hs.
(2) Level K of the level form: at most one vertex has Hs(v) = aE(v).
    (1) and (2) on all colourings of 3..6 vertices and on random ones of 7..10.
(3) The 7-vertex colouring with no valid splitting for conjecture R: no partition V = U + W (both non-empty) with
    v in W: aE_W(v) <= aE(v)-1 and Hs_W(v)-aE_W(v) <= Hs(v)-aE(v);
    v in U: aE_U(v) <= aE(v) and Hs_U(v)-aE_U(v) <= Hs(v)-aE(v)-1.  (One vertex alone: Hs = aE = 1.)
(4) For convex polygons the level count fails: (0,0), (1,2), (2,1/2), (4,0)."""
import itertools, random
from math import comb
from fractions import Fraction as F
from gons import stats, from_string
def st(n,col):
    if n==1: return [1],[1]
    return stats(n,col)
def checks(n,col):
    Hs,aE=st(n,col); K=max(Hs)
    for i in range(1,K+1):
        assert sum(1 for a in aE if a==i)<=comb(K-1,i-1),("level count",n,col)
    assert sum(1 for h,a in zip(Hs,aE) if h==a)<=1,("level K",n,col)
tot=0
for n in range(3,7):
    T=list(itertools.combinations(range(n),3))
    for bits in itertools.product((0,1),repeat=len(T)): checks(n,dict(zip(T,bits))); tot+=1
random.seed(3)
for n in range(7,11):
    T=list(itertools.combinations(range(n),3))
    for _ in range(1500): p=random.random(); checks(n,{t:int(random.random()<p) for t in T}); tot+=1
print(f"(1),(2): level count and 'at most one vertex with Hs = aE' hold on {tot} colourings (all on 3..6, random on 7..10)")
def sub(col,S):
    idx={v:i for i,v in enumerate(S)}
    return {tuple(idx[x] for x in t):c for t,c in col.items() if all(x in idx for x in t)}
n=7; col=from_string(n,"+---++--+----+-+---+-+-+------+--++"); Hs,aE=st(n,col)
print("(3) Hs =",Hs,"aE =",aE)
valid=0
for m in range(1,2**n-1):
    W=[v for v in range(n) if m>>v&1]; U=[v for v in range(n) if not m>>v&1]
    HW,aW=st(len(W),sub(col,W)); HU,aU=st(len(U),sub(col,U))
    okW=all(aW[i]<=aE[v]-1 and HW[i]-aW[i]<=Hs[v]-aE[v] for i,v in enumerate(W))
    okU=all(aU[i]<=aE[v] and HU[i]-aU[i]<=Hs[v]-aE[v]-1 for i,v in enumerate(U))
    valid+=okW and okU
print(f"    valid partitions: {valid} (of {2**n-2})")
P=sorted([(F(0),F(0)),(F(1),F(2)),(F(2),F(1,2)),(F(4),F(0))])
o=lambda a,b,c:(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
capend=[max([1]+[2]*(v>0)+[3 for a,b in itertools.combinations(range(v),2) if o(P[a],P[b],P[v])<0]) for v in range(4)]
print("(4) convex polygons: largest convex subset 3 (the point (2,1/2) is inside the triangle);",
      "longest cap ending at each point:",capend,"; points ending a 3-cap:",capend.count(3),"> C(2,2) = 1")
