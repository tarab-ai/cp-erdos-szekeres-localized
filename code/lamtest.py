"""Numerical check of Theorem (localized cups-caps, lambda form) on random point sets, and of the
explicit split B = right ends of locally-longest cups, using exact rational arithmetic."""
import random, itertools, sys
from fractions import Fraction
from transgen import paths, monosets
random.seed(7); worst=0; fails=0
for trial in range(3000):
    n=random.randint(2,13)
    P=sorted((random.randint(0,10**6),random.randint(0,10**6)) for _ in range(n))
    if len(set(x for x,_ in P))<n: continue
    o=lambda a,b,c:(P[b][0]-P[a][0])*(P[c][1]-P[a][1])-(P[b][1]-P[a][1])*(P[c][0]-P[a][0])
    if any(o(*t)==0 for t in itertools.combinations(range(n),3)): continue
    col={t:int(o(*t)>0) for t in itertools.combinations(range(n),3)}   # 1 = cup triple
    c=paths(n,col,1); d=paths(n,col,0)
    for lam in (Fraction(1,2),Fraction(1,3),Fraction(3,4),Fraction(1,10)):
        v=sum(lam**(c[p]-1)*(1-lam)**(d[p]-1) for p in range(n)); worst=max(worst,v)
    cups=[K for K in monosets(n,col,1) if any(len(K)==c[x] for x in K)]
    caps=[K for K in monosets(n,col,0) if any(len(K)==d[x] for x in K)]
    B={K[-1] for K in cups}
    if any(L[0] in B for L in caps): fails+=1
print("max lambda-sum",worst,"split failures",fails)
