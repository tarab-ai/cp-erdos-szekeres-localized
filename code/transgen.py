"""Enumerate all transitive 2-colourings of triples of [n] (cups=1/caps=0 abstraction of point sets,
Fox-Pach-Sudakov-Suk), up to n given, and test
 (L) localized cups-caps: sum_p 1/C(c+d-2,c-1) <= 1, c/d = longest monochromatic 1-/0-path through p;
 (S) existence of a split A|B, A without a locally-longest cup... i.e. every locally-longest cup of P
     meets B and every locally-longest cap meets A."""
import itertools, sys
from fractions import Fraction
from math import comb
def paths(n,col,colour):
    end={}; st={}
    for j in range(n):
        for i in range(j):
            end[i,j]=2+max([end[h,i]-1 for h in range(i) if col[h,i,j]==colour]+[0])
    for i in range(n-1,-1,-1):
        for j in range(i+1,n):
            st[i,j]=2+max([st[j,k]-1 for k in range(j+1,n) if col[i,j,k]==colour]+[0])
    L=[1]*n
    for p in range(n):
        for i in range(p): L[p]=max(L[p],end[i,p])
        for j in range(p+1,n): L[p]=max(L[p],st[p,j])
        for i in range(p):
            for j in range(p+1,n):
                if col[i,p,j]==colour: L[p]=max(L[p],end[i,p]+st[p,j]-1)
    return L
def monosets(n,col,colour):
    """all monochromatic paths (as frozensets) -- every triple of consecutive in colour"""
    out=[]
    def ext(seq):
        out.append(seq)
        for k in range(seq[-1]+1,n):
            if len(seq)<2 or col[seq[-2],seq[-1],k]==colour: ext(seq+[k])
    for s in range(n): ext([s])
    return out
def check(n,col):
    c=paths(n,col,1); d=paths(n,col,0)
    v=sum(Fraction(1,comb(c[p]+d[p]-2,c[p]-1)) for p in range(n))
    cups=[sum(1<<x for x in K) for K in monosets(n,col,1) if any(len(K)==c[x] for x in K)]
    caps=[sum(1<<x for x in K) for K in monosets(n,col,0) if any(len(K)==d[x] for x in K)]
    split=any(all(K & ~A for K in cups) and all(K & A for K in caps) for A in range(1<<n))
    return v, split
def main(n_max):
    cols=[{}]
    for n in range(3,n_max+1):
        new=[]
        for col in cols:
            trip=[(i,j,n-1) for i,j in itertools.combinations(range(n-1),2)]
            for bits in itertools.product((0,1),repeat=len(trip)):
                c2=dict(col); c2.update(zip(trip,bits)); ok=True
                for a,b,c in itertools.combinations(range(n-1),3):
                    d=n-1
                    if c2[a,b,c]==c2[b,c,d] and (c2[a,b,d]!=c2[a,b,c] or c2[a,c,d]!=c2[a,b,c]): ok=False; break
                if ok: new.append(c2)
        cols=new
        worst=0; nosplit=0
        for col in cols:
            v,s=check(n,col); worst=max(worst,v); nosplit+= (not s)
        print(f"n={n}: transitive colourings {len(cols)}, max localized cups-caps sum {worst}, colourings without split {nosplit}",flush=True)

if __name__=='__main__':
    main(int(sys.argv[1]))
