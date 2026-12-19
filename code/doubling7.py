"""Independent check of note 345's 7-vertex counterexample to the doubling lemma (split polygons).
Doubling v: twins v' < v''; triples with one twin keep the colour they had with v; (z,v',v'') gets L(z) (z<v),
(v',v'',w) gets R(w) (w>v). Rule consistent: L(z)=R(w)=c implies chi(z,v,w)=c.
Lemma (claimed false): if v is the leftmost vertex with Hs(v) < max Hs, some consistent rule leaves every other Hs
unchanged and gives both twins Hs <= Hs(v)+1. We try every rule (consistent or not) for every vertex."""
import itertools
from gons import stats, from_string
n=7; s="-+-+--++++--+-+-++++--++-++++----+-"
col=from_string(n,s); Hs,aE=stats(n,col)
print("Hs =",Hs,"aE =",aE)
def double(n,col,v,L,R):
    m=lambda x: x if x<v else (x+1)   # old vertex -> new index, v -> v' = v, v'' = v+1
    new={}
    for (a,b,c),x in col.items():
        for tw in ((0,),(1,)):
            pass
    # build directly over new vertex set
    old=lambda y: y if y<=v else y-1   # new index -> old vertex (v and v+1 -> v)
    for t in itertools.combinations(range(n+1),3):
        ins=[y for y in t if y in (v,v+1)]
        if len(ins)<=1: new[t]=col[tuple(old(y) for y in t)]
        else:
            other=[y for y in t if y not in (v,v+1)][0]
            new[t]=L[other] if other<v else R[old(other)]
    return new
K=max(Hs)
for v in range(n):
    if Hs[v]==K: continue
    left=list(range(v)); right=list(range(v+1,n))
    good=[]; ncons=0
    for Lb in itertools.product((0,1),repeat=len(left)):
        for Rb in itertools.product((0,1),repeat=len(right)):
            L=dict(zip(left,Lb)); R=dict(zip(right,Rb))
            cons=all(not(L[z]==R[w]) or col[z,v,w]==L[z] for z in left for w in right)
            ncons+=cons
            H2,_=stats(n+1,double(n,col,v,L,R))
            others=[H2[y if y<v else y+1] for y in range(n) if y!=v]
            ok=others==[Hs[y] for y in range(n) if y!=v] and max(H2[v],H2[v+1])<=Hs[v]+1
            if ok: good.append((cons,Lb,Rb))
    print(f"vertex {v} (Hs={Hs[v]}): {ncons} consistent rules of {2**(n-1)}; rules satisfying the lemma's conclusion:",
          f"{sum(1 for g in good if g[0])} consistent, {sum(1 for g in good if not g[0])} inconsistent")
