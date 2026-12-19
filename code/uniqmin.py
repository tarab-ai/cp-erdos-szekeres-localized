"""Note 345, section 5: if the minimum h of Hs is attained at one vertex v only (and h < max Hs), the constant rule
(z,v',v'') blue, (v',v'',w) red doubles v with every other Hs unchanged and both twins at most h+1.
Checked on all colourings of 3..6 vertices."""
import itertools
from gons import stats
def double(n,col,v):
    old=lambda y: y if y<=v else y-1; new={}
    for t in itertools.combinations(range(n+1),3):
        ins=[y for y in t if y in (v,v+1)]
        if len(ins)<=1: new[t]=col[tuple(old(y) for y in t)]
        else:
            other=[y for y in t if y not in (v,v+1)][0]; new[t]=0 if other<v else 1
    return new
cases=0
for n in range(3,7):
    T=list(itertools.combinations(range(n),3))
    for bits in itertools.product((0,1),repeat=len(T)):
        col=dict(zip(T,bits)); Hs,_=stats(n,col); h=min(Hs)
        if h==max(Hs) or Hs.count(h)>1: continue
        v=Hs.index(h); H2,_=stats(n+1,double(n,col,v)); cases+=1
        assert [H2[y if y<v else y+1] for y in range(n) if y!=v]==[Hs[y] for y in range(n) if y!=v] and max(H2[v],H2[v+1])<=h+1, (n,bits)
print(f"unique-minimum doubling: holds in all {cases} colourings of 3..6 vertices with a unique minimum below the maximum")
