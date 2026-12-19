"""Split polygons ('gons') for 2-colourings of triples, written independently from the description in note 345.
Colouring: dict (i,j,k) -> 1 (red) / 0 (blue), i<j<k. A red path is an increasing sequence whose consecutive triples
are red (1 or 2 vertices: both colours). A gon is a red path R and a blue path B with the same last vertex (apex);
its size is |R|+|B|-2. Hs(v) = largest size of a gon with v in R or B.
Since R and B can be chosen independently given the apex:
Hs(v) = max_t max(rb[t][v] + bmax[t], rmax[t] + bb[t][v]) - 2, where rb[t][v] = longest red path ending at t through v."""
import itertools
def paths(n, col, c):
    """all paths of colour c as (vertex tuple)"""
    out=[]
    def ext(p):
        out.append(p)
        for w in range(p[-1]+1,n):
            if len(p)<2 or col[p[-2],p[-1],w]==c: ext(p+(w,))
    for v in range(n): ext((v,))
    return out
def stats(n,col):
    """returns Hs list, aE list (longest red path ending at v)"""
    rb=[[0]*n for _ in range(n)]; bb=[[0]*n for _ in range(n)]
    for c,M in ((1,rb),(0,bb)):
        for p in paths(n,col,c):
            t=p[-1]; L=len(p)
            for v in p:
                if M[t][v]<L: M[t][v]=L
    rmax=[rb[t][t] for t in range(n)]; bmax=[bb[t][t] for t in range(n)]
    Hs=[max(max(rb[t][v]+bmax[t], rmax[t]+bb[t][v]) for t in range(n) if rb[t][v] or bb[t][v])-2 for v in range(n)]
    return Hs, rmax
def from_string(n,s):
    T=list(itertools.combinations(range(n),3)); assert len(s)==len(T),(len(s),len(T))
    return {t:(1 if ch=='+' else 0) for t,ch in zip(T,s)}
