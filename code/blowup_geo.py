"""Independent test of the parallel session's blow-up theorem for convex polygons (written from scratch).
Given P and K >= max G, replace each p by a tiny sheared (steep, same order type) copy of a cups-caps extremal set X(x+2, y+2)
(no (x+2)-cup, no (y+2)-cap, C(x+y, x) points), x = floor(d/2), y = ceil(d/2), d = K - G(p).
Claim: the blow-up has no K+1 points in convex position; hence sum_p C(d_p, floor(d_p/2)) <= ES(K+1) - 1.
Exact rational arithmetic; largest convex subset by the cup+cap dynamic programme."""
import random, sys, itertools
from fractions import Fraction as F
from math import comb
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def largest_convex(P, through=None):
    """largest convex subset size (overall, and through each point) via chains: for a<b (sorted by x),
    U[a][b] = longest cup from a to b, D[a][b] = longest cap from a to b; polygon = cup + cap - 2."""
    P=sorted(P); n=len(P)
    def chains(sign):
        best={}
        for a in range(n):
            E={}
            for j in range(a+1,n):
                E[a,j]=2
                for i in range(a+1,j):
                    for h in range(a,i):
                        if (h,i) in E and sign*orient(P[h],P[i],P[j])>0:
                            E[i,j]=max(E.get((i,j),0),E[h,i]+1)
            for (i,j),v in E.items(): best[a,j]=max(best.get((a,j),0),v)
        return best
    U=chains(1); D=chains(-1)
    g=min(n,2)
    for (a,b),u in U.items():
        g=max(g,u+D.get((a,b),2)-2)
    return g
def G_each(P):
    """G(p) for each p (small sets): brute force over subsets via convexity of 4-sets"""
    n=len(P); conv=lambda T: all(not any(
        (lambda s: s[0]==s[1]==s[2])([orient(P[a],P[b],P[d])>0,orient(P[b],P[c],P[d])>0,orient(P[c],P[a],P[d])>0])
        for d in Q for a,b,c in [tuple(x for x in Q if x!=d)]) for Q in itertools.combinations(T,4))
    G=[1 if n==1 else 2]*n
    for k in range(3,n+1):
        for T in itertools.combinations(range(n),k):
            if conv(T):
                for p in T: G[p]=max(G[p],k)
    return G
def X(k,l):
    """cups-caps extremal set: no k-cup, no l-cap, C(k+l-4, k-2) points (integer coords)"""
    if k<=2 or l<=2: return [(0,0)] if (k>=2 and l>=2) else []
    if k==3: return [(i,-i*i) for i in range(l-1)]       # (l-1)-cap
    if l==3: return [(i,i*i) for i in range(k-1)]        # (k-1)-cup
    L=X(k-1,l); R=X(k,l-1)
    def slope(S): return max([abs(F(b[1]-a[1],b[0]-a[0])) for a,b in itertools.combinations(S,2)]+[F(1)])
    W=max(p[0] for p in L)-min(p[0] for p in L)+max(p[0] for p in R)-min(p[0] for p in R)+2
    H=max(p[1] for p in L)-min(p[1] for p in L)+max(p[1] for p in R)-min(p[1] for p in R)+1
    s=slope(L)+slope(R)+1
    dx=max(p[0] for p in L)-min(p[0] for p in R)+1
    dy=int((s*3*W+3*H+1).__ceil__()) - min(p[1] for p in R) + max(p[1] for p in L)
    return L+[(p[0]+dx,p[1]+dy) for p in R]
def blowup(P,K):
    G=G_each(P); out=[]
    span=max(max(abs(a[0]-b[0]),1) for a in P for b in P)
    for p,g in zip(P,G):
        d=K-g; x=d//2; y=d-x; C=X(x+2,y+2)
        assert len(C)==comb(x+y,x)
        mx=max([max(abs(c[0]),abs(c[1])) for c in C]+[1])
        M=4*mx+1                 # shear (u,v)->(eps*u, v+M*u): keeps x-order and orientations, makes C steep
        for (u,v) in C:
            eps=F(1,10**6); eta=F(1,10**9*(M+1)*mx)
            out.append((p[0]+eta*eps*u, p[1]+eta*(v+M*u)))
    return out, G
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    tests=0; sizes=[]; hits=0
    for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 40):
        n=random.randint(3,8)
        P=[(random.randint(0,200),random.randint(0,200)) for _ in range(n)]
        if len(set(x for x,_ in P))<n or any(orient(*t)==0 for t in itertools.combinations(P,3)): continue
        G=G_each(P)
        for extra in (0,1,2,3,4):
            K=max(G)+extra
            B,_=blowup(P,K)
            if len(set(x for x,_ in B))<len(B) or any(orient(*t)==0 for t in itertools.combinations(B,3)):
                print("degenerate blow-up, skipped"); continue
            g=largest_convex(B); tests+=1; sizes.append(len(B)); hits+= (g==K)
            weight=sum(comb(K-gp,(K-gp)//2) for gp in G)
            if g>K: print("FAIL",P,K,g); sys.exit(1)
    print("blow-ups tested:",tests,"; none has K+1 points in convex position; blow-up sizes up to",max(sizes),"; largest convex = K in",hits,"cases")
