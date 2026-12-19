"""Check of the start/end form (from the parallel session's note 345), written independently:
sum_v lam^(a_s(v)-1) (1-lam)^(b_e(v)-1) <= 1, a_s = longest 1-path starting at v, b_e = longest 0-path ending at v.
All colourings of triples on n <= 5 vertices (n = 6 with argument 'full'), several lambda; and the split."""
import itertools, sys
from fractions import Fraction
def run(n):
    T=list(itertools.combinations(range(n),3)); worst=0; fails=0
    for bits in itertools.product((0,1),repeat=len(T)):
        col=dict(zip(T,bits))
        # st1[i,j]: longest 1-path starting with edge i,j ; en0[i,j]: longest 0-path ending with edge i,j
        st1={}; en0={}
        for i in range(n-1,-1,-1):
            for j in range(i+1,n):
                st1[i,j]=2+max([st1[j,k]-1 for k in range(j+1,n) if col[i,j,k]==1]+[0])
        for j in range(n):
            for i in range(j):
                en0[i,j]=2+max([en0[h,i]-1 for h in range(i) if col[h,i,j]==0]+[0])
        a=[max([st1[v,j] for j in range(v+1,n)]+[1]) for v in range(n)]
        b=[max([en0[i,v] for i in range(v)]+[1]) for v in range(n)]
        for lam in (Fraction(1,2),Fraction(1,3),Fraction(4,5)):
            worst=max(worst,sum(lam**(a[v]-1)*(1-lam)**(b[v]-1) for v in range(n)))
    return worst
for n in range(1, (7 if 'full' in sys.argv else 6)):
    print(n, "max sum over all colourings and lambda in {1/2,1/3,4/5}:", run(n), flush=True)
