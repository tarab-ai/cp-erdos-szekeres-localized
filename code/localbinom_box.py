"""Independent check of the box form (parallel session's Theorem 1): if no 1-path has more than A vertices and no
0-path more than U, then sum_v C(x_v+y_v, x_v) <= C(A+U-2, A-1), x_v = A - a_s(v), y_v = U - b_e(v).
All colourings of triples on n <= 6 vertices, A, U = the actual maxima and up to 2 more."""
import itertools, sys
from math import comb
def stats(n,col):
    st1={}; en0={}; st0={}; en1={}
    for i in range(n-1,-1,-1):
        for j in range(i+1,n):
            st1[i,j]=2+max([st1[j,k]-1 for k in range(j+1,n) if col[i,j,k]==1]+[0])
            st0[i,j]=2+max([st0[j,k]-1 for k in range(j+1,n) if col[i,j,k]==0]+[0])
    for j in range(n):
        for i in range(j):
            en0[i,j]=2+max([en0[h,i]-1 for h in range(i) if col[h,i,j]==0]+[0])
    a=[max([st1[v,j] for j in range(v+1,n)]+[1]) for v in range(n)]
    b=[max([en0[i,v] for i in range(v)]+[1]) for v in range(n)]
    A=max([1]+list(st1.values())); U=max([1]+list(st0.values()))
    return a,b,A,U
worst=0; eq=0; tot=0
for n in range(1,int(sys.argv[1])+1):
    T=list(itertools.combinations(range(n),3))
    for bits in itertools.product((0,1),repeat=len(T)):
        col=dict(zip(T,bits)); a,b,A0,U0=stats(n,col)
        for A in range(A0,A0+3):
            for U in range(U0,U0+3):
                lhs=sum(comb(A-a[v]+U-b[v],A-a[v]) for v in range(n)); rhs=comb(A+U-2,A-1); tot+=1
                if lhs>rhs: print("VIOLATION",n,bits,A,U,lhs,rhs); sys.exit(1)
                eq+=(lhs==rhs)
print(f"n<= {sys.argv[1]}: {tot} (colouring, A, U) cases, no violation, equality in {eq}")
