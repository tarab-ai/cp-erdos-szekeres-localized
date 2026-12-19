"""Fractional halving for the 16-point set (independent check of the parallel session's claim).
Good sets here = pentagon-free subsets (every G = 5 in this set, so 'no point keeps a largest convex
set' means 'no convex pentagon').  Coverage t* = max over distributions on good sets of
min_p P(p in S).  Upper bound: every pentagon-free set has <= 8 points (ES(5) = 9), so with uniform
weights t* <= 8/16 = 1/2.  Lower bound: find a distribution by LP, then re-verify it exactly."""
import itertools, os
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
P = [tuple(map(int, l.split())) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'points16.txt'))]
n = len(P)
def orient(a,b,c):
    (ax,ay),(bx,by),(cx,cy)=P[a],P[b],P[c]; return (bx-ax)*(cy-ay)-(by-ay)*(cx-ax)
def inside(d,a,b,c):
    s=[orient(a,b,d)>0, orient(b,c,d)>0, orient(c,a,d)>0]; return s[0]==s[1]==s[2]
bad4={Q for Q in itertools.combinations(range(n),4) if any(inside(d,*[x for x in Q if x!=d]) for d in Q)}
pent=[T for T in itertools.combinations(range(n),5) if all(Q not in bad4 for Q in itertools.combinations(T,4))]
pm=[sum(1<<p for p in T) for T in pent]
good8=[S for S in itertools.combinations(range(n),8) if not any((m & sum(1<<p for p in S))==m for m in pm)]
print("convex pentagons:",len(pent),"; pentagon-free 8-subsets:",len(good8))
# LP: maximize t s.t. sum_S x_S [p in S] >= t, sum x_S = 1, x >= 0
m=len(good8); A=np.zeros((n,m))
for j,S in enumerate(good8):
    for p in S: A[p,j]=1
c=np.zeros(m+1); c[-1]=-1
A_ub=np.hstack([-A, np.ones((n,1))]); b_ub=np.zeros(n)
A_eq=np.hstack([np.ones((1,m)), np.zeros((1,1))]); b_eq=[1]
r=linprog(c,A_ub=A_ub,b_ub=b_ub,A_eq=A_eq,b_eq=b_eq,bounds=[(0,None)]*m+[(None,None)],method='highs')
print("LP optimum coverage:", -r.fun)
# exact certificate: support of the LP solution, solve for exact weights giving coverage exactly 1/2
supp=[j for j in range(m) if r.x[j]>1e-9]
print("support size:",len(supp))
# try equal weights on the support first, else exact rational re-solve via fractions on the support
import sympy
Msub=sympy.Matrix([[int(A[p,j]) for j in supp] for p in range(n)])
xs=sympy.symbols('x0:%d'%len(supp))
eqs=[sum(Msub[p,k]*xs[k] for k in range(len(supp)))-sympy.Rational(1,2) for p in range(n)]+[sum(xs)-1]
sol=sympy.linsolve(eqs, xs)
sol=list(sol)[0]
free=sorted(set().union(*[e.free_symbols for e in sol]), key=str)
# choose free parameters = LP values rounded to rationals, then check nonnegativity
sub={f:sympy.nsimplify(round(r.x[supp[xs.index(f)]],6)) for f in free}
w=[sympy.Rational(sympy.nsimplify(e.subs(sub))) for e in sol]
assert all(x>=0 for x in w) and sum(w)==1
cov=[sum(w[k] for k in range(len(supp)) if Msub[p,k]) for p in range(n)]
print("exact weights:", w)
print("exact coverage of every point:", set(cov))
print("certificate sets:"); [print(" ",good8[supp[k]],w[k]) for k in range(len(supp)) if w[k]>0]
