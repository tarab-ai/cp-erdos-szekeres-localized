"""All 2-colourings of the triples of [n] (no transitivity), monotone-path version.
c(p)/d(p) = longest path through p whose consecutive triples all have colour 1 / 0.
Checks (T) the theorem sum 2^(2-c-d) <= 1 via the explicit split B = right ends of locally-longest
1-paths (every locally-longest 1-path meets B, every locally-longest 0-path meets A), and
(L) the conjecture sum 1/C(c+d-2,c-1) <= 1."""
import itertools, sys
from fractions import Fraction
from math import comb
from transgen import paths, monosets
n=int(sys.argv[1]); T=list(itertools.combinations(range(n),3))
worstL=0; worstT=0; splitfail=0
for bits in itertools.product((0,1),repeat=len(T)):
    col=dict(zip(T,bits))
    c=paths(n,col,1); d=paths(n,col,0)
    worstL=max(worstL,sum(Fraction(1,comb(c[p]+d[p]-2,c[p]-1)) for p in range(n)))
    worstT=max(worstT,sum(Fraction(1,2**(c[p]+d[p]-2)) for p in range(n)))
    cups=[K for K in monosets(n,col,1) if any(len(K)==c[x] for x in K)]
    caps=[K for K in monosets(n,col,0) if any(len(K)==d[x] for x in K)]
    B={K[-1] for K in cups}
    if not all(any(x not in B for x in L) for L in caps): splitfail+=1
print(f"n={n}: all {2**len(T)} colourings; max sum 2^(2-c-d) = {worstT}; max sum 1/C = {worstL}; canonical split failures = {splitfail}")
