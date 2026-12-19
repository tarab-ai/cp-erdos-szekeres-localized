"""Sanity checks for gons.py: (1) Hs against a brute force over all pairs (R,B) on random colourings;
(2) the Baek-Balko counting theorem N <= 2^(K-1), K = max Hs, on all colourings of 3..6 vertices."""
import itertools, random
from gons import paths, stats
random.seed(5); bad=0
for _ in range(300):
    n=random.randint(2,8); T=list(itertools.combinations(range(n),3)); col={t:random.randint(0,1) for t in T}
    R=paths(n,col,1); B=paths(n,col,0); H=[-9]*n
    for r in R:
        for b in B:
            if r[-1]==b[-1]:
                for v in set(r)|set(b): H[v]=max(H[v],len(r)+len(b)-2)
    bad+= H!=stats(n,col)[0]
print("brute-force Hs mismatches in 300 random colourings:",bad)
for n in range(3,7):
    T=list(itertools.combinations(range(n),3)); worst=0
    for bits in itertools.product((0,1),repeat=len(T)):
        K=max(stats(n,dict(zip(T,bits)))[0]); assert n<=2**(K-1),(n,bits)
    print(f"n={n}: counting theorem holds for all {2**len(T)} colourings")
