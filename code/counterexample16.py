"""Independent check of the 16-point counterexample (written 19 Dec 2026, review).
Uses only the integer coordinates; exact integer arithmetic; brute force over all 2^16 colourings."""
import itertools, os
P = [tuple(map(int, l.split())) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'points16.txt'))]
n = len(P)
def orient(a, b, c):
    (ax, ay), (bx, by), (cx, cy) = P[a], P[b], P[c]
    return (bx-ax)*(cy-ay) - (by-ay)*(cx-ax)
# general position
assert all(orient(a,b,c) != 0 for a,b,c in itertools.combinations(range(n),3)), "collinear"
def inside(d, a, b, c):
    s1, s2, s3 = orient(a,b,d) > 0, orient(b,c,d) > 0, orient(c,a,d) > 0
    return s1 == s2 == s3
# empty-triangle-free = convex position: no point inside triangle of others
bad4 = set()
for Q in itertools.combinations(range(n), 4):
    for d in Q:
        a,b,c = [x for x in Q if x != d]
        if inside(d,a,b,c): bad4.add(Q); break
def convex(T):
    return all(Q not in bad4 for Q in itertools.combinations(T,4))
conv = {k: [T for T in itertools.combinations(range(n),k) if convex(T)] for k in range(3,8)}
print({k: len(v) for k,v in conv.items()})
assert len(conv[6]) == 0
G = [max(k for k in range(1,6) if k < 3 or any(p in T for T in conv[k])) for p in range(n)]
print("G =", G, "Kraft sum =", sum(2.0**(1-g) for g in G))
masks = [sum(1<<p for p in T) for T in conv[5]]
full = (1<<n)-1
good = [c for c in range(1<<n) if all((c & m) != m and (c & m) != 0 for m in masks)]
print("2-colourings with no monochromatic convex pentagon:", len(good))
