"""Independent SAT check of halving: is there a signotope on N points with no convex k-gon that is
NOT the union of two sets without a convex (k-1)-gon?  (Written from scratch for the review.)
Encoding: chi variables with the signotope axiom; quad variable q <-> convex (both directions);
(k-1)-set variable y_S <-> all its quads convex; no convex k-set; and for every 2-colouring of the
points (point 0 fixed red, by symmetry) some (k-1)-set is monochromatic.
SAT = counterexample to halving on N points; UNSAT = halving holds for all such signotopes.
usage: halving.py N k [solver]"""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.formula import IDPool

def encode(N, k, m=None):
    m = k-1 if m is None else m
    pool = IDPool(); cl = []
    chi = {t: pool.id(('chi',)+t) for t in itertools.combinations(range(N),3)}
    q = {}
    for a,b,c,d in itertools.combinations(range(N),4):
        s = [chi[a,b,c], chi[a,b,d], chi[a,c,d], chi[b,c,d]]
        for i,j,l in itertools.combinations(range(4),3):
            cl.append([-s[i], s[j], -s[l]]); cl.append([s[i], -s[j], s[l]])
        v = q[a,b,c,d] = pool.id(('q',a,b,c,d))
        abd, acd = s[1], s[2]
        # v <-> (abd != acd) or all equal ; under the axiom, all equal <-> abc=abd and acd=bcd and abd=acd
        cl += [[-abd, acd, v], [abd, -acd, v], [-x for x in s]+[v], s+[v]]
        # v -> abd!=acd or all equal: if abd=acd=1 then abc=1 and bcd=1 ; if both 0 then abc=0,bcd=0
        cl += [[-v, -abd, -acd, s[0]], [-v, -abd, -acd, s[3]], [-v, abd, acd, -s[0]], [-v, abd, acd, -s[3]]]
    for H in (itertools.combinations(range(N), k) if k <= N else []):
        cl.append([-q[Q] for Q in itertools.combinations(H,4)])
    y = {}
    for S in itertools.combinations(range(N), m):
        v = y[S] = pool.id(('y',)+S); qs = [q[Q] for Q in itertools.combinations(S,4)]
        cl.append([-x for x in qs]+[v]); cl += [[-v, x] for x in qs]
    for m in range(1 << (N-1)):
        col = [0] + [(m >> (i-1)) & 1 for i in range(1, N)]
        cl.append([y[S] for S in y if len({col[p] for p in S}) == 1])
    return cl, pool, chi

if __name__ == '__main__':
    N, k = int(sys.argv[1]), int(sys.argv[2]); name = sys.argv[3] if len(sys.argv)>3 else 'cadical195'
    t = time.time(); cl, pool, chi = encode(N, k)
    with Solver(name=name, bootstrap_with=cl) as s:
        r = s.solve()
        msg = 'SAT (halving fails)' if r else 'UNSAT (halving holds)'
        if r:
            mod = set(x for x in s.get_model() if x > 0)
            msg += ' signs=' + ''.join('+' if chi[t] in mod else '-' for t in sorted(chi))
    print(f"N={N} k={k} solver={name} clauses={len(cl)} {msg} time={time.time()-t:.1f}s", flush=True)
