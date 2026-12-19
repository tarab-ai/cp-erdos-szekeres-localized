"""Independent SAT check (review, 19 Dec 2026): the Kraft inequality sum_p 2^(1-G(p)) <= 1
for every hexagon-free signotope on N points. Written from scratch; does not import the earlier code.

chi(a,b,c) for a<b<c is True iff (a,b,c) is a cup triple (left turn, b below segment ac).
Signotope axiom: for a<b<c<d the sequence chi(abc),chi(abd),chi(acd),chi(bcd) changes sign at most once.
Quad a<b<c<d is in convex position iff chi(abd)!=chi(acd) or all four triples agree (derived by hand
from triangle containment; checked against real coordinates in selftest()).
A violation for hexagon-free sets needs sum_p w(p) > 16 with w = 4,2,1 for G = 3,4,5, i.e.
sum_p w(p) = 4N - sum_p (2*y4_p + y5_p), so a violation means sum_p (2*y4_p + y5_p) <= 4N-17, where y_k,p is forced true when p lies on a convex k-set.
UNSAT  =>  no hexagon-free signotope on N points violates the inequality.
usage: kraft6.py N [solver]"""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def encode(N, slack=17):
    pool = IDPool(); cl = []
    chi = {t: pool.id(('chi',)+t) for t in itertools.combinations(range(N),3)}
    q = {}
    for a,b,c,d in itertools.combinations(range(N),4):
        s = [chi[a,b,c], chi[a,b,d], chi[a,c,d], chi[b,c,d]]
        for i,j,k in itertools.combinations(range(4),3):
            cl.append([-s[i], s[j], -s[k]]); cl.append([s[i], -s[j], s[k]])
        v = q[a,b,c,d] = pool.id(('q',a,b,c,d))
        abd, acd = s[1], s[2]
        cl.append([-abd, acd, v]); cl.append([abd, -acd, v])
        cl.append([-x for x in s]+[v]); cl.append(s+[v])
    for H in itertools.combinations(range(N),6):
        cl.append([-q[Q] for Q in itertools.combinations(H,4)])
    y4 = [pool.id(('y4',p)) for p in range(N)]; y5 = [pool.id(('y5',p)) for p in range(N)]
    for Q in itertools.combinations(range(N),4):
        for p in Q: cl.append([-q[Q], y4[p]])
    for S in itertools.combinations(range(N),5):
        lits = [-q[Q] for Q in itertools.combinations(S,4)]
        for p in S: cl.append(lits+[y5[p]])
    bound = 4*N-slack
    lits = y4 + [pool.id(('y4copy',p)) for p in range(N)] + y5
    for p in range(N): cl += [[-y4[p], lits[N+p]], [y4[p], -lits[N+p]]]
    if bound < 0: return None, pool, chi
    card = CardEnc.atmost(lits=lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
    return cl + card.clauses, pool, chi

def selftest():
    import os
    P = [tuple(map(int, l.split())) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'points16.txt'))]
    order = sorted(range(len(P)), key=lambda i: P[i]); P = [P[i] for i in order]
    o = lambda a,b,c: (P[b][0]-P[a][0])*(P[c][1]-P[a][1])-(P[b][1]-P[a][1])*(P[c][0]-P[a][0])
    ch = {t: o(*t) > 0 for t in itertools.combinations(range(16),3)}
    ok = 0
    for a,b,c,d in itertools.combinations(range(16),4):
        s = [ch[a,b,c],ch[a,b,d],ch[a,c,d],ch[b,c,d]]
        assert not any(s[i]==s[k]!=s[j] for i,j,k in itertools.combinations(range(4),3)), "axiom"
        ok += (s[1]!=s[2]) or len(set(s))==1
    print("selftest: real 16-point set satisfies the axiom; convex quads by formula =", ok, "(849 expected)")
    assert ok == 849

if __name__ == '__main__':
    selftest()
    N = int(sys.argv[1]); name = sys.argv[2] if len(sys.argv)>2 else 'cadical195'
    t = time.time(); cl, pool, chi = encode(N)
    if cl is None: print(N, "bound negative: no violation possible"); sys.exit()
    with Solver(name=name, bootstrap_with=cl) as s:
        r = s.solve()
    print(f"N={N} solver={name} vars={pool.top} clauses={len(cl)} result={'SAT (violation!)' if r else 'UNSAT'} time={time.time()-t:.1f}s", flush=True)
