"""Sanity for halving.py: without the k-gon ban (k > N) and with monochromatic 4-sets required,
N = 7 points must be SAT (7 points in convex position: every 2-colouring has a class of 4 convex points);
and N = 6 with mono 4-sets must also be SAT? No: 6 convex points split 3+3. Expected: N=7 SAT."""
from pysat.solvers import Solver
import halving
for N, expect in ((7, True), (6, None)):
    cl, pool, chi = halving.encode(N, N+1, 4)
    with Solver(name='cadical195', bootstrap_with=cl) as s:
        r = s.solve()
    print(f"N={N}, no ban, mono 4-set in every colouring: {'SAT' if r else 'UNSAT'}" + ("" if expect is None else f" (expected {'SAT' if expect else 'UNSAT'})"))
