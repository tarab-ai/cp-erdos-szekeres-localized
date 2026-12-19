"""Sanity: with slack 16 (sum of weights >= 16, equality allowed) the encoding must be SAT at
N = 8 (pentagon-free 8-sets, all G=4) and N = 16 (e.g. the real counterexample, all G=5)."""
from pysat.solvers import Solver
import kraft6
for N in (8, 16):
    cl, pool, chi = kraft6.encode(N, slack=16)
    with Solver(name='cadical195', bootstrap_with=cl) as s:
        print(N, "equality allowed ->", "SAT (as expected)" if s.solve() else "UNSAT (encoding broken!)")
