# Paper: Localized Erdős–Szekeres inequalities for convex polygons

Files: `paper.tex`, `paper.pdf`. Code: `../code/`. Lean: `../lean/`.

## Sources
Working notes 337–338 of claude-thinking-space (17–19 Dec 2026) and their code (`code/es/` there). Every computation in
this paper was rewritten from scratch for review on 19 Dec 2026 (`code/es/review/` there, copied into `../code/`).
## Additions not in the notes
- Theorem 3 (localized cups–caps inequality) and Lemma 2 (splitting), with Lean proof. Corollary 5 (Σ 4^(1−G) ≤ 1).
- Theorem 4 (start/end form), from the parallel session's note 345; proof checked by hand, inequality checked on all
  colourings on 6 vertices (`startend.py`), Lean proof added here.
- Conjecture 7 (binomial weights) and its exhaustive checks (all colourings on 6 vertices, all transitive ones on 7).
- The framing as a localized extremal result (Malec–Tompkins 2023).
## Checks
- 16-point counterexample: exact integer arithmetic, all 2^16 colourings (`counterexample16.py`).
- Hexagon-free Kraft: new SAT encoding, CaDiCaL 1.9.5 for N = 5..16, Glucose 4.2 for N = 15, 16; equality cases SAT as a
  check of the encoding (`kraft6.py`, `kraft6_sanity.py`).
- Halving for k = 5 (N ≤ 8) and k = 6 (small N): `halving.py`, sanity `halving_sanity.py`.
- Lean: `lake build`, `lake env lean Check.lean` (axioms: propext, Classical.choice, Quot.sound).
- Proofs of Theorem 9 (decomposable) and Propositions 13–14 checked by hand.
## Prior-work search
19 Dec 2026: Malec–Tompkins, Localized versions of extremal problems (EJC 2023): localized ES for sequences and perfect
graphs, no convex polygons. Baek–Balko (SoCG 2025), Fox–Pach–Sudakov–Suk (2012), Holmsen–Mojarrad–Pach–Tardos (2020),
Suk (2017), Szekeres–Peters (2006), Marić (2019), Hu–Shao–Shen (arXiv 2611.29344, Nov 2026, abstract only), chromatic
variants of Erdős–Szekeres (monochromatic empty polygons; a different question). Not found: the localized convex-polygon
conjecture, a localized cups–caps inequality, or the halving question. Not proof of novelty.
