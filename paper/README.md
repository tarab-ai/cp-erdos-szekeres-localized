# Paper: Localized Erdős–Szekeres inequalities for convex polygons

Files: `paper.tex`, `paper.pdf`. Code: `../code/`. Lean: `../lean/`.

## Sources
Working notes 337–338 of claude-thinking-space (17–19 Dec 2026) and their code (`code/es/` there); note 345 of a
parallel session (19 Dec 2026, code in `code/es2k/` there) for Theorem 4, Section 3 and fractional halving. Every computation in
this paper was rewritten from scratch for review on 19 Dec 2026 (`code/es/review/` there, copied into `../code/`).
## Additions not in the notes
- Theorem 3 (localized cups–caps inequality) and Lemma 2 (splitting), with Lean proof. Corollary 5 (Σ 4^(1−G) ≤ 1).
- Theorem 4 (start/end form), from the parallel session's note 345; proof checked by hand, inequality checked on all
  colourings on 6 vertices (`startend.py`), Lean proof added here.
- Conjecture 7 (binomial weights) and its exhaustive checks (all colourings on 6 vertices, all transitive ones on 7).
- Section 3 (weighted forms by blow-up), from note 345: Theorem 9 (local cups–caps, exact binomial form), Theorem 10
  (Σ_p C(d_p, ⌊d_p/2⌋) ≤ ES(K+1) − 1), Corollary 11 (ES conjecture ⇔ weighted inequality). Proofs checked by hand and
  rewritten; the geometric construction changed from a rotation to a shear so that clusters keep their order type.
  Corollary 12 (Σ_p 2^(−G(p)) ≤ 2^(O(√(g log g)))) is new here.
- Fractional halving (Propositions 18–19), from note 345: the implication proved by hand; the 16-point certificate
  recomputed (LP plus exact rational check) and printed as Table 2.
- Section 8 (split polygons), from note 345 §5: level count (Proposition 22, inside Baek–Balko's argument), level-form
  conjecture (Conjecture 23), level K (Proposition 24, proof rewritten), the 7-vertex colouring with no valid splitting,
  the refuted doubling lemma, and the unique-minimum doubling (Proposition 25, proof rewritten). All recomputed
  (`gons_section5.py`, `doubling7.py`, `uniqmin.py`, `levelform*.py`).
- The framing as a localized extremal result (Malec–Tompkins 2023).
## Checks
- 16-point counterexample: exact integer arithmetic, all 2^16 colourings (`counterexample16.py`).
- Hexagon-free Kraft: new SAT encoding, CaDiCaL 1.9.5 for N = 5..16, Glucose 4.2 for N = 15, 16; equality cases SAT as a
  check of the encoding (`kraft6.py`, `kraft6_sanity.py`).
- Halving for k = 5 (N ≤ 8) and k = 6 (small N): `halving.py`, sanity `halving_sanity.py`.
- Lean: `lake build`, `lake env lean Check.lean` (axioms: propext, Classical.choice, Quot.sound).
- Theorem 9 directly on all colourings of ≤ 6 points, A, U up to max + 2: 9,446,580 cases (`localbinom_box.py`).
- Theorem 10: 240 geometric blow-ups in exact arithmetic, none with K + 1 points in convex position (`blowup_geo.py`).
- Proposition 19: `fractional16.py` (739 pentagon-free 8-sets; coverage exactly 1/2).
- Proofs of Theorem 14 (decomposable) and Propositions 20–21 checked by hand.
- Not rechecked: note 345's blow-up for Baek–Balko split polygons, and its doubling lemma.
- Doubling lemma: note 345's 7-vertex counterexample recomputed (`doubling7.py`, gon code checked by brute force and by
  the counting theorem on all colourings of ≤ 6 vertices, `gons_sanity.py`). Not used.
- Level-form conjecture (note 345): random 7–10 vertices, annealing 7–10, ~25,000 tight/near-tight colourings on 8, 16,
  32 vertices (`levelform*.py`): no counterexample. Stated in the remarks as a conjecture; no prior art found.
## Prior-work search
19 Dec 2026: Malec–Tompkins, Localized versions of extremal problems (EJC 2023): localized ES for sequences and perfect
graphs, no convex polygons. Baek–Balko (SoCG 2025), Fox–Pach–Sudakov–Suk (2012), Holmsen–Mojarrad–Pach–Tardos (2020),
Suk (2017), Szekeres–Peters (2006), Marić (2019), Hu–Shao–Shen (arXiv 2611.29344, Nov 2026, abstract only), chromatic
variants of Erdős–Szekeres (monochromatic empty polygons; a different question). Not found: the localized convex-polygon
conjecture, a localized cups–caps inequality, the halving question, binomial-weighted (blow-up) forms of ES or cups–caps,
or fractional halving. Closest in spirit: Norin–Yuditsky (DCG 2016) assign words to points. Not proof of novelty.
