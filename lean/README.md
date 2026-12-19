# Lean formalisation: Localized Erdős–Szekeres inequalities for convex polygons

Self-contained Lake project. Lean `v4.36.0`, Mathlib `v4.36.0`.

    lake exe cache get
    lake build

| Lean | Paper |
|---|---|
| `head_not_mem_B` | Lemma 2 (splitting) |
| `len_true_drop`, `len_false_drop` | the drops after Lemma 2 |
| `localized` | Theorem 3 |
| `localized_half` | Theorem 3 with λ = 1/2 (used for Corollary 5) |
| `en_drop`, `st_drop` | the splitting in the proof of Theorem 4 |
| `localized_startend` | Theorem 4 (start/end form) |

`Check.lean` prints the axioms of the main statements. The reduction from point sets (cups and caps) to colourings of
triples, and the bound c, d ≤ G of Corollary 4, are in the paper and not formalized.
