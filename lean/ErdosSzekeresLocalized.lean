import Mathlib

/-!
# A localized cups–caps inequality

Vertices are natural numbers with their usual order.  A colouring `col` assigns a colour
`col x y z : Bool` to every triple (only `x < y < z` matters).  A `b`-path is a strictly increasing
list whose consecutive triples all have colour `b`.  For a point set (sorted by `x`-coordinate,
colour `true` for a left turn) the `true`-paths are the cups and the `false`-paths the caps.

For a finite vertex set `S` and `p ∈ S`, `len col b S p` is the largest length of a `b`-path inside
`S` through `p`.  The main result (`localized`) is: for every `λ ∈ [0,1]`,
  `∑_{p ∈ S} λ^(c(p)-1) (1-λ)^(d(p)-1) ≤ 1`,  where `c = len col true S`, `d = len col false S`.
The key step (`head_not_mem_B`) shows that the right ends of locally longest cups meet no
locally longest cap in its first point.
-/

namespace ErdosSzekeresLocalized

open Classical

/-- A colouring of triples. -/
abbrev Col := ℕ → ℕ → ℕ → Bool

/-- `Path col b l`: `l` is strictly increasing and every three consecutive entries have colour `b`. -/
def Path (col : Col) (b : Bool) : List ℕ → Prop
  | [] => True
  | [_] => True
  | [x, y] => x < y
  | x :: y :: z :: t => x < y ∧ col x y z = b ∧ Path col b (y :: z :: t)

variable {col : Col} {b : Bool}

lemma path_cons3 {x y z : ℕ} {t : List ℕ} :
    Path col b (x :: y :: z :: t) ↔ x < y ∧ col x y z = b ∧ Path col b (y :: z :: t) := Iff.rfl

lemma path_chain : ∀ {l : List ℕ}, Path col b l → l.IsChain (· < ·)
  | [], _ => by simp
  | [_], _ => by simp
  | [x, y], h => List.IsChain.cons_cons h (by simp)
  | x :: y :: z :: t, h => by
      obtain ⟨hxy, -, h'⟩ := h
      exact List.IsChain.cons_cons hxy (path_chain h')

lemma path_pairwise {l : List ℕ} (h : Path col b l) : l.Pairwise (· < ·) :=
  (List.isChain_iff_pairwise).1 (path_chain h)

lemma path_nodup {l : List ℕ} (h : Path col b l) : l.Nodup :=
  (path_pairwise h).imp (fun h => ne_of_lt h)

/-- Appending a vertex to a path whose last two vertices are `x, y`. -/
lemma path_snoc : ∀ (l : List ℕ) {x y z : ℕ},
    Path col b (l ++ [x, y]) → y < z → col x y z = b → Path col b (l ++ [x, y, z])
  | [], x, y, z, h, hyz, hc => by
      simp only [List.nil_append] at h ⊢
      exact ⟨h, hc, hyz⟩
  | [a], x, y, z, h, hyz, hc => by
      simp only [List.singleton_append] at h ⊢
      obtain ⟨hax, hc', hxy⟩ := h
      exact ⟨hax, hc', hxy, hc, hyz⟩
  | [a, a'], x, y, z, h, hyz, hc => by
      simp only [List.cons_append, List.nil_append] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, h2, path_snoc [a'] h3 hyz hc⟩
  | a :: a' :: a'' :: l, x, y, z, h, hyz, hc => by
      simp only [List.cons_append] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, h2, by simpa using path_snoc (a' :: a'' :: l) (by simpa using h3) hyz hc⟩

lemma path_last_lt {l : List ℕ} {x y : ℕ} (h : Path col b (l ++ [x, y])) : x < y := by
  have := path_pairwise h
  rw [List.pairwise_append] at this
  simpa using this.2.1

lemma path_pair {x y : ℕ} (h : x < y) : Path col b [x, y] := h

/-- `l` lies in `S`. -/
def IsIn (S : Finset ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x ∈ S

lemma length_le_card {S : Finset ℕ} {l : List ℕ} (h : Path col b l) (hS : IsIn S l) :
    l.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup (path_nodup h)]
  exact Finset.card_le_card (fun x hx => hS x (List.mem_toFinset.1 hx))

/-- The property "some `b`-path in `S` through `p` has length `k`". -/
def HasLen (col : Col) (b : Bool) (S : Finset ℕ) (p k : ℕ) : Prop :=
  ∃ l, Path col b l ∧ IsIn S l ∧ p ∈ l ∧ l.length = k

/-- Largest length of a `b`-path in `S` through `p` (0 if `p ∉ S`). -/
noncomputable def len (col : Col) (b : Bool) (S : Finset ℕ) (p : ℕ) : ℕ :=
  Nat.findGreatest (HasLen col b S p) S.card

lemma hasLen_one {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : HasLen col b S p 1 :=
  ⟨[p], trivial, by simpa [IsIn] using hp, by simp, rfl⟩

lemma card_pos {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : 1 ≤ S.card :=
  Finset.card_pos.2 ⟨p, hp⟩

/-- A longest path through `p` exists. -/
lemma len_spec {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : HasLen col b S p (len col b S p) :=
  Nat.findGreatest_spec (card_pos hp) (hasLen_one hp)

lemma le_len {S : Finset ℕ} {p : ℕ} {l : List ℕ} (h : Path col b l) (hS : IsIn S l) (hp : p ∈ l) :
    l.length ≤ len col b S p :=
  Nat.le_findGreatest (length_le_card h hS) ⟨l, h, hS, hp, rfl⟩

lemma one_le_len {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : 1 ≤ len col b S p :=
  Nat.le_findGreatest (card_pos hp) (hasLen_one hp)

lemma len_le_card (S : Finset ℕ) (p : ℕ) : len col b S p ≤ S.card := Nat.findGreatest_le _

lemma len_mono {A S : Finset ℕ} (hAS : A ⊆ S) {p : ℕ} (hp : p ∈ A) :
    len col b A p ≤ len col b S p := by
  obtain ⟨l, h, hA, hpl, hlen⟩ := len_spec (col := col) (b := b) hp
  rw [← hlen]
  exact le_len h (fun x hx => hAS (hA x hx)) hpl

/-- With two or more vertices, every vertex lies on a path of length 2 of either colour. -/
lemma two_le_len {S : Finset ℕ} (hS : 2 ≤ S.card) {p : ℕ} (hp : p ∈ S) : 2 ≤ len col b S p := by
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ S, q ≠ p := by
    by_contra hcon
    push Not at hcon
    have : S ⊆ {p} := fun x hx => by simpa using hcon x hx
    have := Finset.card_le_card this
    simp at this; omega
  rcases lt_or_gt_of_ne hqp with h | h
  · exact le_len (l := [q, p]) (path_pair h) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by simp)
  · exact le_len (l := [p, q]) (path_pair h) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by simp)

/-- A locally longest `b`-path of `S`: a `b`-path in `S` that is a longest one through one of its vertices. -/
def LL (col : Col) (b : Bool) (S : Finset ℕ) (l : List ℕ) : Prop :=
  Path col b l ∧ IsIn S l ∧ ∃ p ∈ l, l.length = len col b S p

/-- Right ends of the locally longest `true`-paths (cups). -/
noncomputable def B (col : Col) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => ∃ l, LL col true S (l ++ [q]))

/-- Key lemma: the first vertex of a locally longest `false`-path (cap) is not in `B`. -/
lemma head_not_mem_B {S : Finset ℕ} (hS : 2 ≤ S.card) {h m : ℕ} {rest : List ℕ}
    (hL : LL col false S (h :: m :: rest)) : h ∉ B col S := by
  intro hB
  obtain ⟨-, K, hKpath, hKin, r, hr, hKlen⟩ := Finset.mem_filter.1 hB
  obtain ⟨hLpath, hLin, p, hp, hLlen⟩ := hL
  -- the cup K ++ [h] has length ≥ 2, so it ends with u, h
  have hK2 : 2 ≤ (K ++ [h]).length := by
    have := two_le_len (col := col) (b := true) hS (hKin r hr); omega
  rcases List.eq_nil_or_concat K with rfl | ⟨K', u, rfl⟩
  · simp at hK2
  simp only [List.concat_eq_append] at hKpath hKin hKlen hK2 hr
  have hKpath' : Path col true (K' ++ [u, h]) := by simpa using hKpath
  have hhm : h < m := (List.pairwise_cons.1 (path_pairwise hLpath)).1 m (by simp)
  have hmS : m ∈ S := hLin m (by simp)
  cases hc : col u h m
  · -- the cap extends to the left by u
    have hu : u < h := path_last_lt hKpath'
    have hnew : Path col false (u :: h :: m :: rest) := ⟨hu, hc, hLpath⟩
    have hin : IsIn S (u :: h :: m :: rest) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hKin x (by simp)
      · exact hLin x hx
    have := le_len hnew hin (List.mem_cons_of_mem _ hp)
    simp only [List.length_cons] at this hLlen
    omega
  · -- the cup extends to the right by m
    have hnew : Path col true (K' ++ [u, h, m]) := path_snoc K' hKpath' hhm hc
    have hin : IsIn S (K' ++ [u, h, m]) := by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl | rfl
      · exact hKin x (by simp [hx])
      · exact hKin x (by simp)
      · exact hKin x (by simp)
      · exact hmS
    have hr' : r ∈ K' ++ [u, h, m] := by
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hr ⊢
      tauto
    have := le_len hnew hin hr'
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at this hKlen
    omega

/-- On `S \ B` every cup length drops. -/
lemma len_true_drop {S : Finset ℕ} {p : ℕ} (hp : p ∈ S \ B col S) :
    len col true (S \ B col S) p + 1 ≤ len col true S p := by
  obtain ⟨l, hl, hin, hpl, hlen⟩ := len_spec (col := col) (b := true) hp
  have hinS : IsIn S l := fun x hx => (Finset.mem_sdiff.1 (hin x hx)).1
  have hle := le_len hl hinS hpl
  by_contra hcon
  have heq : l.length = len col true S p := by omega
  rcases List.eq_nil_or_concat l with rfl | ⟨l', q, rfl⟩
  · simp at hpl
  simp only [List.concat_eq_append] at *
  have hq : q ∈ S \ B col S := hin q (by simp)
  apply (Finset.mem_sdiff.1 hq).2
  exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hq).1, l', hl, hinS, p, hpl, heq⟩

/-- On `B` every cap length drops. -/
lemma len_false_drop {S : Finset ℕ} (hS : 2 ≤ S.card) {p : ℕ} (hp : p ∈ B col S) :
    len col false (B col S) p + 1 ≤ len col false S p := by
  obtain ⟨l, hl, hin, hpl, hlen⟩ := len_spec (col := col) (b := false) hp
  have hinS : IsIn S l := fun x hx => (Finset.mem_filter.1 (hin x hx)).1
  have hle := le_len hl hinS hpl
  by_contra hcon
  have heq : l.length = len col false S p := by omega
  have h2 : 2 ≤ l.length := by
    have := two_le_len (col := col) (b := false) hS (hinS p hpl); omega
  match l, hl, hin, hpl, heq, h2 with
  | h :: m :: rest, hl, hin, hpl, heq, _ =>
    exact head_not_mem_B hS ⟨hl, hinS, p, hpl, heq⟩ (hin h (by simp))

lemma B_subset (S : Finset ℕ) : B col S ⊆ S := Finset.filter_subset _ _

lemma B_nonempty {S : Finset ℕ} (hS : S.Nonempty) : (B col S).Nonempty := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨l, hl, hin, hpl, hlen⟩ := len_spec (col := col) (b := true) hp
  rcases List.eq_nil_or_concat l with rfl | ⟨l', q, rfl⟩
  · simp at hpl
  simp only [List.concat_eq_append] at *
  exact ⟨q, Finset.mem_filter.2 ⟨hin q (by simp), l', hl, hin, p, hpl, hlen⟩⟩

lemma sdiff_B_nonempty {S : Finset ℕ} (hS : 2 ≤ S.card) : (S \ B col S).Nonempty := by
  obtain ⟨p, hp⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨l, hl, hin, hpl, hlen⟩ := len_spec (col := col) (b := false) hp
  have h2 : 2 ≤ l.length := by have := two_le_len (col := col) (b := false) hS hp; omega
  match l, hl, hin, hpl, hlen, h2 with
  | h :: m :: rest, hl, hin, hpl, hlen, _ =>
    exact ⟨h, Finset.mem_sdiff.2 ⟨hin h (by simp), head_not_mem_B hS ⟨hl, hin, p, hpl, hlen⟩⟩⟩

lemma len_singleton {p : ℕ} : len col b {p} p = 1 := by
  have h1 := one_le_len (col := col) (b := b) (Finset.mem_singleton_self p)
  have h2 := len_le_card (col := col) (b := b) {p} p
  simp at h2; omega

/-- The weight of a vertex. -/
noncomputable def w (col : Col) (t : ℝ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  t ^ (len col true S p - 1) * (1 - t) ^ (len col false S p - 1)

/-- **Localized cups–caps inequality.** For every colouring of triples, every finite vertex set
`S` and every `t ∈ [0,1]`:  `∑_{p∈S} t^(c(p)-1) (1-t)^(d(p)-1) ≤ 1`. -/
theorem localized (col : Col) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ S : Finset ℕ, ∑ p ∈ S, w col t S p ≤ 1 := by
  intro S
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S
  subst hn
  rcases Nat.lt_or_ge S.card 2 with hlt | hS
  · -- at most one vertex
    rcases Nat.lt_succ_iff.1 hlt |>.lt_or_eq with h0 | h1
    · have : S = ∅ := Finset.card_eq_zero.1 (by omega)
      simp [this]
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
      rw [Finset.sum_singleton]; unfold w; rw [len_singleton, len_singleton]; simp
  have hAlt : (S \ B col S).card < S.card := Finset.card_lt_card
    (Finset.sdiff_ssubset (B_subset S) (B_nonempty (Finset.card_pos.1 (by omega))))
  have hBlt : (B col S).card < S.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨B_subset S, fun heq => ?_⟩
    obtain ⟨x, hx⟩ := sdiff_B_nonempty (col := col) hS
    rw [Finset.mem_sdiff, heq] at hx; exact hx.2 hx.1
  have hA := ih _ hAlt (S \ B col S) rfl
  have hB := ih _ hBlt (B col S) rfl
  have h1t : 0 ≤ 1 - t := by linarith
  -- pointwise comparison on (S \ B col S)
  have hwA : ∀ p ∈ (S \ B col S), w col t S p ≤ t * w col t (S \ B col S) p := by
    intro p hp
    have hd := len_true_drop (col := col) hp
    have hc1 := one_le_len (col := col) (b := true) hp
    have hmono := len_mono (col := col) (b := false) Finset.sdiff_subset hp
    have hd1 := one_le_len (col := col) (b := false) hp
    unfold w
    rw [← mul_assoc, ← pow_succ']
    apply mul_le_mul _ _ (pow_nonneg h1t _) (pow_nonneg ht0 _)
    · exact pow_le_pow_of_le_one ht0 ht1 (by omega)
    · exact pow_le_pow_of_le_one h1t (by linarith) (by omega)
  have hwB : ∀ p ∈ (B col S), w col t S p ≤ (1 - t) * w col t (B col S) p := by
    intro p hp
    have hd := len_false_drop (col := col) hS hp
    have hd1 := one_le_len (col := col) (b := false) hp
    have hmono := len_mono (col := col) (b := true) (B_subset S) hp
    have hc1 := one_le_len (col := col) (b := true) hp
    unfold w
    rw [mul_left_comm, ← pow_succ']
    apply mul_le_mul _ _ (pow_nonneg h1t _) (pow_nonneg ht0 _)
    · exact pow_le_pow_of_le_one ht0 ht1 (by omega)
    · exact pow_le_pow_of_le_one h1t (by linarith) (by omega)
  have hsplit : ∑ p ∈ S, w col t S p = ∑ p ∈ (S \ B col S), w col t S p + ∑ p ∈ (B col S), w col t S p := by
    exact (Finset.sum_sdiff (B_subset S)).symm
  calc ∑ p ∈ S, w col t S p
      = ∑ p ∈ (S \ B col S), w col t S p + ∑ p ∈ (B col S), w col t S p := hsplit
    _ ≤ ∑ p ∈ (S \ B col S), t * w col t (S \ B col S) p + ∑ p ∈ (B col S), (1 - t) * w col t (B col S) p :=
        add_le_add (Finset.sum_le_sum hwA) (Finset.sum_le_sum hwB)
    _ = t * ∑ p ∈ (S \ B col S), w col t (S \ B col S) p + (1 - t) * ∑ p ∈ (B col S), w col t (B col S) p := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ t * 1 + (1 - t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hA ht0) (mul_le_mul_of_nonneg_left hB h1t)
    _ = 1 := by ring

/-- The case `t = 1/2`: `∑_{p∈S} 2^(2 - c(p) - d(p)) ≤ 1`. -/
theorem localized_half (col : Col) (S : Finset ℕ) :
    ∑ p ∈ S, (1/2 : ℝ) ^ (len col true S p - 1 + (len col false S p - 1)) ≤ 1 := by
  have := localized col (t := 1/2) (by norm_num) (by norm_num) S
  refine le_trans (le_of_eq ?_) this
  apply Finset.sum_congr rfl
  intro p _
  unfold w
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, ← pow_add]

/-! ## The start/end form

`st S v` = longest `true`-path in `S` starting at `v`; `en S t` = longest `false`-path in `S` ending at `t`.
Theorem `localized_startend`: `∑ t^(st-1) (1-t)^(en-1) ≤ 1`.  Since `st ≤ c` and `en ≤ d` it implies
`localized`.  (Statement and proof idea from a parallel session, note 345 of claude-thinking-space.) -/

section StartEnd

/-- Paths in `S` with an anchor condition `A l p`, of length `k`. -/
def HasA (col : Col) (b : Bool) (S : Finset ℕ) (A : List ℕ → ℕ → Prop) (p k : ℕ) : Prop :=
  ∃ l, Path col b l ∧ IsIn S l ∧ A l p ∧ l.length = k

noncomputable def lenA (col : Col) (b : Bool) (S : Finset ℕ) (A : List ℕ → ℕ → Prop) (p : ℕ) : ℕ :=
  Nat.findGreatest (HasA col b S A p) S.card

variable {A : List ℕ → ℕ → Prop}

lemma hasA_one {S : Finset ℕ} {p : ℕ} (hA : A [p] p) (hp : p ∈ S) : HasA col b S A p 1 :=
  ⟨[p], trivial, by simpa [IsIn] using hp, hA, rfl⟩

lemma lenA_spec {S : Finset ℕ} {p : ℕ} (hA : A [p] p) (hp : p ∈ S) :
    HasA col b S A p (lenA col b S A p) :=
  Nat.findGreatest_spec (card_pos hp) (hasA_one hA hp)

lemma le_lenA {S : Finset ℕ} {p : ℕ} {l : List ℕ} (h : Path col b l) (hS : IsIn S l) (hp : A l p) :
    l.length ≤ lenA col b S A p :=
  Nat.le_findGreatest (length_le_card h hS) ⟨l, h, hS, hp, rfl⟩

lemma one_le_lenA {S : Finset ℕ} {p : ℕ} (hA : A [p] p) (hp : p ∈ S) : 1 ≤ lenA col b S A p :=
  Nat.le_findGreatest (card_pos hp) (hasA_one hA hp)

lemma lenA_mono {T S : Finset ℕ} (hTS : T ⊆ S) {p : ℕ} (hA : A [p] p) (hp : p ∈ T) :
    lenA col b T A p ≤ lenA col b S A p := by
  obtain ⟨l, h, hT, hpl, hlen⟩ := lenA_spec (col := col) (b := b) hA hp
  rw [← hlen]
  exact le_lenA h (fun x hx => hTS (hT x hx)) hpl

/-- Anchors: the path starts at `p`, resp. ends at `p`. -/
def Starts (l : List ℕ) (p : ℕ) : Prop := l.head? = some p
def Ends (l : List ℕ) (p : ℕ) : Prop := l.getLast? = some p

lemma starts_single (p : ℕ) : Starts [p] p := rfl
lemma ends_single (p : ℕ) : Ends [p] p := rfl

noncomputable def st (col : Col) (S : Finset ℕ) (p : ℕ) : ℕ := lenA col true S Starts p
noncomputable def en (col : Col) (S : Finset ℕ) (p : ℕ) : ℕ := lenA col false S Ends p

/-- A path that is a longest `true`-path from its own first vertex. -/
def LongFrom (col : Col) (S : Finset ℕ) (l : List ℕ) : Prop :=
  Path col true l ∧ IsIn S l ∧ ∃ r, Starts l r ∧ l.length = st col S r

/-- Last vertices of such paths. -/
noncomputable def S1 (col : Col) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => ∃ l, LongFrom col S l ∧ Ends l q)

lemma S1_subset (S : Finset ℕ) : S1 col S ⊆ S := Finset.filter_subset _ _

/-- In a path the first vertex is below every later one. -/
lemma head_lt_of_mem {x : ℕ} {l : List ℕ} (h : Path col b (x :: l)) {y : ℕ} (hy : y ∈ l) : x < y :=
  (List.pairwise_cons.1 (path_pairwise h)).1 y hy

/-- With two or more vertices, `st` or `en` of any vertex exceeds 1 unless it is an end. -/
lemma exists_other {S : Finset ℕ} (hS : 2 ≤ S.card) {p : ℕ} (hp : p ∈ S) : ∃ q ∈ S, q ≠ p := by
  by_contra hcon
  push Not at hcon
  have : S ⊆ {p} := fun x hx => by simpa using hcon x hx
  have := Finset.card_le_card this
  simp at this; omega

lemma isIn_pair {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : IsIn S [a, b] := by
  intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption

lemma getLast?_append_pair {l : List ℕ} {x y : ℕ} : (l ++ [x, y]).getLast? = some y := by
  simp

/-- If `q ∈ S1` then `q` is the last vertex of a path `K ++ [q]` that is longest from its first vertex. -/
lemma S1_witness {S : Finset ℕ} {q : ℕ} (hq : q ∈ S1 col S) :
    ∃ K r, Path col true (K ++ [q]) ∧ IsIn S (K ++ [q]) ∧ Starts (K ++ [q]) r ∧
      (K ++ [q]).length = st col S r := by
  obtain ⟨-, L, ⟨hLp, hLin, r, hr, hLlen⟩, hLq⟩ := Finset.mem_filter.1 hq
  rcases List.eq_nil_or_concat L with rfl | ⟨K, q', rfl⟩
  · simp [Ends] at hLq
  simp only [List.concat_eq_append] at *
  have : q' = q := by simpa [Ends] using hLq
  subst this
  exact ⟨K, r, hLp, hLin, hr, hLlen⟩

/-- The last vertex `q` of such a path, with `|S| ≥ 2`: some `x < q` in `S` exists, and
if the path has length ≥ 2 its second-to-last vertex is such an `x`; the path can be
continued at the right by any `y > q`. Used twice below. -/
lemma S1_has_pred {S : Finset ℕ} (hS : 2 ≤ S.card) {q : ℕ} (hq : q ∈ S1 col S) :
    (∃ K u r, Path col true (K ++ [u, q]) ∧ IsIn S (K ++ [u, q]) ∧ Starts (K ++ [u, q]) r ∧
      (K ++ [u, q]).length = st col S r) ∨
    (st col S q = 1 ∧ ∀ y ∈ S, y ≤ q) := by
  obtain ⟨K, r, hKp, hKin, hr, hKlen⟩ := S1_witness hq
  rcases List.eq_nil_or_concat K with rfl | ⟨K1, u, rfl⟩
  · right
    have hrq : r = q := by simpa [Starts] using hr.symm
    subst hrq
    refine ⟨by simpa using hKlen.symm, fun y hy => ?_⟩
    by_contra hlt; push Not at hlt
    have := le_lenA (col := col) (b := true) (A := Starts) (path_pair hlt)
      (isIn_pair (hKin _ (by simp)) hy) rfl
    simp at hKlen this; unfold st at hKlen; omega
  · left
    simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at *
    exact ⟨K1, u, r, by simpa using hKp, by simpa using hKin, by simpa using hr, by simpa using hKlen⟩

/-- Key lemma of the start/end form: on `S1` every `en` drops. -/
lemma en_drop {S : Finset ℕ} (hS : 2 ≤ S.card) {t : ℕ} (ht : t ∈ S1 col S) :
    en col (S1 col S) t + 1 ≤ en col S t := by
  obtain ⟨Bl, hBp, hBin, hBt, hBlen⟩ := lenA_spec (col := col) (b := false) (ends_single t) ht
  have hBinS : IsIn S Bl := fun x hx => S1_subset S (hBin x hx)
  have hle := le_lenA hBp hBinS hBt
  by_contra hcon
  have heq : Bl.length = en col S t := by unfold en; unfold en at hcon; omega
  rcases Bl with _ | ⟨b1, _ | ⟨b2, rest⟩⟩
  · simp [Ends] at hBt
  · -- Bl = [t]: en S t = 1
    have hb1 : b1 = t := by simpa [Ends] using hBt
    subst hb1
    have hen1 : en col S b1 = 1 := by simpa using heq.symm
    rcases S1_has_pred hS ht with ⟨K, u, r, hKp, hKin, -, -⟩ | ⟨hst1, hmax⟩
    · have hu : u < b1 := path_last_lt hKp
      have := le_lenA (col := col) (b := false) (A := Ends) (path_pair hu)
        (isIn_pair (hKin _ (by simp)) (hKin _ (by simp))) rfl
      unfold en at hen1; simp at this; omega
    · obtain ⟨v, hv, hvq⟩ := exists_other hS (S1_subset S ht)
      have hlt : v < b1 := lt_of_le_of_ne (hmax v hv) hvq
      have := le_lenA (col := col) (b := false) (A := Ends) (path_pair hlt)
        (isIn_pair hv (S1_subset S ht)) rfl
      unfold en at hen1; simp at this; omega
  · have hb1 : b1 ∈ S1 col S := hBin b1 (by simp)
    have hb12 : b1 < b2 := head_lt_of_mem hBp (by simp)
    have hb2S : b2 ∈ S := hBinS b2 (by simp)
    rcases S1_has_pred hS hb1 with ⟨K, u, r, hKp, hKin, hr, hKlen⟩ | ⟨hst1, hmax⟩
    · cases hc : col u b1 b2
      · -- the blue path extends to the left by u
        have hu : u < b1 := path_last_lt hKp
        have hnew : Path col false (u :: b1 :: b2 :: rest) := ⟨hu, hc, hBp⟩
        have hin : IsIn S (u :: b1 :: b2 :: rest) := by
          intro x hx
          rcases List.mem_cons.1 hx with hx | hx
          · exact hx ▸ hKin _ (by simp)
          · exact hBinS x hx
        have hend : Ends (u :: b1 :: b2 :: rest) t := by
          simpa [Ends, List.getLast?_cons_cons] using hBt
        have := le_lenA hnew hin hend
        simp only [List.length_cons] at this heq
        unfold en at heq; omega
      · -- the red path extends to the right by b2
        have hnew : Path col true (K ++ [u, b1, b2]) := path_snoc K hKp hb12 hc
        have hin : IsIn S (K ++ [u, b1, b2]) := by
          intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | hx | hx | hx
          · exact hKin x (by simp [hx])
          · exact hx ▸ hKin _ (by simp)
          · exact hx ▸ hKin _ (by simp)
          · exact hx ▸ hb2S
        have hst : Starts (K ++ [u, b1, b2]) r := by
          rcases K with _ | ⟨k, K⟩ <;> simpa [Starts] using hr
        have := le_lenA hnew hin hst
        simp only [List.length_append, List.length_cons, List.length_nil] at this hKlen
        unfold st at hKlen; omega
    · -- st S b1 = 1, but [b1, b2] starts at b1
      have := le_lenA (col := col) (b := true) (A := Starts) (path_pair hb12)
        (isIn_pair (S1_subset S hb1) hb2S) rfl
      unfold st at hst1; simp at this; omega

/-- On `S \ S1` every `st` drops. -/
lemma st_drop {S : Finset ℕ} {p : ℕ} (hp : p ∈ S \ S1 col S) :
    st col (S \ S1 col S) p + 1 ≤ st col S p := by
  obtain ⟨l, hl, hin, hpl, hlen⟩ := lenA_spec (col := col) (b := true) (starts_single p) hp
  have hinS : IsIn S l := fun x hx => (Finset.mem_sdiff.1 (hin x hx)).1
  have hle := le_lenA hl hinS hpl
  by_contra hcon
  have heq : l.length = st col S p := by unfold st; unfold st at hcon; omega
  rcases List.eq_nil_or_concat l with rfl | ⟨l', q, rfl⟩
  · simp [Starts] at hpl
  simp only [List.concat_eq_append] at *
  have hq : q ∈ S \ S1 col S := hin q (by simp)
  apply (Finset.mem_sdiff.1 hq).2
  exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hq).1, l' ++ [q], ⟨hl, hinS, p, hpl, heq⟩, by simp [Ends]⟩

lemma S1_nonempty {S : Finset ℕ} (hS : S.Nonempty) : (S1 col S).Nonempty := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨l, hl, hin, hpl, hlen⟩ := lenA_spec (col := col) (b := true) (starts_single p) hp
  rcases List.eq_nil_or_concat l with rfl | ⟨l', q, rfl⟩
  · simp [Starts] at hpl
  simp only [List.concat_eq_append] at *
  exact ⟨q, Finset.mem_filter.2 ⟨hin q (by simp), l' ++ [q], ⟨hl, hin, p, hpl, hlen⟩, by simp [Ends]⟩⟩

/-- The least vertex is never in `S1` (when `|S| ≥ 2`). -/
lemma sdiff_S1_nonempty {S : Finset ℕ} (hS : 2 ≤ S.card) : (S \ S1 col S).Nonempty := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨S.min' hne, Finset.mem_sdiff.2 ⟨S.min'_mem hne, fun hm => ?_⟩⟩
  rcases S1_has_pred hS hm with ⟨K, u, r, hKp, hKin, -, -⟩ | ⟨-, hmax⟩
  · have hu : u < S.min' hne := path_last_lt hKp
    have := S.min'_le u (hKin u (by simp))
    omega
  · obtain ⟨v, hv, hvq⟩ := exists_other hS (S.min'_mem hne)
    have h1 := hmax v hv
    have h2 := S.min'_le v hv
    omega

noncomputable def w2 (col : Col) (t : ℝ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  t ^ (st col S p - 1) * (1 - t) ^ (en col S p - 1)

lemma lenA_singleton {p : ℕ} (hA : A [p] p) : lenA col b {p} A p = 1 := by
  have h1 := one_le_lenA (col := col) (b := b) hA (Finset.mem_singleton_self p)
  have h2 : lenA col b {p} A p ≤ ({p} : Finset ℕ).card := Nat.findGreatest_le _
  simp at h2; omega

/-- **Localized cups–caps inequality, start/end form.** -/
theorem localized_startend (col : Col) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ S : Finset ℕ, ∑ p ∈ S, w2 col t S p ≤ 1 := by
  intro S
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S
  subst hn
  rcases Nat.lt_or_ge S.card 2 with hlt | hS
  · rcases Nat.lt_succ_iff.1 hlt |>.lt_or_eq with h0 | h1
    · have : S = ∅ := Finset.card_eq_zero.1 (by omega)
      simp [this]
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
      rw [Finset.sum_singleton]; unfold w2 st en
      rw [lenA_singleton (starts_single p), lenA_singleton (ends_single p)]; simp
  have hAlt : (S \ S1 col S).card < S.card := Finset.card_lt_card
    (Finset.sdiff_ssubset (S1_subset S) (S1_nonempty (Finset.card_pos.1 (by omega))))
  have hBlt : (S1 col S).card < S.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨S1_subset S, fun heq => ?_⟩
    obtain ⟨x, hx⟩ := sdiff_S1_nonempty (col := col) hS
    rw [Finset.mem_sdiff, heq] at hx; exact hx.2 hx.1
  have hA := ih _ hAlt (S \ S1 col S) rfl
  have hB := ih _ hBlt (S1 col S) rfl
  have h1t : 0 ≤ 1 - t := by linarith
  have hwA : ∀ p ∈ S \ S1 col S, w2 col t S p ≤ t * w2 col t (S \ S1 col S) p := by
    intro p hp
    have hd := st_drop (col := col) hp
    have hc1 := one_le_lenA (col := col) (b := true) (starts_single p) hp
    have hmono := lenA_mono (col := col) (b := false) Finset.sdiff_subset (ends_single p) hp
    have hd1 := one_le_lenA (col := col) (b := false) (ends_single p) hp
    unfold w2 st en at *
    rw [← mul_assoc, ← pow_succ']
    apply mul_le_mul _ _ (pow_nonneg h1t _) (pow_nonneg ht0 _)
    · exact pow_le_pow_of_le_one ht0 ht1 (by omega)
    · exact pow_le_pow_of_le_one h1t (by linarith) (by omega)
  have hwB : ∀ p ∈ S1 col S, w2 col t S p ≤ (1 - t) * w2 col t (S1 col S) p := by
    intro p hp
    have hd := en_drop (col := col) hS hp
    have hd1 := one_le_lenA (col := col) (b := false) (ends_single p) hp
    have hmono := lenA_mono (col := col) (b := true) (S1_subset S) (starts_single p) hp
    have hc1 := one_le_lenA (col := col) (b := true) (starts_single p) hp
    unfold w2 st en at *
    rw [mul_left_comm, ← pow_succ']
    apply mul_le_mul _ _ (pow_nonneg h1t _) (pow_nonneg ht0 _)
    · exact pow_le_pow_of_le_one ht0 ht1 (by omega)
    · exact pow_le_pow_of_le_one h1t (by linarith) (by omega)
  calc ∑ p ∈ S, w2 col t S p
      = ∑ p ∈ S \ S1 col S, w2 col t S p + ∑ p ∈ S1 col S, w2 col t S p :=
        (Finset.sum_sdiff (S1_subset S)).symm
    _ ≤ ∑ p ∈ S \ S1 col S, t * w2 col t (S \ S1 col S) p
          + ∑ p ∈ S1 col S, (1 - t) * w2 col t (S1 col S) p :=
        add_le_add (Finset.sum_le_sum hwA) (Finset.sum_le_sum hwB)
    _ = t * ∑ p ∈ S \ S1 col S, w2 col t (S \ S1 col S) p
          + (1 - t) * ∑ p ∈ S1 col S, w2 col t (S1 col S) p := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ t * 1 + (1 - t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hA ht0) (mul_le_mul_of_nonneg_left hB h1t)
    _ = 1 := by ring

end StartEnd

end ErdosSzekeresLocalized
