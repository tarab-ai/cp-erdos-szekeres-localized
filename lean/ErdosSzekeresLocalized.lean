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

end ErdosSzekeresLocalized
