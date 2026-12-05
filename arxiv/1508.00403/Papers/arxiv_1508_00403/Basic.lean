module

public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.DistanceCode
public import PaperLib.Combinatorics.Words.DeBruijnGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Undirected De Bruijn Identifying Codes: Shared Foundations (`arXiv:1508.00403v1`)

Shared definitions, metric-ball separation tools, prefix-fiber and prefix-pattern APIs, and
background characterizations for Victoria Horan's preprint
*"On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs"* (`arXiv:1508.00403v1`).

## Main declarations

* `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_iff_isTTwinFree`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_iff_not_hasTTwins`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_iff_forall_ball_ne`:
  Section 1 (Fact 1.3) twin-freeness and ball-distinctness characterizations on `deBruijnGraph α n`.
* `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_iff_of_card_eq`,
  `Papers.arxiv_1508_00403.deBruijnGraph_ballIdentCodeNum_eq_of_card_eq`:
  alphabet transport between arbitrary finite alphabets of cardinality `d` and `Fin d`.
* `Papers.arxiv_1508_00403.prefixVertex`, `Papers.arxiv_1508_00403.prefixFiber`,
  `Papers.arxiv_1508_00403.prefixFiber_subset_metricBall`,
  `Papers.arxiv_1508_00403.prefixFiber_disjoint_of_take_ne`,
  `Papers.arxiv_1508_00403.mkPrefixFiber`,
  `Papers.arxiv_1508_00403.exists_diff_metricBall_of_prefix_not_mem`:
  the `[d]^t ⊕ y₁…y_{n-t}` prefix-shift fiber and the ball-separation criterion.
* `Papers.arxiv_1508_00403.prefixPattern`,
  `Papers.arxiv_1508_00403.prefixPattern_subset_of_le`,
  `Papers.arxiv_1508_00403.ncard_prefixPattern_le`,
  `Papers.arxiv_1508_00403.sum_Icc_two_mul_pow_half_eq`,
  `Papers.arxiv_1508_00403.two_mul_sum_range_pow_lt_pow`:
  prefix-pattern families, cardinality bounds, and the strict `2 * ∑ j < t, d^j < d^t` bound for
  `3 ≤ d` and `1 ≤ t`.
* `Papers.arxiv_1508_00403.HoranDeBruijnIdentifiableConjecture`:
  Section 4 open conjecture for `d ≥ 3`, `n ≥ 2`, `1 ≤ t ≤ n - 1`.

## Source correspondence

Corresponds to Section 1 and Section 4 (item 2) of `main.tex` (`arXiv:1508.00403v1`):
* Definition 1.1 ($t$-identifying codes and $t$-identifiability):
  `SimpleGraph.IsBallIdentifyingCode`, `SimpleGraph.IsBallIdentifiable` (with default $t = 1$).
* Definition 1.2 ($t$-twins): `SimpleGraph.HasTTwins`, `SimpleGraph.IsTTwinFree`.
* Fact 1.3 ("A graph is $t$-identifiable if and only if it does not contain any $t$-twins"):
  `SimpleGraph.isBallIdentifiable_iff_not_hasTTwins` and
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_iff_not_hasTTwins`.
* Definition 1.4 ($\mathcal{S}(d, n)$, $\vec{\mathcal{B}}(d, n)$, and $\mathcal{B}(d, n)$):
  `DeBruijnVertex (Fin d) n`, `deBruijnDigraph (Fin d) n`, `deBruijnGraph (Fin d) n`.
* Section 4 Future Work item 2 (conjecture for $d \ge 3$, $n \ge 2$, $1 \le t \le n - 1$):
  `Papers.arxiv_1508_00403.HoranDeBruijnIdentifiableConjecture`.

## Formalization notes

None in this foundational module; see `README.md` (`## Formalization Notes`) and
`Papers/arxiv_1508_00403/Errata.lean` for Section 2 and Section 3 formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_1508_00403

section BackgroundIdentifiability

variable {α β : Type*}

/-- Undirected de Bruijn graph `t`-identifiability is equivalent to `t`-twin-freeness. -/
theorem deBruijnGraph_isBallIdentifiable_iff_isTTwinFree (α : Type*) (n t : ℕ) :
    (deBruijnGraph α n).IsBallIdentifiable t ↔ (deBruijnGraph α n).IsTTwinFree t :=
  (deBruijnGraph α n).isBallIdentifiable_iff_isTTwinFree t

/-- Fact 1.3: `deBruijnGraph α n` is `t`-identifiable if and only if it has no `t`-twins. -/
theorem deBruijnGraph_isBallIdentifiable_iff_not_hasTTwins (α : Type*) (n t : ℕ) :
    (deBruijnGraph α n).IsBallIdentifiable t ↔ ¬ (deBruijnGraph α n).HasTTwins t :=
  (deBruijnGraph α n).isBallIdentifiable_iff_not_hasTTwins t

/-- Explicit ball-separation criterion for `t`-identifiability of `deBruijnGraph α n`. -/
theorem deBruijnGraph_isBallIdentifiable_iff_forall_ball_ne (α : Type*) (n t : ℕ) :
    (deBruijnGraph α n).IsBallIdentifiable t ↔
      ∀ x y : DeBruijnVertex α n, x ≠ y →
        (deBruijnGraph α n).metricBall x t ≠ (deBruijnGraph α n).metricBall y t := by
  rw [deBruijnGraph_isBallIdentifiable_iff_isTTwinFree, SimpleGraph.isTTwinFree_iff]
  refine ⟨fun h x y hne heq ↦ hne (h heq), fun h x y heq ↦ ?_⟩
  by_contra hne
  exact h x y hne heq

/-- Any finite alphabet of cardinality `d` yields a `t`-identifiable de Bruijn graph if and only
if `deBruijnGraph (Fin d) n` is `t`-identifiable. -/
theorem deBruijnGraph_isBallIdentifiable_iff_of_card_eq [Fintype α] {d n t : ℕ}
    (hcard : Fintype.card α = d) :
    (deBruijnGraph α n).IsBallIdentifiable t ↔ (deBruijnGraph (Fin d) n).IsBallIdentifiable t :=
  ((Fintype.equivFinOfCardEq hcard).deBruijnGraphIso n).isBallIdentifiable_iff t

/-- The `t`-identifying code number of `deBruijnGraph α n` depends only on `Fintype.card α`. -/
theorem deBruijnGraph_ballIdentCodeNum_eq_of_card_eq [Fintype α] {d n t : ℕ}
    (hcard : Fintype.card α = d) :
    (deBruijnGraph α n).ballIdentCodeNum t = (deBruijnGraph (Fin d) n).ballIdentCodeNum t :=
  ((Fintype.equivFinOfCardEq hcard).deBruijnGraphIso n).ballIdentCodeNum_eq t

end BackgroundIdentifiability

section PrefixFiberAndPatterns

variable {α : Type*}

/-- The `t`-prefix vertex `x₁…xₜ` of a length-`n` de Bruijn vertex `x` when `t ≤ n`. -/
def prefixVertex {n t : ℕ} (htn : t ≤ n) (x : DeBruijnVertex α n) : DeBruijnVertex α t :=
  DeBruijnVertex.mk (x.val.take t) (by simp [htn])

@[simp, grind =]
lemma val_prefixVertex {n t : ℕ} (htn : t ≤ n) (x : DeBruijnVertex α n) :
    (prefixVertex htn x).val = x.val.take t :=
  rfl

/-- The prefix-shift fiber `[α]^t ⊕ y₁…y_{n-t}` inside `DeBruijnVertex α n`, consisting of all
length-`n` words whose length-`(n - t)` suffix equals `y.val.take (n - t)`. -/
def prefixFiber {n : ℕ} (t : ℕ) (y : DeBruijnVertex α n) : Set (DeBruijnVertex α n) :=
  { z : DeBruijnVertex α n | z.val.drop t = y.val.take (n - t) }

/-- Definitional expansion of `prefixFiber`. -/
lemma prefixFiber_def {n : ℕ} (t : ℕ) (y : DeBruijnVertex α n) :
    prefixFiber t y = { z : DeBruijnVertex α n | z.val.drop t = y.val.take (n - t) } :=
  rfl

/-- Membership characterization for `prefixFiber`. -/
@[simp, grind =]
lemma mem_prefixFiber_iff {n : ℕ} {t : ℕ} {y z : DeBruijnVertex α n} :
    z ∈ prefixFiber t y ↔ z.val.drop t = y.val.take (n - t) :=
  Iff.rfl

/-- Whenever `t ≤ n`, the entire fiber `prefixFiber t y` lies inside the closed `t`-ball around
`y` in `deBruijnGraph α n`. -/
theorem prefixFiber_subset_metricBall {n t : ℕ} (htn : t ≤ n) (y : DeBruijnVertex α n) :
    prefixFiber t y ⊆ (deBruijnGraph α n).metricBall y t := by
  intro z hz
  rw [mem_prefixFiber_iff] at hz
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hzy : z = y := by
      ext1
      simpa [List.take_of_length_le (by simp : y.val.length ≤ n)] using hz
    subst hzy
    exact (deBruijnGraph α n).self_mem_metricBall _ 0
  · refine DeBruijnVertex.IsBFBRel.mem_metricBall (b := 0) (f := t) (c := 0) ?_ (by omega)
    refine DeBruijnVertex.isBFBRel_iff.mpr ⟨Nat.zero_le t, Nat.zero_le t, htn, ?_⟩
    simp only [Nat.sub_zero, List.drop_zero, hz]
    exact List.take_of_length_le (by simp)

/-- Distinct `(n - t)`-prefixes of `x` and `y` force `prefixFiber t x` and `prefixFiber t y` to
be disjoint. -/
theorem prefixFiber_disjoint_of_take_ne {n t : ℕ} {x y : DeBruijnVertex α n}
    (hne : x.val.take (n - t) ≠ y.val.take (n - t)) :
    Disjoint (prefixFiber t x) (prefixFiber t y) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [mem_prefixFiber_iff] at hzx hzy
  exact hne (hzx.symm.trans hzy)

/-- Prepend a length-`t` prefix `p` to `x.val.take (n - t)` when `t ≤ n`, yielding a vertex in
`prefixFiber t x`. -/
def mkPrefixFiber {n t : ℕ} (htn : t ≤ n) (p : DeBruijnVertex α t) (x : DeBruijnVertex α n) :
    DeBruijnVertex α n :=
  DeBruijnVertex.mk (p.val ++ x.val.take (n - t)) (by simp; omega)

@[simp, grind =]
lemma val_mkPrefixFiber {n t : ℕ} (htn : t ≤ n) (p : DeBruijnVertex α t)
    (x : DeBruijnVertex α n) :
    (mkPrefixFiber htn p x).val = p.val ++ x.val.take (n - t) :=
  rfl

@[simp, grind =]
lemma prefixVertex_mkPrefixFiber {n t : ℕ} (htn : t ≤ n) (p : DeBruijnVertex α t)
    (x : DeBruijnVertex α n) :
    prefixVertex htn (mkPrefixFiber htn p x) = p := by
  ext1
  simp

lemma mkPrefixFiber_mem_prefixFiber {n t : ℕ} (htn : t ≤ n) (p : DeBruijnVertex α t)
    (x : DeBruijnVertex α n) :
    mkPrefixFiber htn p x ∈ prefixFiber t x := by
  simp [mem_prefixFiber_iff]

lemma mkPrefixFiber_mem_metricBall {n t : ℕ} (htn : t ≤ n) (p : DeBruijnVertex α t)
    (x : DeBruijnVertex α n) :
    mkPrefixFiber htn p x ∈ (deBruijnGraph α n).metricBall x t :=
  prefixFiber_subset_metricBall htn x (mkPrefixFiber_mem_prefixFiber htn p x)

/-- If `x` and `y` differ on their `(n - t)`-prefixes and `p` avoids all `t`-prefixes of
`metricBall y t \ prefixFiber t y`, then `mkPrefixFiber htn p x` separates `metricBall x t` from
`metricBall y t`. -/
theorem exists_diff_metricBall_of_prefix_not_mem {n t : ℕ} (htn : t ≤ n)
    {x y : DeBruijnVertex α n} (hne : x.val.take (n - t) ≠ y.val.take (n - t))
    {p : DeBruijnVertex α t}
    (hp : p ∉ prefixVertex htn '' ((deBruijnGraph α n).metricBall y t \ prefixFiber t y)) :
    (deBruijnGraph α n).metricBall x t ≠ (deBruijnGraph α n).metricBall y t := by
  intro heq
  have hxmem : mkPrefixFiber htn p x ∈ (deBruijnGraph α n).metricBall x t :=
    mkPrefixFiber_mem_metricBall htn p x
  have hymem : mkPrefixFiber htn p x ∈ (deBruijnGraph α n).metricBall y t := heq ▸ hxmem
  have hnotfib : mkPrefixFiber htn p x ∉ prefixFiber t y :=
    Set.disjoint_left.mp (prefixFiber_disjoint_of_take_ne hne)
      (mkPrefixFiber_mem_prefixFiber htn p x)
  exact hp ⟨mkPrefixFiber htn p x, ⟨hymem, hnotfib⟩, prefixVertex_mkPrefixFiber htn p x⟩

/-- The `t`-prefix pattern `[α]^g ⊕ y_{s+1}…y_{s+t-g}` inside `DeBruijnVertex α t`: length-`t`
words whose suffix after dropping `g` letters matches `(y.val.drop s).take (t - g)`. -/
def prefixPattern {n t : ℕ} (_htn : t ≤ n) (y : DeBruijnVertex α n) (g s : ℕ) :
    Set (DeBruijnVertex α t) :=
  { p : DeBruijnVertex α t | p.val.drop g = (y.val.drop s).take (t - g) }

/-- Definitional expansion of `prefixPattern`. -/
lemma prefixPattern_def {n t : ℕ} (htn : t ≤ n) (y : DeBruijnVertex α n) (g s : ℕ) :
    prefixPattern htn y g s =
      { p : DeBruijnVertex α t | p.val.drop g = (y.val.drop s).take (t - g) } :=
  rfl

/-- Membership characterization for `prefixPattern`. -/
@[simp, grind =]
lemma mem_prefixPattern_iff {n t : ℕ} (htn : t ≤ n) {y : DeBruijnVertex α n} {g s : ℕ}
    {p : DeBruijnVertex α t} :
    p ∈ prefixPattern htn y g s ↔ p.val.drop g = (y.val.drop s).take (t - g) :=
  Iff.rfl

/-- Pattern containment when increasing the free prefix length `g ≤ g'` while fixing the right
endpoint `s + (t - g) = s' + (t - g')` inside `y`. -/
theorem prefixPattern_subset_of_le {n t : ℕ} (htn : t ≤ n) (y : DeBruijnVertex α n)
    {g g' s s' : ℕ} (hgg : g ≤ g') (hg't : g' ≤ t)
    (hend : s + (t - g) = s' + (t - g')) :
    prefixPattern htn y g s ⊆ prefixPattern htn y g' s' := by
  intro p hp
  rw [mem_prefixPattern_iff] at hp ⊢
  have hs : s' = s + (g' - g) := by omega
  have hlen : t - g' = (t - g) - (g' - g) := by omega
  calc p.val.drop g'
      = (p.val.drop g).drop (g' - g) := by
        rw [List.drop_drop]
        congr 1
        omega
    _ = ((y.val.drop s).take (t - g)).drop (g' - g) := by rw [hp]
    _ = (y.val.drop (s + (g' - g))).take ((t - g) - (g' - g)) := by
        rw [List.drop_take, List.drop_drop, Nat.add_comm s (g' - g)]
    _ = (y.val.drop s').take (t - g') := by rw [← hs, ← hlen]

/-- Any prefix pattern with free prefix length `g ≤ t` has cardinality at most
`Fintype.card α ^ g`. -/
theorem ncard_prefixPattern_le [Fintype α] {n t : ℕ} (htn : t ≤ n)
    (y : DeBruijnVertex α n) {g s : ℕ} (hgt : g ≤ t) :
    (prefixPattern htn y g s).ncard ≤ Fintype.card α ^ g := by
  have hinj : Set.InjOn (prefixVertex hgt) (prefixPattern htn y g s) := by
    intro p hp q hq hpq
    rw [mem_prefixPattern_iff] at hp hq
    have htake : p.val.take g = q.val.take g := congrArg DeBruijnVertex.val hpq
    ext1
    rw [← List.take_append_drop g p.val, ← List.take_append_drop g q.val, htake, hp, hq]
  have hcard_le := Set.ncard_le_ncard_of_injOn (prefixVertex hgt)
    (fun p _ ↦ Set.mem_univ (prefixVertex hgt p)) hinj (Set.toFinite _)
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card, DeBruijnVertex.card] using hcard_le

end PrefixFiberAndPatterns

section ArithmeticBounds

/-- Exact identity relating the halved-exponent sum over `1 ≤ i ≤ 2 * t` to
`2 * ∑ j ∈ Finset.range t, d ^ j`. -/
theorem sum_Icc_two_mul_pow_half_eq (d t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * t), d ^ ((2 * t - i) / 2) = 2 * ∑ j ∈ Finset.range t, d ^ j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc 1 (2 * (t + 1)) =
        insert (2 * t + 1) (insert (2 * t + 2) (Finset.Icc 1 (2 * t))) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : 2 * t + 1 ∉ insert (2 * t + 2) (Finset.Icc 1 (2 * t)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : 2 * t + 2 ∉ Finset.Icc 1 (2 * t) := by
      simp only [Finset.mem_Icc]
      omega
    have hsum :
        ∑ i ∈ Finset.Icc 1 (2 * (t + 1)), d ^ ((2 * (t + 1) - i) / 2) =
          d ^ 0 + d ^ 0 + ∑ i ∈ Finset.Icc 1 (2 * t), d ^ ((2 * t - i) / 2 + 1) := by
      rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2]
      have hterm1 : (2 * (t + 1) - (2 * t + 1)) / 2 = 0 := by omega
      have hterm2 : (2 * (t + 1) - (2 * t + 2)) / 2 = 0 := by omega
      rw [hterm1, hterm2, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hsub : (2 * (t + 1) - i) / 2 = (2 * t - i) / 2 + 1 := by omega
      rw [hsub]
    rw [hsum]
    have hpow_succ : ∑ i ∈ Finset.Icc 1 (2 * t), d ^ ((2 * t - i) / 2 + 1) =
        d * ∑ i ∈ Finset.Icc 1 (2 * t), d ^ ((2 * t - i) / 2) := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hpow_succ, ih, Finset.sum_range_succ']
    simp_rw [pow_succ']
    simp only [pow_zero, ← Finset.mul_sum]
    ring

private lemma geom_sum_mul_pred_add_one (d t : ℕ) (hd : 1 ≤ d) :
    (d - 1) * ∑ j ∈ Finset.range t, d ^ j + 1 = d ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((d - 1) * d ^ t) 1, ← add_assoc, ih]
    calc d ^ t + (d - 1) * d ^ t
        = (1 + (d - 1)) * d ^ t := by ring
      _ = d * d ^ t := by rw [Nat.add_sub_of_le hd]
      _ = d ^ (t + 1) := (pow_succ' d t).symm

/-- For every alphabet size `d ≥ 3` and radius `t : ℕ`, `2 * ∑ j ∈ Finset.range t, d ^ j < d ^ t`.
-/
theorem two_mul_sum_range_pow_lt_pow {d : ℕ} (hd : 3 ≤ d) (t : ℕ) :
    2 * ∑ j ∈ Finset.range t, d ^ j < d ^ t := by
  have hgeom := geom_sum_mul_pred_add_one d t (by omega)
  have hle : 2 * ∑ j ∈ Finset.range t, d ^ j ≤ (d - 1) * ∑ j ∈ Finset.range t, d ^ j :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end ArithmeticBounds

section OpenConjecture

/-- Open conjecture stated in Section 4 (Future Work, item 2) of `arXiv:1508.00403v1`: for every
alphabet size `d ≥ 3`, word length `n ≥ 2`, and radius `1 ≤ t ≤ n - 1`, the undirected de Bruijn
graph `deBruijnGraph (Fin d) n` is `t`-identifiable. -/
def HoranDeBruijnIdentifiableConjecture : Prop :=
  ∀ d n t : ℕ, 3 ≤ d → 2 ≤ n → 1 ≤ t → t ≤ n - 1 → (deBruijnGraph (Fin d) n).IsBallIdentifiable t

/-- Definitional expansion of `HoranDeBruijnIdentifiableConjecture`. -/
lemma horanDeBruijnIdentifiableConjecture_def :
    HoranDeBruijnIdentifiableConjecture =
      (∀ d n t : ℕ, 3 ≤ d → 2 ≤ n → 1 ≤ t → t ≤ n - 1 →
        (deBruijnGraph (Fin d) n).IsBallIdentifiable t) :=
  rfl

/-- Logical characterization of `HoranDeBruijnIdentifiableConjecture`. -/
@[simp, grind =]
lemma horanDeBruijnIdentifiableConjecture_iff :
    HoranDeBruijnIdentifiableConjecture ↔
      ∀ d n t : ℕ, 3 ≤ d → 2 ≤ n → 1 ≤ t → t ≤ n - 1 →
        (deBruijnGraph (Fin d) n).IsBallIdentifiable t :=
  Iff.rfl

end OpenConjecture

end Papers.arxiv_1508_00403
