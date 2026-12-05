module

public import Papers.arxiv_1508_00403.Basic

/-!
# Non-Binary Undirected De Bruijn Graphs (`arXiv:1508.00403v1`, Section 2)

Formalization of Section 2 and Figure 1 of Victoria Horan's preprint
*"On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs"*
(`arXiv:1508.00403v1`), together with the repaired counting bound for Lemma 2.3,
generalizations to arbitrary finite alphabets `α` with `3 ≤ Fintype.card α`, eccentricity/radius
corollaries, and specializations of `HoranDeBruijnIdentifiableConjecture`.

## Main declarations

* `Papers.arxiv_1508_00403.prefixVertex_metricBall_diff_prefixFiber_subset`,
  `Papers.arxiv_1508_00403.ncard_prefixVertex_metricBall_diff_prefixFiber_le`:
  repaired Lemma 2.3 bounding the `t`-prefixes of
  `(deBruijnGraph α n).metricBall y t \ prefixFiber t y` by
  `2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j` when `1 ≤ t` and `2 * t ≤ n`.
* `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_of_card_of_two_mul_le`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_of_two_mul_le`:
  Theorem 2.1 showing `(deBruijnGraph α n).IsBallIdentifiable t` whenever
  `3 ≤ Fintype.card α` (respectively `3 ≤ d`) and `2 * t ≤ n`.
* `Papers.arxiv_1508_00403.deBruijnGraph_three_isBallIdentifiable_two_of_card`,
  `Papers.arxiv_1508_00403.deBruijnGraph_three_isBallIdentifiable_two`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_two_of_card_of_three_le`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_two_of_three_le`:
  Theorem 2.4 for `(deBruijnGraph (Fin d) 3).IsBallIdentifiable 2` and the abstract
  bullet for `2`-identifiability of `deBruijnGraph (Fin d) n` (`3 ≤ d`, `3 ≤ n`).
* `Papers.arxiv_1508_00403.exists_edist_eq_of_card`,
  `Papers.arxiv_1508_00403.exists_dist_eq_of_card`,
  `Papers.arxiv_1508_00403.exists_edist_eq_of_three_le`,
  `Papers.arxiv_1508_00403.exists_dist_eq_of_three_le`,
  `Papers.arxiv_1508_00403.eccent_deBruijnGraph_eq_of_card`,
  `Papers.arxiv_1508_00403.eccent_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.radius_deBruijnGraph_eq_of_card`,
  `Papers.arxiv_1508_00403.radius_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.ediam_deBruijnGraph_eq_of_card`,
  `Papers.arxiv_1508_00403.ediam_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.diam_deBruijnGraph_eq_of_card`,
  `Papers.arxiv_1508_00403.diam_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.center_deBruijnGraph_eq_univ_of_card`,
  `Papers.arxiv_1508_00403.center_deBruijnGraph_eq_univ_of_three_le`:
  Theorem 2.5 (for all `n : ℕ`) and its eccentricity, radius, diameter, and center
  corollaries.
* `Papers.arxiv_1508_00403.edist_binary_three_zeroOneOne_le_two`,
  `Papers.arxiv_1508_00403.not_exists_edist_three_binary_three_zeroOneOne`,
  `Papers.arxiv_1508_00403.eccent_binary_three_zeroOneOne_eq_two`,
  `Papers.arxiv_1508_00403.radius_binary_three_eq_two`,
  `Papers.arxiv_1508_00403.not_isBallIdentifiable_binary_three_two`:
  Figure 1 and the binary non-identifiability note for `deBruijnGraph (Fin 2) 3`.
* `Papers.arxiv_1508_00403.isBallIdentifiable_and_bounds_of_two_mul_le`,
  `Papers.arxiv_1508_00403.isBallIdentifiable_and_bounds_of_three_two`,
  `Papers.arxiv_1508_00403.horanDeBruijnIdentifiableConjecture_iff_remaining_cases`,
  `Papers.arxiv_1508_00403.deBruijnGraph_three_four_isBallIdentifiable_two`,
  `Papers.arxiv_1508_00403.deBruijnGraph_three_three_isBallIdentifiable_two`:
  conjecture regime specializations and concrete non-vacuity witnesses.

## Source correspondence

Corresponds to Section 2, the first two bullets of the Abstract, Figure 1, and the binary
non-identifiability remark in Section 3 of `main.tex` (`arXiv:1508.00403v1`):
* Lemma 2.2: formalized in `PaperLib.Combinatorics.Words.DeBruijnGraph` as
  `mem_metricBall_deBruijnGraph_iff` with weak inequalities covering boundary moves.
* Repaired Lemma 2.3:
  `Papers.arxiv_1508_00403.prefixVertex_metricBall_diff_prefixFiber_subset` and
  `Papers.arxiv_1508_00403.ncard_prefixVertex_metricBall_diff_prefixFiber_le`.
* Theorem 2.1 and Abstract bullet 1:
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_of_card_of_two_mul_le`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_of_two_mul_le`.
* Theorem 2.4 (`\mathcal{B}(d, 3)` is `2`-identifiable) and Abstract bullet 2:
  `Papers.arxiv_1508_00403.deBruijnGraph_three_isBallIdentifiable_two_of_card`,
  `Papers.arxiv_1508_00403.deBruijnGraph_three_isBallIdentifiable_two`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_two_of_card_of_three_le`,
  `Papers.arxiv_1508_00403.deBruijnGraph_isBallIdentifiable_two_of_three_le`.
* Theorem 2.5 and eccentricity/radius corollaries:
  `Papers.arxiv_1508_00403.exists_edist_eq_of_three_le`,
  `Papers.arxiv_1508_00403.exists_dist_eq_of_three_le`,
  `Papers.arxiv_1508_00403.eccent_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.radius_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.ediam_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.diam_deBruijnGraph_eq_of_three_le`,
  `Papers.arxiv_1508_00403.center_deBruijnGraph_eq_univ_of_three_le` (and `[Fintype α]`
  generalizations).
* Figure 1 and binary non-identifiability note:
  `Papers.arxiv_1508_00403.edist_binary_three_zeroOneOne_le_two`,
  `Papers.arxiv_1508_00403.not_exists_edist_three_binary_three_zeroOneOne`,
  `Papers.arxiv_1508_00403.eccent_binary_three_zeroOneOne_eq_two`,
  `Papers.arxiv_1508_00403.radius_binary_three_eq_two`,
  `Papers.arxiv_1508_00403.not_isBallIdentifiable_binary_three_two`.

## Formalization notes

In `main.tex`, Lemma 2.2 writes strict inequalities `b > f, b > g` and `f > b, f > c`, omitting
boundary moves (`b = g`, `f = b`, `f = c`), and Lemma 2.3 states the upper bound
`1 - d^{\lfloor t/2 \rfloor} + 2 \sum_{j=0}^{t-1} d^j`, which fails for `t ≥ 2` (for instance
`t = 2, d = 4`). This module proves the sharp repaired upper bound
`2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j` (`< Fintype.card α ^ t` for
`3 ≤ Fintype.card α`); see `README.md` (`## Formalization Notes`) and
`Papers/arxiv_1508_00403/Errata.lean` for details and counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_1508_00403

section RepairedCounting

variable {α : Type*}

private lemma prefixVertex_mem_prefixPattern_of_le {n t : ℕ} (htn : t ≤ n)
    (y : DeBruijnVertex α n) {g s : ℕ} (hgt : g < t) (hgs : g + s ≤ t)
    {z : DeBruijnVertex α n}
    (hpat : prefixVertex htn z ∈ prefixPattern htn y g s) :
    prefixVertex htn z ∈
      ⋃ i ∈ (Finset.Icc 1 (2 * t) : Finset ℕ),
        prefixPattern htn y ((2 * t - i) / 2) (i / 2) := by
  let i : ℕ := s + (t - g)
  have hi_mem : i ∈ Finset.Icc 1 (2 * t) := by
    rw [Finset.mem_Icc]
    omega
  refine Set.mem_biUnion hi_mem ?_
  refine prefixPattern_subset_of_le htn y (g' := (2 * t - i) / 2) (s' := i / 2)
    (by omega) (by omega) (by omega) hpat

private lemma ncard_biUnion_finset_le {β : Type*} (S : Finset ℕ) (f : ℕ → Set β) :
    (⋃ i ∈ S, f i).ncard ≤ ∑ i ∈ S, (f i).ncard := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Repaired Lemma 2.3 (inclusion step): for `1 ≤ t`, `2 * t ≤ n`, and any vertex
`z ∈ metricBall y t \ prefixFiber t y`, the `t`-prefix of `z` belongs to the union of the `2 * t`
canonical prefix patterns `prefixPattern _ y ((2 * t - i) / 2) (i / 2)` for `1 ≤ i ≤ 2 * t`.
This covers all boundary `b = g`, `f = b`, and `f = c` shift paths from
`mem_metricBall_deBruijnGraph_iff`. -/
theorem prefixVertex_metricBall_diff_prefixFiber_subset {n t : ℕ}
    (ht : 1 ≤ t) (htn : 2 * t ≤ n) (y : DeBruijnVertex α n)
    {z : DeBruijnVertex α n}
    (hz : z ∈ (deBruijnGraph α n).metricBall y t \ prefixFiber t y) :
    prefixVertex (by omega : t ≤ n) z ∈
      ⋃ i ∈ (Finset.Icc 1 (2 * t) : Finset ℕ),
        prefixPattern (by omega : t ≤ n) y ((2 * t - i) / 2) (i / 2) := by
  rcases hz with ⟨hball, hnfib⟩
  rw [mem_metricBall_deBruijnGraph_iff] at hball
  have htn' : t ≤ n := by omega
  rcases hball with rfl | ⟨f, b, g, hb, hsum, hrel⟩ | ⟨b, f, c, hf, hsum, hrel⟩
  · refine prefixVertex_mem_prefixPattern_of_le htn' _ (g := 0) (s := 0) (by omega) (by omega) ?_
    simp [mem_prefixPattern_iff]
  · rcases DeBruijnVertex.isFBFRel_iff.mp hrel with ⟨hfb, hgb, _, hov⟩
    have hgt : g < t := by omega
    have hgs : g + (b - f) ≤ t := by omega
    refine prefixVertex_mem_prefixPattern_of_le htn' y hgt hgs ?_
    rw [mem_prefixPattern_iff, val_prefixVertex, List.drop_take]
    have htake := congrArg (List.take (t - g)) hov
    have hlen : t - g ≤ n - b := by omega
    rwa [List.take_take, List.take_take, Nat.min_eq_left hlen] at htake
  · rcases DeBruijnVertex.isBFBRel_iff.mp hrel with ⟨hbf, hcf, _, hov⟩
    have hfc_lt : f - c < t := by
      by_contra hge
      have hfc_eq : f - c = t := by omega
      have hb0 : b = 0 := by omega
      have hf_eq : f = t := by omega
      have hc0 : c = 0 := by omega
      subst hb0 hf_eq hc0
      apply hnfib
      rw [mem_prefixFiber_iff]
      simp only [Nat.sub_zero, List.drop_zero] at hov
      rwa [List.take_of_length_le (by simp)] at hov
    have hgs : (f - c) + b ≤ t := by omega
    refine prefixVertex_mem_prefixPattern_of_le htn' y hfc_lt hgs ?_
    rw [mem_prefixPattern_iff, val_prefixVertex, List.drop_take]
    have htake := congrArg (List.take (t - (f - c))) hov
    have hlen : t - (f - c) ≤ n - f := by omega
    rwa [List.take_take, List.take_take, Nat.min_eq_left hlen] at htake

/-- Repaired Lemma 2.3 (cardinality bound): over any finite alphabet `α`, when
`1 ≤ t` and `2 * t ≤ n`, the number of distinct `t`-prefixes occurring in
`(deBruijnGraph α n).metricBall y t \ prefixFiber t y` is at most
`2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j`. -/
theorem ncard_prefixVertex_metricBall_diff_prefixFiber_le [Fintype α] {n t : ℕ}
    (ht : 1 ≤ t) (htn : 2 * t ≤ n) (y : DeBruijnVertex α n) :
    (prefixVertex (by omega : t ≤ n) ''
      ((deBruijnGraph α n).metricBall y t \ prefixFiber t y)).ncard ≤
        2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j := by
  let htn' : t ≤ n := by omega
  let U : Set (DeBruijnVertex α t) :=
    ⋃ i ∈ (Finset.Icc 1 (2 * t) : Finset ℕ),
      prefixPattern htn' y ((2 * t - i) / 2) (i / 2)
  have hsub : prefixVertex htn' '' ((deBruijnGraph α n).metricBall y t \ prefixFiber t y) ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact prefixVertex_metricBall_diff_prefixFiber_subset ht htn y hz
  calc (prefixVertex htn' '' ((deBruijnGraph α n).metricBall y t \ prefixFiber t y)).ncard
      ≤ U.ncard := Set.ncard_le_ncard hsub (Set.toFinite U)
    _ ≤ ∑ i ∈ Finset.Icc 1 (2 * t),
          (prefixPattern htn' y ((2 * t - i) / 2) (i / 2)).ncard :=
        ncard_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 (2 * t), Fintype.card α ^ ((2 * t - i) / 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        exact ncard_prefixPattern_le htn' y (by omega)
    _ = 2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j :=
        sum_Icc_two_mul_pow_half_eq (Fintype.card α) t

end RepairedCounting

section LargeN

private lemma rev_val_take_eq {α : Type*} {n t : ℕ} (u : DeBruijnVertex α n) :
    u.rev.val.take (n - t) = (u.val.drop t).reverse := by
  have hsplit : u.val = u.val.take t ++ u.val.drop t := (List.take_append_drop t u.val).symm
  have hlen : (u.val.drop t).reverse.length = n - t := by simp
  rw [DeBruijnVertex.val_rev]
  conv_lhs => rw [hsplit, List.reverse_append]
  exact List.take_left' hlen

private lemma metricBall_ne_of_take_ne {α : Type*} [Fintype α] {n t : ℕ}
    (hcard : 3 ≤ Fintype.card α) (ht : 1 ≤ t) (htn : 2 * t ≤ n)
    {x y : DeBruijnVertex α n} (hne : x.val.take (n - t) ≠ y.val.take (n - t)) :
    (deBruijnGraph α n).metricBall x t ≠ (deBruijnGraph α n).metricBall y t := by
  let htn' : t ≤ n := by omega
  let S : Set (DeBruijnVertex α t) :=
    prefixVertex htn' ''
      ((deBruijnGraph α n).metricBall y t \ prefixFiber t y)
  have hlt : S.ncard < (Set.univ : Set (DeBruijnVertex α t)).ncard := by
    calc S.ncard
        ≤ 2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j :=
          ncard_prefixVertex_metricBall_diff_prefixFiber_le ht htn y
      _ < Fintype.card α ^ t := two_mul_sum_range_pow_lt_pow hcard t
      _ = (Set.univ : Set (DeBruijnVertex α t)).ncard := by
          simp [Set.ncard_univ, Nat.card_eq_fintype_card, DeBruijnVertex.card]
  obtain ⟨p, -, hp⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite S)
  exact exists_diff_metricBall_of_prefix_not_mem htn' hne hp

/-- Theorem 2.1 (arbitrary finite alphabet): if `3 ≤ Fintype.card α` and `2 * t ≤ n`,
then `deBruijnGraph α n` is `t`-identifiable. -/
theorem deBruijnGraph_isBallIdentifiable_of_card_of_two_mul_le {α : Type*} [Fintype α] {n t : ℕ}
    (hcard : 3 ≤ Fintype.card α) (htn : 2 * t ≤ n) :
    (deBruijnGraph α n).IsBallIdentifiable t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact (deBruijnGraph α n).isBallIdentifiable_zero
  · rw [deBruijnGraph_isBallIdentifiable_iff_forall_ball_ne]
    intro x y hne
    by_cases htake : x.val.take (n - t) ≠ y.val.take (n - t)
    · exact metricBall_ne_of_take_ne hcard ht htn htake
    · push Not at htake
      have hdrop : x.val.drop t ≠ y.val.drop t := by
        intro hdeq
        apply hne
        ext1
        have htx : x.val.take t = (x.val.take (n - t)).take t := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hty : y.val.take t = (y.val.take (n - t)).take t := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [← List.take_append_drop t x.val, ← List.take_append_drop t y.val, htx, hty, htake,
          hdeq]
      have hrev_take : x.rev.val.take (n - t) ≠ y.rev.val.take (n - t) := by
        rw [rev_val_take_eq, rev_val_take_eq, ne_eq, List.reverse_inj]
        exact hdrop
      have hrev_ne := metricBall_ne_of_take_ne hcard ht htn hrev_take
      intro heq
      apply hrev_ne
      rwa [← DeBruijnVertex.revIso_metricBall x t, ← DeBruijnVertex.revIso_metricBall y t,
        Set.image_eq_image (DeBruijnVertex.revIso α n).injective]

/-- Theorem 2.1: for every alphabet size `d ≥ 3` and `n ≥ 2 * t`, the undirected de
Bruijn graph `deBruijnGraph (Fin d) n` is `t`-identifiable. -/
theorem deBruijnGraph_isBallIdentifiable_of_two_mul_le {d n t : ℕ}
    (hd : 3 ≤ d) (htn : 2 * t ≤ n) :
    (deBruijnGraph (Fin d) n).IsBallIdentifiable t :=
  deBruijnGraph_isBallIdentifiable_of_card_of_two_mul_le (by simpa using hd) htn

end LargeN

section SmallLengthThree

private lemma exists_not_mem_finset_of_card_lt {α : Type*} [Fintype α]
    (s : Finset α) (hs : s.card < Fintype.card α) : ∃ a : α, a ∉ s := by
  by_contra hall
  push Not at hall
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [huniv, Finset.card_univ] at hs
  exact lt_irrefl _ hs

private lemma exists_list_three {α : Type*} (x : DeBruijnVertex α 3) :
    ∃ x₀ x₁ x₂ : α, x.val = [x₀, x₁, x₂] := by
  rcases hx : x.val with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
  · have h := x.length_val; rw [hx] at h; simp at h
  · have h := x.length_val; rw [hx] at h; simp at h
  · have h := x.length_val; rw [hx] at h; simp at h
  · exact ⟨x₀, x₁, x₂, rfl⟩
  · have h := x.length_val; rw [hx] at h; simp at h

private lemma mem_metricBall_two_three_iff {α : Type*} {y₀ y₁ y₂ z₀ z₁ z₂ : α} :
    DeBruijnVertex.mk [z₀, z₁, z₂] rfl ∈
        (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [y₀, y₁, y₂] rfl) 2 ↔
      (z₀ = y₀ ∧ z₁ = y₁ ∧ z₂ = y₂) ∨
      (y₁ = z₀ ∧ y₂ = z₁) ∨
      (z₁ = y₀ ∧ z₂ = y₁) ∨
      (z₀ = y₀ ∧ z₁ = y₁) ∨
      (z₁ = y₁ ∧ z₂ = y₂) ∨
      z₀ = y₂ ∨
      z₂ = y₀ := by
  rw [mem_metricBall_two_deBruijnGraph_iff]
  simp [DeBruijnVertex.ext_iff, eq_comm]

private lemma metricBall_two_three_ne_of_head_ne {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {x₀ x₁ x₂ y₀ y₁ y₂ : α} (hne : x₀ ≠ y₀) :
    (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [x₀, x₁, x₂] rfl) 2 ≠
      (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [y₀, y₁, y₂] rfl) 2 := by
  classical
  have h1 : ({y₁, y₂} : Finset α).card < Fintype.card α :=
    Finset.card_le_two.trans_lt (by omega)
  have h2 : ({y₀, y₁} : Finset α).card < Fintype.card α :=
    Finset.card_le_two.trans_lt (by omega)
  obtain ⟨a₀, ha₀⟩ := exists_not_mem_finset_of_card_lt {y₁, y₂} h1
  obtain ⟨a₁, ha₁⟩ := exists_not_mem_finset_of_card_lt {y₀, y₁} h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₀ ha₁
  let z : DeBruijnVertex α 3 := DeBruijnVertex.mk [a₀, a₁, x₀] rfl
  intro heq
  have hzx : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [x₀, x₁, x₂] rfl) 2 := by
    rw [mem_metricBall_two_three_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hzy : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [y₀, y₁, y₂] rfl) 2 :=
    heq ▸ hzx
  rw [mem_metricBall_two_three_iff] at hzy
  rcases hzy with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | h | h
  · exact ha₁.2 h
  · exact ha₀.1 h.symm
  · exact ha₁.1 h
  · exact ha₁.2 h
  · exact ha₁.2 h
  · exact ha₀.2 h
  · exact hne h

private lemma metricBall_two_three_ne_of_middle_ne_case3 {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {a b c e : α} (hbc : b ≠ c) :
    (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, b, e] rfl) 2 ≠
      (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, c, e] rfl) 2 := by
  classical
  by_cases h3a : a = c ∧ b = e
  · rcases h3a with ⟨rfl, rfl⟩
    obtain ⟨k, hk⟩ := exists_not_mem_finset_of_card_lt ({a, b} : Finset α)
      (Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    let z : DeBruijnVertex α 3 := DeBruijnVertex.mk [k, b, b] rfl
    intro heq
    have hzx : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, b, b] rfl) 2 := by
      rw [mem_metricBall_two_three_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hzy : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, a, b] rfl) 2 :=
      heq ▸ hzx
    rw [mem_metricBall_two_three_iff] at hzy
    rcases hzy with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h | h
    · exact hk.1 h
    · exact hk.1 h.symm
    · exact hbc h
    · exact hk.1 h
    · exact hbc h
    · exact hk.2 h
    · exact hbc h
  · by_cases h3b : a = e
    · subst h3b
      suffices hmain :
          ∀ {u v : α}, u ≠ v → u ≠ a →
            (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, u, a] rfl) 2 ≠
              (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, v, a] rfl) 2 by
        by_cases hba : b = a
        · exact (hmain hbc.symm (by rw [← hba]; exact hbc.symm)).symm
        · exact hmain hbc hba
      intro u v huv hua
      obtain ⟨k, hk⟩ := exists_not_mem_finset_of_card_lt ({a, v} : Finset α)
        (Finset.card_le_two.trans_lt (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      let z : DeBruijnVertex α 3 := DeBruijnVertex.mk [k, a, u] rfl
      intro heq
      have hzx : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, u, a] rfl) 2 := by
        rw [mem_metricBall_two_three_iff]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hzy : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, v, a] rfl) 2 :=
        heq ▸ hzx
      rw [mem_metricBall_two_three_iff] at hzy
      rcases hzy with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | h | h
      · exact hk.1 h
      · exact hk.2 h.symm
      · exact huv h
      · exact hk.1 h
      · exact hua h
      · exact hk.1 h
      · exact hua h
    · obtain ⟨k, hk⟩ := exists_not_mem_finset_of_card_lt ({a, c} : Finset α)
        (Finset.card_le_two.trans_lt (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      let z : DeBruijnVertex α 3 := DeBruijnVertex.mk [a, b, k] rfl
      intro heq
      have hzx : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, b, e] rfl) 2 := by
        rw [mem_metricBall_two_three_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hzy : z ∈ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [a, c, e] rfl) 2 :=
        heq ▸ hzx
      rw [mem_metricBall_two_three_iff] at hzy
      rcases hzy with ⟨_, h, _⟩ | ⟨h1, h2⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | h | h
      · exact hbc h
      · exact h3a ⟨h1.symm, h2.symm⟩
      · exact hk.2 h
      · exact hbc h
      · exact hbc h
      · exact h3b h
      · exact hk.1 h

/-- Theorem 2.4 (arbitrary finite alphabet): whenever `3 ≤ Fintype.card α`,
`deBruijnGraph α 3` is `2`-identifiable. -/
theorem deBruijnGraph_three_isBallIdentifiable_two_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) :
    (deBruijnGraph α 3).IsBallIdentifiable 2 := by
  rw [deBruijnGraph_isBallIdentifiable_iff_forall_ball_ne]
  intro x y hne
  obtain ⟨x₀, x₁, x₂, hx⟩ := exists_list_three x
  obtain ⟨y₀, y₁, y₂, hy⟩ := exists_list_three y
  have hxeq : x = DeBruijnVertex.mk [x₀, x₁, x₂] rfl := DeBruijnVertex.ext hx
  have hyeq : y = DeBruijnVertex.mk [y₀, y₁, y₂] rfl := DeBruijnVertex.ext hy
  subst hxeq hyeq
  by_cases h0 : x₀ ≠ y₀
  · exact metricBall_two_three_ne_of_head_ne hcard h0
  · push Not at h0
    subst h0
    by_cases h2 : x₂ ≠ y₂
    · have hrev_ne := metricBall_two_three_ne_of_head_ne hcard (x₁ := x₁) (x₂ := x₀)
        (y₁ := y₁) (y₂ := x₀) h2
      have hrev_x : (DeBruijnVertex.mk [x₀, x₁, x₂] rfl).rev =
          DeBruijnVertex.mk [x₂, x₁, x₀] rfl := DeBruijnVertex.ext rfl
      have hrev_y : (DeBruijnVertex.mk [x₀, y₁, y₂] rfl).rev =
          DeBruijnVertex.mk [y₂, y₁, x₀] rfl := DeBruijnVertex.ext rfl
      intro heq
      apply hrev_ne
      rw [← hrev_x, ← hrev_y]
      rw [← DeBruijnVertex.revIso_metricBall _ 2, ← DeBruijnVertex.revIso_metricBall _ 2, heq]
    · push Not at h2
      subst h2
      have h1 : x₁ ≠ y₁ := by
        intro h1eq
        apply hne
        subst h1eq
        rfl
      exact metricBall_two_three_ne_of_middle_ne_case3 hcard h1

/-- Theorem 2.4: `deBruijnGraph (Fin d) 3` is `2`-identifiable whenever `d ≥ 3`. -/
theorem deBruijnGraph_three_isBallIdentifiable_two {d : ℕ} (hd : 3 ≤ d) :
    (deBruijnGraph (Fin d) 3).IsBallIdentifiable 2 :=
  deBruijnGraph_three_isBallIdentifiable_two_of_card (by simpa using hd)

/-- Abstract bullet 2 (arbitrary finite alphabet): whenever `3 ≤ Fintype.card α` and `3 ≤ n`,
`deBruijnGraph α n` is `2`-identifiable. -/
theorem deBruijnGraph_isBallIdentifiable_two_of_card_of_three_le {α : Type*} [Fintype α] {n : ℕ}
    (hcard : 3 ≤ Fintype.card α) (hn : 3 ≤ n) :
    (deBruijnGraph α n).IsBallIdentifiable 2 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · exact deBruijnGraph_three_isBallIdentifiable_two_of_card hcard
  · exact deBruijnGraph_isBallIdentifiable_of_card_of_two_mul_le hcard (by omega)

/-- Abstract bullet 2: `deBruijnGraph (Fin d) n` is `2`-identifiable whenever `d ≥ 3` and
`n ≥ 3`. -/
theorem deBruijnGraph_isBallIdentifiable_two_of_three_le {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) :
    (deBruijnGraph (Fin d) n).IsBallIdentifiable 2 :=
  deBruijnGraph_isBallIdentifiable_two_of_card_of_three_le (by simpa using hd) hn

end SmallLengthThree

section NDistAndEccentricity

private lemma getElem_cons_of_pos {α : Type*} (a : α) (l : List α) {i : ℕ} (hi : 0 < i)
    (hl : i < (a :: l).length) :
    (a :: l)[i]'hl = l[i - 1]'(by simp at hl; omega) := by
  cases i with
  | zero => omega
  | succ m => rfl

private lemma drop_take_cons_append {α : Type*} {a z : α} {u : List α} {n p len : ℕ}
    (hu : u.length = n) (hp : 1 ≤ p) (hle : (p - 1) + len ≤ n) :
    ((a :: (u ++ [z])).drop p).take len = (u.drop (p - 1)).take len := by
  rcases p with _ | p'
  · omega
  · simp only [List.drop_succ_cons, Nat.add_sub_cancel]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private lemma take_drop_take_cons_append {α : Type*} {a z : α} {u : List α} {n p A len : ℕ}
    (hu : u.length = n) (hp : 1 ≤ p) (hlen : len ≤ A) (hle : (p - 1) + len ≤ n) :
    (((a :: (u ++ [z])).drop p).take A).take len = (u.drop (p - 1)).take len := by
  rw [List.take_take, Nat.min_eq_left hlen]
  exact drop_take_cons_append hu hp hle

private lemma drop_one_take_drop_take_cons_append {α : Type*} {a z : α} {u : List α}
    {n p A len : ℕ} (hu : u.length = n) (hlen : len ≤ A - 1) (hle : p + len ≤ n) :
    ((((a :: (u ++ [z])).drop p).take A).drop 1).take len = (u.drop p).take len := by
  rw [List.drop_take, List.drop_drop, Nat.add_comm p 1, List.take_take, Nat.min_eq_left hlen]
  have h := drop_take_cons_append (a := a) (z := z) hu (p := 1 + p) (len := len) (by omega)
    (by omega)
  rwa [Nat.add_sub_cancel_left] at h

private lemma exists_edist_eq_two_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) (y : DeBruijnVertex α 2) :
    ∃ x : DeBruijnVertex α 2, (deBruijnGraph α 2).edist y x = 2 := by
  classical
  rcases hy : y.val with _ | ⟨y₀, _ | ⟨y₁, _ | _⟩⟩
  · have h := y.length_val; rw [hy] at h; simp at h
  · have h := y.length_val; rw [hy] at h; simp at h
  · have hyeq : y = DeBruijnVertex.mk [y₀, y₁] rfl := DeBruijnVertex.ext hy
    subst hyeq
    obtain ⟨a, ha⟩ := exists_not_mem_finset_of_card_lt ({y₀, y₁} : Finset α)
      (Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    let x : DeBruijnVertex α 2 := DeBruijnVertex.mk [a, a] rfl
    refine ⟨x, le_antisymm (edist_deBruijnGraph_le _ _) ?_⟩
    have hnot : x ∉ (deBruijnGraph α 2).metricBall (DeBruijnVertex.mk [y₀, y₁] rfl) 1 := by
      rw [mem_metricBall_one_deBruijnGraph_iff]
      simp [x, DeBruijnVertex.ext_iff, ha.1, Ne.symm ha.1, ha.2]
    rw [SimpleGraph.mem_metricBall_iff] at hnot
    exact Order.add_one_le_of_lt (lt_of_not_ge hnot)
  · have h := y.length_val; rw [hy] at h; simp at h

private lemma exists_edist_eq_three_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) (y : DeBruijnVertex α 3) :
    ∃ x : DeBruijnVertex α 3, (deBruijnGraph α 3).edist y x = 3 := by
  classical
  obtain ⟨y₀, y₁, y₂, hy⟩ := exists_list_three y
  have hyeq : y = DeBruijnVertex.mk [y₀, y₁, y₂] rfl := DeBruijnVertex.ext hy
  subst hyeq
  by_cases hrep : y₀ = y₁ ∨ y₁ = y₂
  · have hcard2 : ({y₀, y₁, y₂} : Finset α).card ≤ 2 := by
      rcases hrep with h01 | h12
      · subst h01
        simpa [Finset.insert_eq_of_mem] using Finset.card_le_two (a := y₀) (b := y₂)
      · subst h12
        have : ({y₀, y₁, y₁} : Finset α) = {y₀, y₁} := by
          ext z; simp
        rw [this]
        exact Finset.card_le_two
    obtain ⟨a, ha⟩ := exists_not_mem_finset_of_card_lt ({y₀, y₁, y₂} : Finset α)
      (hcard2.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    let x : DeBruijnVertex α 3 := DeBruijnVertex.mk [a, a, a] rfl
    refine ⟨x, le_antisymm (edist_deBruijnGraph_le _ _) ?_⟩
    have hnot : x ∉ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [y₀, y₁, y₂] rfl) 2 := by
      rw [mem_metricBall_two_three_iff]
      simp [ha.1, ha.2.1, Ne.symm ha.2.1, ha.2.2, Ne.symm ha.2.2]
    rw [SimpleGraph.mem_metricBall_iff] at hnot
    exact Order.add_one_le_of_lt (lt_of_not_ge hnot)
  · push Not at hrep
    let x : DeBruijnVertex α 3 := DeBruijnVertex.mk [y₁, y₁, y₁] rfl
    refine ⟨x, le_antisymm (edist_deBruijnGraph_le _ _) ?_⟩
    have hnot : x ∉ (deBruijnGraph α 3).metricBall (DeBruijnVertex.mk [y₀, y₁, y₂] rfl) 2 := by
      rw [mem_metricBall_two_three_iff]
      simp [hrep.1.symm, hrep.2, hrep.2.symm]
    rw [SimpleGraph.mem_metricBall_iff] at hnot
    exact Order.add_one_le_of_lt (lt_of_not_ge hnot)

private lemma not_isFBFRel_extend {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    {y x : DeBruijnVertex α n} (hdist : (deBruijnGraph α n).edist y x = n)
    {y₀ y_last x₀ x_last : α}
    (hx₀_prev : x₀ ≠ y.val[n - 1]'(by simp; omega))
    (hx₀_last : x₀ ≠ y_last)
    {ybar xbar : DeBruijnVertex α (n + 2)}
    (hybar : ybar.val = y₀ :: (y.val ++ [y_last]))
    (hxbar : xbar.val = x₀ :: (x.val ++ [x_last]))
    {f b g : ℕ} (hb : 0 < b) (hsum : f + b + g ≤ n + 1) :
    ¬ DeBruijnVertex.IsFBFRel ybar f b g xbar := by
  intro hrel
  rcases DeBruijnVertex.isFBFRel_iff.mp hrel with ⟨hfb, hgb, _, hov⟩
  rw [hybar, hxbar] at hov
  have hxy : x ≠ y := by
    intro h
    subst h
    simp only [SimpleGraph.edist_self] at hdist
    have hn0 : (0 : ℕ∞) = (n : ℕ∞) := hdist
    norm_cast at hn0
    omega
  have hnot_ball : ∀ k ≤ n - 1, x ∉ (deBruijnGraph α n).metricBall y k := by
    intro k hk hmem
    rw [SimpleGraph.mem_metricBall_iff, hdist] at hmem
    norm_cast at hmem
    omega
  by_cases hfb_eq : f = b
  · subst hfb_eq
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hov1 := congrArg (fun l ↦ (l.drop 1).take (n + 1 - f)) hov
      rw [drop_one_take_drop_take_cons_append x.length_val (by omega) (by omega),
        Nat.sub_self,
        drop_one_take_drop_take_cons_append y.length_val (by omega) (by omega),
        List.drop_zero, List.drop_zero] at hov1
      rcases Nat.eq_or_lt_of_le hb with rfl | hb2
      · have h1 : n + 1 - 1 = n := by omega
        rw [h1, List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at hov1
        exact hxy (DeBruijnVertex.ext hov1)
      · have h1 : n + 1 - f = n - (f - 1) := by omega
        rw [h1] at hov1
        have hrel' : DeBruijnVertex.IsFBFRel y (f - 1) (f - 1) 0 x := by
          rw [DeBruijnVertex.isFBFRel_iff]
          refine ⟨le_rfl, Nat.zero_le _, by omega, ?_⟩
          simpa using hov1
        exact hnot_ball ((f - 1) + (f - 1) + 0) (by omega) (hrel'.mem_metricBall le_rfl)
    · have hov1 := congrArg (fun l ↦ (l.drop 1).take (n - f)) hov
      rw [drop_one_take_drop_take_cons_append x.length_val (by omega) (by omega),
        Nat.sub_self,
        drop_one_take_drop_take_cons_append y.length_val (by omega) (by omega)] at hov1
      have hrel' : DeBruijnVertex.IsBFBRel y 0 f (f - g) x := by
        rw [DeBruijnVertex.isBFBRel_iff]
        refine ⟨Nat.zero_le _, Nat.sub_le _ _, by omega, ?_⟩
        rw [Nat.sub_sub_self hgb]
        exact hov1
      exact hnot_ball (0 + f + (f - g)) (by omega) (hrel'.mem_metricBall le_rfl)
  · have hfb_lt : f < b := lt_of_le_of_ne hfb hfb_eq
    by_cases hgb_eq : g = b
    · subst hgb_eq
      rcases Nat.eq_or_lt_of_le hb with rfl | hb2
      · have hf0 : f = 0 := by omega
        subst hf0
        have hov1 := congrArg (List.take n) hov
        rw [Nat.sub_zero,
          take_drop_take_cons_append x.length_val (by omega) (by omega) (by omega),
          take_drop_take_cons_append y.length_val (by omega) (by omega) (by omega),
          Nat.sub_self, List.drop_zero, List.take_of_length_le (by simp),
          List.take_of_length_le (by simp)] at hov1
        exact hxy (DeBruijnVertex.ext hov1)
      · have hov1 := congrArg (List.take (n + 1 - g)) hov
        rw [take_drop_take_cons_append x.length_val (by omega) (by omega) (by omega),
          take_drop_take_cons_append y.length_val (by omega) (by omega) (by omega)] at hov1
        have hlen : n + 1 - g = n - (g - 1) := by omega
        have hbf1 : g - f - 1 = (g - 1) - f := by omega
        rw [hlen, hbf1] at hov1
        have hrel' : DeBruijnVertex.IsFBFRel y f (g - 1) (g - 1) x := by
          rw [DeBruijnVertex.isFBFRel_iff]
          exact ⟨by omega, le_rfl, by omega, hov1⟩
        exact hnot_ball (f + (g - 1) + (g - 1)) (by omega) (hrel'.mem_metricBall le_rfl)
    · have hgb_lt : g < b := lt_of_le_of_ne hgb hgb_eq
      by_cases hf0 : f = 0
      · subst hf0
        by_cases hg0 : g = 0
        · subst hg0
          by_cases hbn : b ≤ n - 1
          · have hov1 := congrArg (fun l ↦ (l.drop 1).take (n - b)) hov
            rw [Nat.sub_zero,
              drop_one_take_drop_take_cons_append x.length_val (by omega) (by omega),
              drop_one_take_drop_take_cons_append y.length_val (by omega) (by omega)] at hov1
            have hrel' : DeBruijnVertex.IsFBFRel y 0 b 0 x := by
              rw [DeBruijnVertex.isFBFRel_iff]
              exact ⟨Nat.zero_le _, Nat.zero_le _, by omega, hov1⟩
            exact hnot_ball (0 + b + 0) (by omega) (hrel'.mem_metricBall le_rfl)
          · have hbn_ge : n ≤ b := by omega
            have hov0 := congrArg (fun l ↦ l[0]?) hov
            simp only [List.drop_zero, Nat.sub_zero, List.getElem?_take,
              show 0 < n + 2 - b by omega, ↓reduceIte, List.getElem?_drop, Nat.add_zero] at hov0
            rcases Nat.eq_or_lt_of_le hbn_ge with rfl | hb_gt
            · rw [List.getElem?_cons_zero, List.getElem?_eq_getElem (by simp),
                getElem_cons_of_pos _ _ (by omega),
                List.getElem_append_left (by simp; omega)] at hov0
              exact hx₀_prev (Option.some.inj hov0)
            · have hbn1 : b = n + 1 := by omega
              subst hbn1
              rw [List.getElem?_cons_zero, List.getElem?_cons_succ,
                List.getElem?_append_right (by simp), y.length_val, Nat.sub_self,
                List.getElem?_cons_zero] at hov0
              exact hx₀_last (Option.some.inj hov0)
        · have hov1 := congrArg (List.take (n + 1 - b)) hov
          rw [take_drop_take_cons_append x.length_val (by omega) (by omega) (by omega),
            take_drop_take_cons_append y.length_val (by omega) (by omega) (by omega)] at hov1
          have hlen : n + 1 - b = n - (b - 1) := by omega
          have hbf1 : b - 0 - 1 = (b - 1) - 0 := by omega
          rw [hlen, hbf1] at hov1
          have hrel' : DeBruijnVertex.IsFBFRel y 0 (b - 1) (g - 1) x := by
            rw [DeBruijnVertex.isFBFRel_iff]
            exact ⟨Nat.zero_le _, by omega, by omega, hov1⟩
          exact hnot_ball (0 + (b - 1) + (g - 1)) (by omega) (hrel'.mem_metricBall le_rfl)
      · have hov1 := congrArg (fun l ↦ (l.drop 1).take (n + 1 - b)) hov
        rw [drop_one_take_drop_take_cons_append x.length_val (by omega) (by omega),
          drop_one_take_drop_take_cons_append y.length_val (by omega) (by omega)] at hov1
        have hlen : n + 1 - b = n - (b - 1) := by omega
        have hbf1 : b - f = (b - 1) - (f - 1) := by omega
        rw [hlen, hbf1] at hov1
        have hrel' : DeBruijnVertex.IsFBFRel y (f - 1) (b - 1) g x := by
          rw [DeBruijnVertex.isFBFRel_iff]
          exact ⟨by omega, by omega, by omega, hov1⟩
        exact hnot_ball ((f - 1) + (b - 1) + g) (by omega) (hrel'.mem_metricBall le_rfl)

private lemma exists_edist_eq_add_two_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ y : DeBruijnVertex α n, ∃ x : DeBruijnVertex α n, (deBruijnGraph α n).edist y x = n)
    (ybar : DeBruijnVertex α (n + 2)) :
    ∃ xbar : DeBruijnVertex α (n + 2), (deBruijnGraph α (n + 2)).edist ybar xbar = (n + 2 : ℕ) := by
  classical
  let y : DeBruijnVertex α n := DeBruijnVertex.mk ((ybar.val.drop 1).take n) (by simp)
  let y₀ : α := ybar.val[0]'(by simp)
  let y_last : α := ybar.val[n + 1]'(by simp)
  have hybar : ybar.val = y₀ :: (y.val ++ [y_last]) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rcases i with _ | i
      · simp [y₀]
      · simp only [List.getElem_cons_succ]
        by_cases hin : i < n
        · rw [List.getElem_append_left (by simp; omega)]
          simp [y]
        · have hieq : i = n := by simp at hi2; omega
          subst hieq
          rw [List.getElem_append_right (by simp)]
          simp [y_last]
  obtain ⟨x, hdist⟩ := ih y
  let y_first : α := y.val[0]'(by simp; omega)
  let y_prev : α := y.val[n - 1]'(by simp; omega)
  obtain ⟨x₀, hx₀⟩ := exists_not_mem_finset_of_card_lt ({y_prev, y_last} : Finset α)
    (Finset.card_le_two.trans_lt (by omega))
  obtain ⟨x_last, hx_last⟩ := exists_not_mem_finset_of_card_lt ({y₀, y_first} : Finset α)
    (Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₀ hx_last
  let xbar : DeBruijnVertex α (n + 2) := DeBruijnVertex.mk (x₀ :: (x.val ++ [x_last])) (by simp)
  refine ⟨xbar, le_antisymm (edist_deBruijnGraph_le ybar xbar) ?_⟩
  have hnot : xbar ∉ (deBruijnGraph α (n + 2)).metricBall ybar (n + 1) := by
    rw [mem_metricBall_deBruijnGraph_iff]
    rintro (heq | ⟨f, b, g, hb, hsum, hrel⟩ | ⟨b, f, c, hf, hsum, hrel⟩)
    · have hmid : x = y := by
        ext1
        have h1 := congrArg (fun l ↦ (l.drop 1).take n) (congrArg DeBruijnVertex.val heq)
        simpa [xbar, hybar] using h1
      subst hmid
      simp only [SimpleGraph.edist_self] at hdist
      have hn0 : (0 : ℕ∞) = (n : ℕ∞) := hdist
      norm_cast at hn0
      omega
    · exact not_isFBFRel_extend hn hdist hx₀.1 hx₀.2 hybar rfl hb hsum hrel
    · have hrev_rel : DeBruijnVertex.IsFBFRel ybar.rev b f c xbar.rev :=
        DeBruijnVertex.isBFBRel_iff_isFBFRel_rev.mp hrel
      have hrev_dist : (deBruijnGraph α n).edist y.rev x.rev = n := by
        have h := (DeBruijnVertex.revIso α n).edist_eq y x
        simpa [hdist] using h
      have hybar_rev : ybar.rev.val = y_last :: (y.rev.val ++ [y₀]) := by
        simp [hybar, DeBruijnVertex.val_rev, List.reverse_append]
      have hxbar_rev : xbar.rev.val = x_last :: (x.rev.val ++ [x₀]) := by
        simp [xbar, DeBruijnVertex.val_rev, List.reverse_append]
      have hx_last_prev : x_last ≠ y.rev.val[n - 1]'(by simp; omega) := by
        have hy_rev_last : y.rev.val[n - 1]'(by simp; omega) = y_first := by
          simp [DeBruijnVertex.val_rev, List.getElem_reverse, y_first, y.length_val]
        rw [hy_rev_last]
        exact hx_last.2
      exact not_isFBFRel_extend hn hrev_dist hx_last_prev hx_last.1 hybar_rev hxbar_rev hf hsum
        hrev_rel
  rw [SimpleGraph.mem_metricBall_iff] at hnot
  exact Order.add_one_le_of_lt (lt_of_not_ge hnot)

/-- Theorem 2.5 (arbitrary finite alphabet, all `n : ℕ`): whenever
`3 ≤ Fintype.card α`, every vertex `y : DeBruijnVertex α n` admits a vertex `x` at extended
distance `n` in `deBruijnGraph α n`. -/
theorem exists_edist_eq_of_card {α : Type*} [Fintype α] {n : ℕ}
    (hcard : 3 ≤ Fintype.card α) (y : DeBruijnVertex α n) :
    ∃ x : DeBruijnVertex α n, (deBruijnGraph α n).edist y x = n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      exact ⟨y, by simp⟩
    | 1 =>
      rcases hy : y.val with _ | ⟨a, _ | _⟩
      · have h := y.length_val; rw [hy] at h; simp at h
      · obtain ⟨b, hb⟩ := exists_not_mem_finset_of_card_lt ({a} : Finset α) (by simp; omega)
        simp only [Finset.mem_singleton] at hb
        let x : DeBruijnVertex α 1 := DeBruijnVertex.mk [b] rfl
        have hne : y ≠ x := by
          intro heq
          apply hb
          have h0 := congrArg (fun l ↦ l[0]?) (congrArg DeBruijnVertex.val heq)
          rw [hy] at h0
          simpa [x] using h0.symm
        refine ⟨x, le_antisymm (edist_deBruijnGraph_le y x) ?_⟩
        exact Order.one_le_iff_pos.mpr ((deBruijnGraph α 1).edist_pos_of_ne hne)
      · have h := y.length_val; rw [hy] at h; simp at h
    | 2 =>
      exact exists_edist_eq_two_of_card hcard y
    | 3 =>
      exact exists_edist_eq_three_of_card hcard y
    | m + 4 =>
      exact exists_edist_eq_add_two_of_card hcard (by omega)
        (fun y' ↦ ih (m + 2) (by omega) y') y

/-- Theorem 2.5 (`ℕ`-valued distance, arbitrary finite alphabet): whenever
`3 ≤ Fintype.card α`, every vertex `y : DeBruijnVertex α n` admits a vertex `x` at graph distance
`n` in `deBruijnGraph α n`. -/
theorem exists_dist_eq_of_card {α : Type*} [Fintype α] {n : ℕ}
    (hcard : 3 ≤ Fintype.card α) (y : DeBruijnVertex α n) :
    ∃ x : DeBruijnVertex α n, (deBruijnGraph α n).dist y x = n := by
  obtain ⟨x, hx⟩ := exists_edist_eq_of_card hcard y
  exact ⟨x, by simp [SimpleGraph.dist, hx]⟩

/-- Theorem 2.5: for `d ≥ 3` and every `y : DeBruijnVertex (Fin d) n`, there exists
`x : DeBruijnVertex (Fin d) n` with `(deBruijnGraph (Fin d) n).edist y x = n`. -/
theorem exists_edist_eq_of_three_le {d n : ℕ} (hd : 3 ≤ d) (y : DeBruijnVertex (Fin d) n) :
    ∃ x : DeBruijnVertex (Fin d) n, (deBruijnGraph (Fin d) n).edist y x = n :=
  exists_edist_eq_of_card (by simpa using hd) y

/-- Theorem 2.5 (`ℕ`-valued distance): for `d ≥ 3` and every
`y : DeBruijnVertex (Fin d) n`, there exists `x : DeBruijnVertex (Fin d) n` with
`(deBruijnGraph (Fin d) n).dist y x = n`. -/
theorem exists_dist_eq_of_three_le {d n : ℕ} (hd : 3 ≤ d) (y : DeBruijnVertex (Fin d) n) :
    ∃ x : DeBruijnVertex (Fin d) n, (deBruijnGraph (Fin d) n).dist y x = n :=
  exists_dist_eq_of_card (by simpa using hd) y

/-- Eccentricity corollary of Theorem 2.5 (arbitrary finite alphabet): whenever
`3 ≤ Fintype.card α`, every vertex `y : DeBruijnVertex α n` has eccentricity `n`. -/
theorem eccent_deBruijnGraph_eq_of_card {α : Type*} [Fintype α] {n : ℕ}
    (hcard : 3 ≤ Fintype.card α) (y : DeBruijnVertex α n) :
    (deBruijnGraph α n).eccent y = n := by
  obtain ⟨x, hx⟩ := exists_edist_eq_of_card hcard y
  refine le_antisymm ((deBruijnGraph α n).eccent_le_iff y n |>.mpr fun v ↦ ?_) ?_
  · exact edist_deBruijnGraph_le y v
  · rw [← hx]
    exact (deBruijnGraph α n).edist_le_eccent

/-- Eccentricity corollary of Theorem 2.5: for `d ≥ 3`, every vertex in
`deBruijnGraph (Fin d) n` has eccentricity `n`. -/
theorem eccent_deBruijnGraph_eq_of_three_le {d n : ℕ} (hd : 3 ≤ d)
    (y : DeBruijnVertex (Fin d) n) :
    (deBruijnGraph (Fin d) n).eccent y = n :=
  eccent_deBruijnGraph_eq_of_card (by simpa using hd) y

/-- Radius corollary of Theorem 2.5 (arbitrary finite alphabet): whenever
`3 ≤ Fintype.card α`, `deBruijnGraph α n` has radius `n`. -/
theorem radius_deBruijnGraph_eq_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) (n : ℕ) :
    (deBruijnGraph α n).radius = n := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hneV : Nonempty (DeBruijnVertex α n) :=
    ⟨DeBruijnVertex.mk (List.replicate n (Classical.arbitrary α)) (by simp)⟩
  obtain ⟨u, hu⟩ := (deBruijnGraph α n).exists_eccent_eq_radius
  rw [← hu]
  exact eccent_deBruijnGraph_eq_of_card hcard u

/-- Radius corollary of Theorem 2.5: for `d ≥ 3`, `deBruijnGraph (Fin d) n` has
radius `n`. -/
theorem radius_deBruijnGraph_eq_of_three_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (deBruijnGraph (Fin d) n).radius = n :=
  radius_deBruijnGraph_eq_of_card (by simpa using hd) n

/-- Extended diameter corollary of Theorem 2.5 (arbitrary finite alphabet): whenever
`3 ≤ Fintype.card α`, `deBruijnGraph α n` has extended diameter `n`. -/
theorem ediam_deBruijnGraph_eq_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) (n : ℕ) :
    (deBruijnGraph α n).ediam = n := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let y : DeBruijnVertex α n :=
    DeBruijnVertex.mk (List.replicate n (Classical.arbitrary α)) (by simp)
  refine le_antisymm (ediam_deBruijnGraph_le α n) ?_
  rw [← eccent_deBruijnGraph_eq_of_card hcard y]
  exact (deBruijnGraph α n).eccent_le_ediam

/-- Extended diameter corollary of Theorem 2.5: for `d ≥ 3`, `deBruijnGraph (Fin d) n`
has extended diameter `n`. -/
theorem ediam_deBruijnGraph_eq_of_three_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (deBruijnGraph (Fin d) n).ediam = n :=
  ediam_deBruijnGraph_eq_of_card (by simpa using hd) n

/-- Diameter corollary of Theorem 2.5 (arbitrary finite alphabet): whenever
`3 ≤ Fintype.card α`, `deBruijnGraph α n` has `ℕ`-valued diameter `n`. -/
theorem diam_deBruijnGraph_eq_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) (n : ℕ) :
    (deBruijnGraph α n).diam = n := by
  rw [SimpleGraph.diam, ediam_deBruijnGraph_eq_of_card hcard n, ENat.toNat_natCast]

/-- Diameter corollary of Theorem 2.5: for `d ≥ 3`, `deBruijnGraph (Fin d) n` has
`ℕ`-valued diameter `n`. -/
theorem diam_deBruijnGraph_eq_of_three_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (deBruijnGraph (Fin d) n).diam = n :=
  diam_deBruijnGraph_eq_of_card (by simpa using hd) n

/-- Center corollary of Theorem 2.5 (arbitrary finite alphabet): whenever
`3 ≤ Fintype.card α`, every vertex of `deBruijnGraph α n` lies in the center. -/
theorem center_deBruijnGraph_eq_univ_of_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) (n : ℕ) :
    (deBruijnGraph α n).center = Set.univ := by
  ext y
  rw [SimpleGraph.mem_center_iff, eccent_deBruijnGraph_eq_of_card hcard y,
    radius_deBruijnGraph_eq_of_card hcard n]
  simp

/-- Center corollary of Theorem 2.5: for `d ≥ 3`, the center of
`deBruijnGraph (Fin d) n` is `Set.univ`. -/
theorem center_deBruijnGraph_eq_univ_of_three_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (deBruijnGraph (Fin d) n).center = Set.univ :=
  center_deBruijnGraph_eq_univ_of_card (by simpa using hd) n

end NDistAndEccentricity

section BinaryThreeCounterexample

/-- Figure 1: in `deBruijnGraph (Fin 2) 3`, every vertex lies at extended
distance at most `2` from `[0, 1, 1]`. -/
theorem edist_binary_three_zeroOneOne_le_two (x : DeBruijnVertex (Fin 2) 3) :
    (deBruijnGraph (Fin 2) 3).edist (DeBruijnVertex.mk ([0, 1, 1] : List (Fin 2)) rfl) x ≤ 2 := by
  obtain ⟨a, b, c, hx⟩ := exists_list_three x
  have hxeq : x = DeBruijnVertex.mk [a, b, c] rfl := DeBruijnVertex.ext hx
  subst hxeq
  change (deBruijnGraph (Fin 2) 3).edist (DeBruijnVertex.mk ([0, 1, 1] : List (Fin 2)) rfl)
    (DeBruijnVertex.mk [a, b, c] rfl) ≤ ((2 : ℕ) : ℕ∞)
  rw [← SimpleGraph.mem_metricBall_iff, mem_metricBall_two_three_iff]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Figure 1: `deBruijnGraph (Fin 2) 3` contains no vertex at extended distance
`3` from `[0, 1, 1]`. -/
theorem not_exists_edist_three_binary_three_zeroOneOne :
    ¬ ∃ x : DeBruijnVertex (Fin 2) 3,
      (deBruijnGraph (Fin 2) 3).edist (DeBruijnVertex.mk ([0, 1, 1] : List (Fin 2)) rfl) x = 3 := by
  rintro ⟨x, hx⟩
  have hle := edist_binary_three_zeroOneOne_le_two x
  rw [hx] at hle
  norm_cast at hle

/-- The eccentricity of `[0, 1, 1]` in `deBruijnGraph (Fin 2) 3` equals `2`. -/
theorem eccent_binary_three_zeroOneOne_eq_two :
    (deBruijnGraph (Fin 2) 3).eccent (DeBruijnVertex.mk ([0, 1, 1] : List (Fin 2)) rfl) = 2 := by
  let y : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 1, 1] rfl
  let x : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 0, 0] rfl
  refine le_antisymm ((deBruijnGraph (Fin 2) 3).eccent_le_iff y 2 |>.mpr
    edist_binary_three_zeroOneOne_le_two) ?_
  have hnot : x ∉ (deBruijnGraph (Fin 2) 3).metricBall y 1 := by
    rw [mem_metricBall_one_deBruijnGraph_iff]
    decide
  rw [SimpleGraph.mem_metricBall_iff] at hnot
  have h2 : (2 : ℕ∞) ≤ (deBruijnGraph (Fin 2) 3).edist y x :=
    Order.add_one_le_of_lt (lt_of_not_ge hnot)
  exact h2.trans (deBruijnGraph (Fin 2) 3).edist_le_eccent

/-- The radius of `deBruijnGraph (Fin 2) 3` equals `2`. -/
theorem radius_binary_three_eq_two : (deBruijnGraph (Fin 2) 3).radius = 2 := by
  refine le_antisymm ?_ ?_
  · calc (deBruijnGraph (Fin 2) 3).radius
        ≤ (deBruijnGraph (Fin 2) 3).eccent (DeBruijnVertex.mk ([0, 1, 1] : List (Fin 2)) rfl) :=
          (deBruijnGraph (Fin 2) 3).radius_le_eccent
      _ = 2 := eccent_binary_three_zeroOneOne_eq_two
  · refine le_iInf fun u ↦ ?_
    obtain ⟨a, b, c, hu⟩ := exists_list_three u
    have hueq : u = DeBruijnVertex.mk [a, b, c] rfl := DeBruijnVertex.ext hu
    subst hueq
    have hex : ∃ v : DeBruijnVertex (Fin 2) 3,
        v ∉ (deBruijnGraph (Fin 2) 3).metricBall (DeBruijnVertex.mk [a, b, c] rfl) 1 := by
      fin_cases a <;> fin_cases b <;> fin_cases c
      · exact ⟨DeBruijnVertex.mk [1, 1, 1] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
      · exact ⟨DeBruijnVertex.mk [1, 1, 0] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
      · exact ⟨DeBruijnVertex.mk [1, 1, 1] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
      · exact ⟨DeBruijnVertex.mk [0, 0, 0] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
      · exact ⟨DeBruijnVertex.mk [1, 1, 1] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
      · exact ⟨DeBruijnVertex.mk [0, 0, 0] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
      · exact ⟨DeBruijnVertex.mk [0, 0, 1] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
      · exact ⟨DeBruijnVertex.mk [0, 0, 0] rfl, by
          rw [mem_metricBall_one_deBruijnGraph_iff]; decide⟩
    obtain ⟨v, hv⟩ := hex
    rw [SimpleGraph.mem_metricBall_iff] at hv
    exact (Order.add_one_le_of_lt (lt_of_not_ge hv)).trans
      (deBruijnGraph (Fin 2) 3).edist_le_eccent

/-- Binary non-identifiability note (Section 2 and Section 3):
`deBruijnGraph (Fin 2) 3` is not `2`-identifiable, as `[0, 1, 1]` and `[1, 1, 0]` are `2`-twins
whose closed `2`-balls both equal `Set.univ`. -/
theorem not_isBallIdentifiable_binary_three_two :
    ¬ (deBruijnGraph (Fin 2) 3).IsBallIdentifiable 2 := by
  rw [deBruijnGraph_isBallIdentifiable_iff_not_hasTTwins, not_not]
  let y : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [0, 1, 1] rfl
  let yrev : DeBruijnVertex (Fin 2) 3 := DeBruijnVertex.mk [1, 1, 0] rfl
  have hy_univ : (deBruijnGraph (Fin 2) 3).metricBall y 2 = Set.univ := by
    ext x
    simp only [SimpleGraph.mem_metricBall_iff, Set.mem_univ, iff_true]
    exact edist_binary_three_zeroOneOne_le_two x
  have hyrev_univ : (deBruijnGraph (Fin 2) 3).metricBall yrev 2 = Set.univ := by
    have hrev : y.rev = yrev := DeBruijnVertex.ext rfl
    rw [← hrev, ← DeBruijnVertex.revIso_metricBall y 2, hy_univ]
    exact Set.image_univ_of_surjective (DeBruijnVertex.revIso (Fin 2) 3).surjective
  exact ⟨y, yrev, by decide, by rw [hy_univ, hyrev_univ]⟩

end BinaryThreeCounterexample

section ConjectureSpecializationsAndWitnesses

/-- The `2 * t ≤ n` regime (`1 ≤ t`, `3 ≤ d`) falls inside the bounds of
`HoranDeBruijnIdentifiableConjecture` and is unconditionally `t`-identifiable. -/
theorem isBallIdentifiable_and_bounds_of_two_mul_le {d n t : ℕ}
    (hd : 3 ≤ d) (ht : 1 ≤ t) (htn : 2 * t ≤ n) :
    2 ≤ n ∧ t ≤ n - 1 ∧ (deBruijnGraph (Fin d) n).IsBallIdentifiable t :=
  ⟨by omega, by omega, deBruijnGraph_isBallIdentifiable_of_two_mul_le hd htn⟩

/-- The `(n, t) = (3, 2)` case (`3 ≤ d`) falls inside the bounds of
`HoranDeBruijnIdentifiableConjecture` and is unconditionally `2`-identifiable. -/
theorem isBallIdentifiable_and_bounds_of_three_two {d n t : ℕ}
    (hd : 3 ≤ d) (hn : n = 3) (ht : t = 2) :
    2 ≤ n ∧ 1 ≤ t ∧ t ≤ n - 1 ∧ (deBruijnGraph (Fin d) n).IsBallIdentifiable t := by
  subst hn ht
  exact ⟨by omega, by omega, by omega, deBruijnGraph_three_isBallIdentifiable_two hd⟩

/-- `HoranDeBruijnIdentifiableConjecture` reduces equivalently to the remaining open regime
`n < 2 * t` and `t ≠ 2`. -/
theorem horanDeBruijnIdentifiableConjecture_iff_remaining_cases :
    HoranDeBruijnIdentifiableConjecture ↔
      ∀ d n t : ℕ, 3 ≤ d → 2 ≤ n → 1 ≤ t → t ≤ n - 1 → n < 2 * t → t ≠ 2 →
        (deBruijnGraph (Fin d) n).IsBallIdentifiable t := by
  rw [horanDeBruijnIdentifiableConjecture_iff]
  refine ⟨fun h d n t hd hn ht htn _ _ ↦ h d n t hd hn ht htn, fun hrem d n t hd hn ht htn ↦ ?_⟩
  by_cases hmul : 2 * t ≤ n
  · exact deBruijnGraph_isBallIdentifiable_of_two_mul_le hd hmul
  · by_cases ht2 : t = 2
    · subst ht2
      exact deBruijnGraph_isBallIdentifiable_two_of_three_le hd (by omega)
    · exact hrem d n t hd hn ht htn (lt_of_not_ge hmul) ht2

/-- Concrete non-vacuity witness: `deBruijnGraph (Fin 3) 4` is `2`-identifiable. -/
theorem deBruijnGraph_three_four_isBallIdentifiable_two :
    (deBruijnGraph (Fin 3) 4).IsBallIdentifiable 2 :=
  deBruijnGraph_isBallIdentifiable_of_two_mul_le (by omega) (by omega)

/-- Concrete non-vacuity witness: `deBruijnGraph (Fin 3) 3` is `2`-identifiable. -/
theorem deBruijnGraph_three_three_isBallIdentifiable_two :
    (deBruijnGraph (Fin 3) 3).IsBallIdentifiable 2 :=
  deBruijnGraph_three_isBallIdentifiable_two (by omega)

end ConjectureSpecializationsAndWitnesses

end Papers.arxiv_1508_00403
