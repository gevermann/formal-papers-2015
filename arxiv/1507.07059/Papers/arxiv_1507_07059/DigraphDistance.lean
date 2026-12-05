module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1507_07059.DigraphDefs

/-!
# Distance and Distance Signless Laplacian Spectral Radius Bounds for Digraphs

This module formalizes Subsections 4.3 and 4.4 of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp
upper and lower bounds for the spectral radius of a nonnegative irreducible matrix and its
applications* (`arXiv:1507.07059v1`), establishing sharp pairwise upper and lower bounds and
equality characterizations (both over distinct vertex pairs $i \ne j$ and over all vertex pairs
$i, j$) for:

1. The **distance spectral radius** $\rho^{\mathcal{D}}(\overrightarrow{G})$ (`\label{thm47}`,
   `\label{eq44}`), bounded by $\sqrt{T_i^+ T_j^+ / (D_i^+ D_j^+)}$, with equality iff
   $T_i^+ / D_i^+$ is constant across all vertices.
2. The **distance signless Laplacian spectral radius** $q^{\mathcal{D}}(\overrightarrow{G})$
   (`\label{thm49}`, `\label{eq47}`), bounded by
   $H(i, j) = (D_i^+ + D_j^+ + \sqrt{(D_i^+ - D_j^+)^2 + 4 T_i^+ T_j^+ / (D_i^+ D_j^+)}) / 2$,
   with equality iff $D_i^+ + T_i^+ / D_i^+$ is constant across all vertices.

## Main declarations

- **Subsection 4.3 (`\label{thm47}`)**:
  `Papers.arxiv_1507_07059.DirectedGraph.min_distPairBound_le_distSpectralRadius`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_le_max_distPairBound`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_max_distPairBound_iff`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_min_distPairBound_iff`,
  `Papers.arxiv_1507_07059.DirectedGraph.min_all_distPairBound_le_distSpectralRadius`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_le_max_all_distPairBound`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_max_all_distPairBound_iff`,
  `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_min_all_distPairBound_iff`.
- **Subsection 4.4 (`\label{thm49}`)**:
  `Papers.arxiv_1507_07059.DirectedGraph`
  (`min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound`,
  `distSignlessLapSpectralRadius_eq_max_distSignlessLapPairBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff`,
  `min_all_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_max_all_distSignlessLapPairBound`,
  `distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_all_distSignlessLapPairBound_iff`).

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Subsections 4.3–4.4):
  - `\label{thm47}` (`\label{eq44}`):
    `Papers.arxiv_1507_07059.DirectedGraph.min_distPairBound_le_distSpectralRadius`,
    `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_le_max_distPairBound`,
    `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_max_distPairBound_iff`,
    `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_min_distPairBound_iff`,
    `Papers.arxiv_1507_07059.DirectedGraph.min_all_distPairBound_le_distSpectralRadius`,
    `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_le_max_all_distPairBound`,
    `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_max_all_distPairBound_iff`,
    `Papers.arxiv_1507_07059.DirectedGraph.distSpectralRadius_eq_min_all_distPairBound_iff`.
  - `\label{thm49}` (`\label{eq47}`):
    `Papers.arxiv_1507_07059.DirectedGraph`
    (`min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
    `distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound`,
    `distSignlessLapSpectralRadius_eq_max_distSignlessLapPairBound_iff`,
    `distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff`,
    `min_all_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
    `distSignlessLapSpectralRadius_le_max_all_distSignlessLapPairBound`,
    `distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff`,
    `distSignlessLapSpectralRadius_eq_min_all_distSignlessLapPairBound_iff`).
-/

public section

namespace Papers.arxiv_1507_07059.DirectedGraph

open Matrix Digraph
open scoped Matrix

/-! ### Subsection 4.3: Distance spectral radius of a digraph (`\label{thm47}`) -/

section DistanceBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Lower pairwise bound on the digraph distance spectral radius over distinct pairs `i ≠ j`:
`min_{i ≠ j} √((T_i^+ T_j^+) / (D_i^+ D_j^+)) ≤ ρ^D(D)`. -/
theorem min_distPairBound_le_distSpectralRadius {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) ≤
      distSpectralRadius D := by
  classical
  have h := min_diagShiftPairBound_le_realSpectralRadius (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero] at h
  rw [distSpectralRadius_def]
  refine le_trans ?_ h
  rw [Finset.le_inf'_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_zero D p.1 p.2]
  exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound D e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hD])

/-- Upper pairwise bound on the digraph distance spectral radius over distinct pairs `i ≠ j`:
`ρ^D(D) ≤ max_{i ≠ j} √((T_i^+ T_j^+) / (D_i^+ D_j^+))`. -/
theorem distSpectralRadius_le_max_distPairBound {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    distSpectralRadius D ≤
      (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) := by
  classical
  have h := realSpectralRadius_le_max_diagShiftPairBound (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero] at h
  rw [distSpectralRadius_def]
  refine h.trans ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_zero D p.1 p.2]
  exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound D e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hD])

/-- Equality characterization for the upper digraph distance spectral bound over distinct pairs:
`ρ^D(D) = max_{i ≠ j} √((T_i^+ T_j^+) / (D_i^+ D_j^+))` if and only if `T_i^+ / D_i^+` is
constant across all vertices. -/
theorem distSpectralRadius_eq_max_distPairBound_iff {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    distSpectralRadius D =
        (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) ↔
      ∀ i j : V, (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
        (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_max_diagShiftPairBound_iff (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero, zero_add, rowSum_distanceMatrix,
    secondRowSum_distanceMatrix] at h
  rw [distSpectralRadius_def]
  have hsup :
      (nonzeroEntryPairs (distanceMatrix D ℝ)).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hD))
          (fun p ↦ diagShiftPairBound (distanceMatrix D ℝ) (fun _ ↦ 0) p.1 p.2) =
        (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound D e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hD])
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ diagShiftPairBound (distanceMatrix D ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hD])
  rw [← hsup, h]
  constructor
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · exact hconst
    · have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      by_cases h3 : 3 ≤ Fintype.card V
      · exact absurd hbal.1 (distanceMatrix_not_hasBipartiteSupport_of_three_le hD h3)
      · exact secondDistOutDegree_div_transmission_const_of_card_eq_two hD (by omega)
  · exact Or.inl

/-- Equality characterization for the lower digraph distance spectral bound over distinct pairs:
`ρ^D(D) = min_{i ≠ j} √((T_i^+ T_j^+) / (D_i^+ D_j^+))` if and only if `T_i^+ / D_i^+` is
constant across all vertices. -/
theorem distSpectralRadius_eq_min_distPairBound_iff {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    distSpectralRadius D =
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) ↔
      ∀ i j : V, (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
        (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_min_diagShiftPairBound_iff (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero, zero_add, rowSum_distanceMatrix,
    secondRowSum_distanceMatrix] at h
  rw [distSpectralRadius_def]
  have hinf :
      (nonzeroEntryPairs (distanceMatrix D ℝ)).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hD))
          (fun p ↦ diagShiftPairBound (distanceMatrix D ℝ) (fun _ ↦ 0) p.1 p.2) =
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ diagShiftPairBound (distanceMatrix D ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hD])
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound D e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hD])
  rw [← hinf, h]
  constructor
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · exact hconst
    · have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      by_cases h3 : 3 ≤ Fintype.card V
      · exact absurd hbal.1 (distanceMatrix_not_hasBipartiteSupport_of_three_le hD h3)
      · exact secondDistOutDegree_div_transmission_const_of_card_eq_two hD (by omega)
  · exact Or.inl

/-- Lower all-pairs bound on the digraph distance spectral radius:
`min_{i, j} √((T_i^+ T_j^+) / (D_i^+ D_j^+)) ≤ ρ^D(D)`. -/
theorem min_all_distPairBound_le_distSpectralRadius {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty (fun p ↦ distPairBound D p.1 p.2) ≤
      distSpectralRadius D := by
  refine le_trans ?_ (min_distPairBound_le_distSpectralRadius hD)
  rw [Finset.le_inf'_iff]
  intro p _
  exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound D e.1 e.2) (Finset.mem_univ p)

/-- Upper all-pairs bound on the digraph distance spectral radius:
`ρ^D(D) ≤ max_{i, j} √((T_i^+ T_j^+) / (D_i^+ D_j^+))`. -/
theorem distSpectralRadius_le_max_all_distPairBound {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    distSpectralRadius D ≤
      (Finset.univ : Finset (V × V)).sup'
        Finset.univ_nonempty (fun p ↦ distPairBound D p.1 p.2) := by
  refine (distSpectralRadius_le_max_distPairBound hD).trans ?_
  rw [Finset.sup'_le_iff]
  intro p _
  exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound D e.1 e.2) (Finset.mem_univ p)

omit [Nontrivial V] in
private lemma distPairBound_eq_of_const {D : Digraph V} {u : V}
    (hconst : ∀ i j : V, (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
      (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ)) (i j : V) :
    distPairBound D i j = (secondDistOutDegree D u : ℝ) / (transmission D u : ℝ) := by
  rw [distPairBound_def]
  have hdiv : ((secondDistOutDegree D i : ℝ) * (secondDistOutDegree D j : ℝ)) /
      ((transmission D i : ℝ) * (transmission D j : ℝ)) =
      ((secondDistOutDegree D u : ℝ) / (transmission D u : ℝ)) ^ 2 := by
    have hi := hconst i u
    have hj := hconst j u
    have : ((secondDistOutDegree D i : ℝ) * (secondDistOutDegree D j : ℝ)) /
        ((transmission D i : ℝ) * (transmission D j : ℝ)) =
        ((secondDistOutDegree D i : ℝ) / (transmission D i : ℝ)) *
          ((secondDistOutDegree D j : ℝ) / (transmission D j : ℝ)) := by ring
    rw [this, hi, hj, sq]
  rw [hdiv, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

/-- Equality characterization for the upper all-pairs digraph distance spectral bound:
`ρ^D(D) = max_{i, j} √((T_i^+ T_j^+) / (D_i^+ D_j^+))` if and only if `T_i^+ / D_i^+` is
constant across all vertices. -/
theorem distSpectralRadius_eq_max_all_distPairBound_iff {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    distSpectralRadius D =
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distPairBound D p.1 p.2) ↔
      ∀ i j : V, (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
        (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  constructor
  · intro hEq
    have h1 := distSpectralRadius_le_max_distPairBound hD
    have h2 : (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) ≤
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distPairBound D p.1 p.2) := by
      rw [Finset.sup'_le_iff]
      intro p _
      exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound D e.1 e.2) (Finset.mem_univ p)
    exact (distSpectralRadius_eq_max_distPairBound_iff hD).mp (le_antisymm h1 (hEq ▸ h2))
  · intro hconst
    have hrho := (distSpectralRadius_eq_max_distPairBound_iff hD).mpr hconst
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hconst_pair := distPairBound_eq_of_const (u := u) hconst
    have hsup_all :
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distPairBound D p.1 p.2) =
          (secondDistOutDegree D u : ℝ) / (transmission D u : ℝ) := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro p _
        exact (hconst_pair p.1 p.2).le
      · exact (hconst_pair u u).symm.le.trans
          (Finset.le_sup' (f := fun e : V × V ↦ distPairBound D e.1 e.2) (Finset.mem_univ (u, u)))
    have hsup_off :
        (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) =
          (secondDistOutDegree D u : ℝ) / (transmission D u : ℝ) := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro p _
        exact (hconst_pair p.1 p.2).le
      · exact (hconst_pair u v).symm.le.trans
          (Finset.le_sup' (f := fun e : V × V ↦ distPairBound D e.1 e.2)
            ((mem_offDiagPairs (p := (u, v))).mpr huv))
    rw [hrho, hsup_off, hsup_all]

/-- Equality characterization for the lower all-pairs digraph distance spectral bound:
`ρ^D(D) = min_{i, j} √((T_i^+ T_j^+) / (D_i^+ D_j^+))` if and only if `T_i^+ / D_i^+` is
constant across all vertices. -/
theorem distSpectralRadius_eq_min_all_distPairBound_iff {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    distSpectralRadius D =
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distPairBound D p.1 p.2) ↔
      ∀ i j : V, (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
        (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  constructor
  · intro hEq
    have h1 := min_distPairBound_le_distSpectralRadius hD
    have h2 : (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
        (fun p ↦ distPairBound D p.1 p.2) ≤
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) := by
      rw [Finset.le_inf'_iff]
      intro p _
      exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound D e.1 e.2) (Finset.mem_univ p)
    exact (distSpectralRadius_eq_min_distPairBound_iff hD).mp (le_antisymm (hEq ▸ h2) h1)
  · intro hconst
    have hrho := (distSpectralRadius_eq_min_distPairBound_iff hD).mpr hconst
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hconst_pair := distPairBound_eq_of_const (u := u) hconst
    have hinf_all :
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distPairBound D p.1 p.2) =
          (secondDistOutDegree D u : ℝ) / (transmission D u : ℝ) := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distPairBound D e.1 e.2)
          (Finset.mem_univ (u, u))).trans (hconst_pair u u).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    have hinf_off :
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound D p.1 p.2) =
          (secondDistOutDegree D u : ℝ) / (transmission D u : ℝ) := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distPairBound D e.1 e.2)
          ((mem_offDiagPairs (p := (u, v))).mpr huv)).trans (hconst_pair u v).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    rw [hrho, hinf_off, hinf_all]

end DistanceBounds

/-! ### Subsection 4.4: Distance signless Laplacian spectral radius (`\label{thm49}`) -/

section DistSignlessLapBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Lower pairwise bound on the digraph distance signless Laplacian spectral radius over distinct
pairs `i ≠ j`: `min_{i ≠ j} H(i, j) ≤ q^D(D)`. -/
theorem min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distSignlessLapPairBound D p.1 p.2) ≤
      distSignlessLapSpectralRadius D := by
  classical
  have h := min_rowSumShiftPairBound_le_realSpectralRadius (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  refine le_trans ?_ h
  rw [Finset.le_inf'_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_tr D p.1 p.2]
  exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hD])

/-- Upper pairwise bound on the digraph distance signless Laplacian spectral radius over distinct
pairs `i ≠ j`: `q^D(D) ≤ max_{i ≠ j} H(i, j)`. -/
theorem distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    distSignlessLapSpectralRadius D ≤
      (offDiagPairs V).sup' offDiagPairs_nonempty
        (fun p ↦ distSignlessLapPairBound D p.1 p.2) := by
  classical
  have h := realSpectralRadius_le_max_rowSumShiftPairBound (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  refine h.trans ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_tr D p.1 p.2]
  exact Finset.le_sup' (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hD])

/-- Equality characterization for the upper digraph distance signless Laplacian bound over distinct
pairs: `q^D(D) = max_{i ≠ j} H(i, j)` if and only if `D_i^+ + T_i^+ / D_i^+` is constant across all
vertices. -/
theorem distSignlessLapSpectralRadius_eq_max_distSignlessLapPairBound_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    distSignlessLapSpectralRadius D =
        (offDiagPairs V).sup' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) ↔
      ∀ i j : V,
        (transmission D i : ℝ) + (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
          (transmission D j : ℝ) + (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_max_rowSumShiftPairBound_iff (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  simp only [rowSum_distanceMatrix, secondRowSum_distanceMatrix] at h
  have hsup :
      (nonzeroEntryPairs (distanceMatrix D ℝ)).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hD))
          (fun p ↦ diagShiftPairBound (distanceMatrix D ℝ)
            (distanceMatrix D ℝ).rowSum p.1 p.2) =
        (offDiagPairs V).sup' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_tr D p.1 p.2]
      exact Finset.le_sup' (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hD])
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_tr D p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ diagShiftPairBound (distanceMatrix D ℝ)
          (distanceMatrix D ℝ).rowSum e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hD])
  rwa [← hsup]

/-- Equality characterization for the lower digraph distance signless Laplacian bound over distinct
pairs: `q^D(D) = min_{i ≠ j} H(i, j)` if and only if `D_i^+ + T_i^+ / D_i^+` is constant across all
vertices. -/
theorem distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    distSignlessLapSpectralRadius D =
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) ↔
      ∀ i j : V,
        (transmission D i : ℝ) + (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
          (transmission D j : ℝ) + (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_min_rowSumShiftPairBound_iff (isIrreducible_distanceMatrix hD)
    (distanceMatrix_diag_zero D)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  simp only [rowSum_distanceMatrix, secondRowSum_distanceMatrix] at h
  have hinf :
      (nonzeroEntryPairs (distanceMatrix D ℝ)).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hD))
          (fun p ↦ diagShiftPairBound (distanceMatrix D ℝ)
            (distanceMatrix D ℝ).rowSum p.1 p.2) =
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_tr D p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ diagShiftPairBound (distanceMatrix D ℝ)
          (distanceMatrix D ℝ).rowSum e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hD])
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_tr D p.1 p.2]
      exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hD])
  rwa [← hinf]

/-- Lower all-pairs bound on the digraph distance signless Laplacian spectral radius:
`min_{i, j} H(i, j) ≤ q^D(D)`. -/
theorem min_all_distSignlessLapPairBound_le_distSignlessLapSpectralRadius
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
        (fun p ↦ distSignlessLapPairBound D p.1 p.2) ≤ distSignlessLapSpectralRadius D := by
  refine le_trans ?_ (min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius hD)
  rw [Finset.le_inf'_iff]
  intro p _
  exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
    (Finset.mem_univ p)

/-- Upper all-pairs bound on the digraph distance signless Laplacian spectral radius:
`q^D(D) ≤ max_{i, j} H(i, j)`. -/
theorem distSignlessLapSpectralRadius_le_max_all_distSignlessLapPairBound
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    distSignlessLapSpectralRadius D ≤
      (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
        (fun p ↦ distSignlessLapPairBound D p.1 p.2) := by
  refine (distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound hD).trans ?_
  rw [Finset.sup'_le_iff]
  intro p _
  exact Finset.le_sup' (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
    (Finset.mem_univ p)

/-- Equality characterization for the upper all-pairs digraph distance signless Laplacian bound:
`q^D(D) = max_{i, j} H(i, j)` if and only if `D_i^+ + T_i^+ / D_i^+` is constant across all
vertices. -/
theorem distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    distSignlessLapSpectralRadius D =
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) ↔
      ∀ i j : V,
        (transmission D i : ℝ) + (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
          (transmission D j : ℝ) + (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff
    (isIrreducible_distanceMatrix hD) (distanceMatrix_diag_zero D)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  simp only [rowSum_distanceMatrix, secondRowSum_distanceMatrix,
    distanceMatrix_diagShiftPairBound_tr] at h
  exact h

/-- Equality characterization for the lower all-pairs digraph distance signless Laplacian bound:
`q^D(D) = min_{i, j} H(i, j)` if and only if `D_i^+ + T_i^+ / D_i^+` is constant across all
vertices. -/
theorem distSignlessLapSpectralRadius_eq_min_all_distSignlessLapPairBound_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    distSignlessLapSpectralRadius D =
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) ↔
      ∀ i j : V,
        (transmission D i : ℝ) + (secondDistOutDegree D i : ℝ) / (transmission D i : ℝ) =
          (transmission D j : ℝ) + (secondDistOutDegree D j : ℝ) / (transmission D j : ℝ) := by
  constructor
  · intro hEq
    have h1 := min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius hD
    have h2 : (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
        (fun p ↦ distSignlessLapPairBound D p.1 p.2) ≤
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) := by
      rw [Finset.le_inf'_iff]
      intro p _
      exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
        (Finset.mem_univ p)
    exact (distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff hD).mp
      (le_antisymm (hEq ▸ h2) h1)
  · intro hconst
    have hrho := (distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff hD).mpr hconst
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    set c := (transmission D u : ℝ) + (secondDistOutDegree D u : ℝ) / (transmission D u : ℝ)
    have hconst_pair : ∀ i j : V, distSignlessLapPairBound D i j = c := fun i j ↦ by
      have hmem :=
        diagShiftPairBound_mem_Icc (isIrreducible_distanceMatrix hD)
          (distanceMatrix D ℝ).rowSum i j
      rw [distanceMatrix_diagShiftPairBound_tr, rowSum_distanceMatrix, rowSum_distanceMatrix,
        secondRowSum_distanceMatrix, secondRowSum_distanceMatrix, hconst i u, hconst j u,
        min_self, max_self] at hmem
      exact le_antisymm hmem.2 hmem.1
    have hinf_all :
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) = c := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
          (Finset.mem_univ (u, u))).trans (hconst_pair u u).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    have hinf_off :
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound D p.1 p.2) = c := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound D e.1 e.2)
          ((mem_offDiagPairs (p := (u, v))).mpr huv)).trans (hconst_pair u v).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    rw [hrho, hinf_off, hinf_all]

end DistSignlessLapBounds

end Papers.arxiv_1507_07059.DirectedGraph
