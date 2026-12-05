module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1507_07059.GraphAdjacency

/-!
# Distance and Distance Signless Laplacian Spectral Radius Bounds

This module formalizes Subsections 3.3 and 3.4 of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp
upper and lower bounds for the spectral radius of a nonnegative irreducible matrix and its
applications* (`arXiv:1507.07059v1`), proving two-sided pairwise bounds and complete equality
characterizations for:

1. **Distance spectral radius $\rho^{\mathcal{D}}(G)$** (`\label{theo315}`, `\label{eq34}`):
   two-sided bounds in terms of $\sqrt{T_i T_j / (D_i D_j)}$ both over distinct vertex pairs
   $i \ne j$ and over all vertex pairs $(i, j)$, with equality if and only if $T_i / D_i$ is
   constant across all vertices.
2. **Distance signless Laplacian spectral radius $q^{\mathcal{D}}(G)$** (`\label{thm318}`,
   `\label{eq37}`): two-sided bounds in terms of
   $h(i, j) = (D_i + D_j + \sqrt{(D_i - D_j)^2 + 4 T_i T_j / (D_i D_j)}) / 2$ both over distinct
   vertex pairs $i \ne j$ and over all vertex pairs $(i, j)$, with equality if and only if
   $D_i + T_i / D_i$ is constant across all vertices.

## Main declarations (in `namespace Papers.arxiv_1507_07059.Graph`)

- **Subsection 3.3 — Distance spectral radius (`\label{theo315}`)**:
  `min_distPairBound_le_distSpectralRadius`,
  `distSpectralRadius_le_max_distPairBound`,
  `distSpectralRadius_eq_max_distPairBound_iff`,
  `distSpectralRadius_eq_min_distPairBound_iff`,
  `min_all_distPairBound_le_distSpectralRadius`,
  `distSpectralRadius_le_max_all_distPairBound`,
  `distSpectralRadius_eq_max_all_distPairBound_iff`,
  `distSpectralRadius_eq_min_all_distPairBound_iff`.
- **Subsection 3.4 — Distance signless Laplacian spectral radius (`\label{thm318}`)**:
  `min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound`,
  `distSignlessLapSpectralRadius_eq_max_distSignlessLapPairBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff`,
  `min_all_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_max_all_distSignlessLapPairBound`,
  `distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_all_distSignlessLapPairBound_iff`.

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Section 3, Subsections 3.3–3.4):
  - `\label{theo315}` (`\label{eq34}`):
    `min_distPairBound_le_distSpectralRadius`,
    `distSpectralRadius_le_max_distPairBound`,
    `distSpectralRadius_eq_max_distPairBound_iff`,
    `distSpectralRadius_eq_min_distPairBound_iff`,
    `min_all_distPairBound_le_distSpectralRadius`,
    `distSpectralRadius_le_max_all_distPairBound`,
    `distSpectralRadius_eq_max_all_distPairBound_iff`,
    `distSpectralRadius_eq_min_all_distPairBound_iff`.
  - `\label{thm318}` (`\label{eq37}`):
    `min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
    `distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound`,
    `distSignlessLapSpectralRadius_eq_max_distSignlessLapPairBound_iff`,
    `distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff`,
    `min_all_distSignlessLapPairBound_le_distSignlessLapSpectralRadius`,
    `distSignlessLapSpectralRadius_le_max_all_distSignlessLapPairBound`,
    `distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff`,
    `distSignlessLapSpectralRadius_eq_min_all_distSignlessLapPairBound_iff`.

-/

public section

namespace Papers.arxiv_1507_07059.Graph

open Matrix SimpleGraph
open scoped Matrix

/-! ### Subsection 3.3: Distance spectral radius of a connected graph -/

section DistanceBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Lower pairwise bound on the distance spectral radius over distinct vertex pairs `i ≠ j`:
`min_{i ≠ j} √((T_i T_j) / (D_i D_j)) ≤ ρ^D(G)`. -/
theorem min_distPairBound_le_distSpectralRadius {G : SimpleGraph V} (hG : G.Connected) :
    (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) ≤
      distSpectralRadius G := by
  classical
  have h := min_diagShiftPairBound_le_realSpectralRadius (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero] at h
  rw [distSpectralRadius_def]
  refine le_trans ?_ h
  rw [Finset.le_inf'_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_zero G p.1 p.2]
  exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound G e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hG])

/-- Upper pairwise bound on the distance spectral radius over distinct vertex pairs `i ≠ j`:
`ρ^D(G) ≤ max_{i ≠ j} √((T_i T_j) / (D_i D_j))`. -/
theorem distSpectralRadius_le_max_distPairBound {G : SimpleGraph V} (hG : G.Connected) :
    distSpectralRadius G ≤
      (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) := by
  classical
  have h := realSpectralRadius_le_max_diagShiftPairBound (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero] at h
  rw [distSpectralRadius_def]
  refine h.trans ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_zero G p.1 p.2]
  exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound G e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hG])

/-- Equality characterization for the upper pairwise distance spectral bound over distinct pairs:
`ρ^D(G) = max_{i ≠ j} √((T_i T_j) / (D_i D_j))` if and only if `T_i / D_i` is constant. -/
theorem distSpectralRadius_eq_max_distPairBound_iff {G : SimpleGraph V}
    (hG : G.Connected) :
    distSpectralRadius G =
        (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) ↔
      ∀ i j : V, (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_max_diagShiftPairBound_iff (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero, zero_add, rowSum_distanceMatrix,
    secondRowSum_distanceMatrix] at h
  rw [distSpectralRadius_def]
  have hsup :
      (nonzeroEntryPairs (G.distanceMatrix ℝ)).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hG))
          (fun p ↦ diagShiftPairBound (G.distanceMatrix ℝ) (fun _ ↦ 0) p.1 p.2) =
        (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_zero G p.1 p.2]
      exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound G e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hG])
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_zero G p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ diagShiftPairBound (G.distanceMatrix ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hG])
  rw [← hsup, h]
  constructor
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · exact hconst
    · have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      by_cases h3 : 3 ≤ Fintype.card V
      · exact absurd hbal.1 (distanceMatrix_not_hasBipartiteSupport_of_three_le hG h3)
      · exact secondDistDegree_div_transmission_const_of_card_eq_two hG (by omega)
  · exact Or.inl

/-- Equality characterization for the lower pairwise distance spectral bound over distinct pairs:
`ρ^D(G) = min_{i ≠ j} √((T_i T_j) / (D_i D_j))` if and only if `T_i / D_i` is constant. -/
theorem distSpectralRadius_eq_min_distPairBound_iff {G : SimpleGraph V}
    (hG : G.Connected) :
    distSpectralRadius G =
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) ↔
      ∀ i j : V, (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_min_diagShiftPairBound_iff (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [diagonal_zero, add_zero, zero_add, rowSum_distanceMatrix,
    secondRowSum_distanceMatrix] at h
  rw [distSpectralRadius_def]
  have hinf :
      (nonzeroEntryPairs (G.distanceMatrix ℝ)).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hG))
          (fun p ↦ diagShiftPairBound (G.distanceMatrix ℝ) (fun _ ↦ 0) p.1 p.2) =
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_zero G p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ diagShiftPairBound (G.distanceMatrix ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hG])
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_zero G p.1 p.2]
      exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound G e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hG])
  rw [← hinf, h]
  constructor
  · rintro (hconst | ⟨U, W, l, hbal⟩)
    · exact hconst
    · have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      by_cases h3 : 3 ≤ Fintype.card V
      · exact absurd hbal.1 (distanceMatrix_not_hasBipartiteSupport_of_three_le hG h3)
      · exact secondDistDegree_div_transmission_const_of_card_eq_two hG (by omega)
  · exact Or.inl

/-- Lower all-pairs bound on the distance spectral radius:
`min_{i, j} √((T_i T_j) / (D_i D_j)) ≤ ρ^D(G)`. -/
theorem min_all_distPairBound_le_distSpectralRadius {G : SimpleGraph V}
    (hG : G.Connected) :
    (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty (fun p ↦ distPairBound G p.1 p.2) ≤
      distSpectralRadius G := by
  refine le_trans ?_ (min_distPairBound_le_distSpectralRadius hG)
  rw [Finset.le_inf'_iff]
  intro p _
  exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound G e.1 e.2) (Finset.mem_univ p)

/-- Upper all-pairs bound on the distance spectral radius:
`ρ^D(G) ≤ max_{i, j} √((T_i T_j) / (D_i D_j))`. -/
theorem distSpectralRadius_le_max_all_distPairBound {G : SimpleGraph V}
    (hG : G.Connected) :
    distSpectralRadius G ≤
      (Finset.univ : Finset (V × V)).sup'
        Finset.univ_nonempty (fun p ↦ distPairBound G p.1 p.2) := by
  refine (distSpectralRadius_le_max_distPairBound hG).trans ?_
  rw [Finset.sup'_le_iff]
  intro p _
  exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound G e.1 e.2) (Finset.mem_univ p)

/-- Equality characterization for the upper all-pairs distance spectral bound:
`ρ^D(G) = max_{i, j} √((T_i T_j) / (D_i D_j))` if and only if `T_i / D_i` is constant. -/
theorem distSpectralRadius_eq_max_all_distPairBound_iff {G : SimpleGraph V}
    (hG : G.Connected) :
    distSpectralRadius G =
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distPairBound G p.1 p.2) ↔
      ∀ i j : V, (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  constructor
  · intro hEq
    have h1 := distSpectralRadius_le_max_distPairBound hG
    have h2 : (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) ≤
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distPairBound G p.1 p.2) := by
      rw [Finset.sup'_le_iff]
      intro p _
      exact Finset.le_sup' (f := fun e : V × V ↦ distPairBound G e.1 e.2) (Finset.mem_univ p)
    exact (distSpectralRadius_eq_max_distPairBound_iff hG).mp (le_antisymm h1 (hEq ▸ h2))
  · intro hconst
    have hrho := (distSpectralRadius_eq_max_distPairBound_iff hG).mpr hconst
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hconst_pair : ∀ i j : V, distPairBound G i j =
        (secondDistDegree G u : ℝ) / (G.transmission u : ℝ) := by
      intro i j
      rw [distPairBound_def]
      have hdiv : ((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
          ((G.transmission i : ℝ) * (G.transmission j : ℝ)) =
          ((secondDistDegree G u : ℝ) / (G.transmission u : ℝ)) ^ 2 := by
        have hi := hconst i u
        have hj := hconst j u
        have : ((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
            ((G.transmission i : ℝ) * (G.transmission j : ℝ)) =
            ((secondDistDegree G i : ℝ) / (G.transmission i : ℝ)) *
              ((secondDistDegree G j : ℝ) / (G.transmission j : ℝ)) := by ring
        rw [this, hi, hj, sq]
      rw [hdiv, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hsup_all :
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distPairBound G p.1 p.2) =
          (secondDistDegree G u : ℝ) / (G.transmission u : ℝ) := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro p _
        exact (hconst_pair p.1 p.2).le
      · exact (hconst_pair u u).symm.le.trans
          (Finset.le_sup' (f := fun e : V × V ↦ distPairBound G e.1 e.2)
            (Finset.mem_univ (u, u)))
    have hsup_off :
        (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) =
          (secondDistDegree G u : ℝ) / (G.transmission u : ℝ) := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro p _
        exact (hconst_pair p.1 p.2).le
      · exact (hconst_pair u v).symm.le.trans
          (Finset.le_sup' (f := fun e : V × V ↦ distPairBound G e.1 e.2)
            ((mem_offDiagPairs (p := (u, v))).mpr huv))
    rw [hrho, hsup_off, hsup_all]

/-- Equality characterization for the lower all-pairs distance spectral bound:
`ρ^D(G) = min_{i, j} √((T_i T_j) / (D_i D_j))` if and only if `T_i / D_i` is constant. -/
theorem distSpectralRadius_eq_min_all_distPairBound_iff {G : SimpleGraph V}
    (hG : G.Connected) :
    distSpectralRadius G =
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distPairBound G p.1 p.2) ↔
      ∀ i j : V, (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  constructor
  · intro hEq
    have h1 := min_distPairBound_le_distSpectralRadius hG
    have h2 : (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
        (fun p ↦ distPairBound G p.1 p.2) ≤
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) := by
      rw [Finset.le_inf'_iff]
      intro p _
      exact Finset.inf'_le (f := fun e : V × V ↦ distPairBound G e.1 e.2) (Finset.mem_univ p)
    exact (distSpectralRadius_eq_min_distPairBound_iff hG).mp (le_antisymm (hEq ▸ h2) h1)
  · intro hconst
    have hrho := (distSpectralRadius_eq_min_distPairBound_iff hG).mpr hconst
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hconst_pair : ∀ i j : V, distPairBound G i j =
        (secondDistDegree G u : ℝ) / (G.transmission u : ℝ) := by
      intro i j
      rw [distPairBound_def]
      have hdiv : ((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
          ((G.transmission i : ℝ) * (G.transmission j : ℝ)) =
          ((secondDistDegree G u : ℝ) / (G.transmission u : ℝ)) ^ 2 := by
        have hi := hconst i u
        have hj := hconst j u
        have : ((secondDistDegree G i : ℝ) * (secondDistDegree G j : ℝ)) /
            ((G.transmission i : ℝ) * (G.transmission j : ℝ)) =
            ((secondDistDegree G i : ℝ) / (G.transmission i : ℝ)) *
              ((secondDistDegree G j : ℝ) / (G.transmission j : ℝ)) := by ring
        rw [this, hi, hj, sq]
      rw [hdiv, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hinf_all :
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distPairBound G p.1 p.2) =
          (secondDistDegree G u : ℝ) / (G.transmission u : ℝ) := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distPairBound G e.1 e.2)
          (Finset.mem_univ (u, u))).trans (hconst_pair u u).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    have hinf_off :
        (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distPairBound G p.1 p.2) =
          (secondDistDegree G u : ℝ) / (G.transmission u : ℝ) := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distPairBound G e.1 e.2)
          ((mem_offDiagPairs (p := (u, v))).mpr huv)).trans (hconst_pair u v).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    rw [hrho, hinf_off, hinf_all]

end DistanceBounds

/-! ### Subsection 3.4: Distance signless Laplacian spectral radius of a connected graph -/

section DistSignlessLapBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Lower pairwise bound on the distance signless Laplacian spectral radius over distinct pairs:
`min_{i ≠ j} h(i, j) ≤ q^D(G)`. -/
theorem min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius {G : SimpleGraph V}
    (hG : G.Connected) :
    (offDiagPairs V).inf' offDiagPairs_nonempty (fun p ↦ distSignlessLapPairBound G p.1 p.2) ≤
      G.distSignlessLapSpectralRadius := by
  classical
  have h := min_rowSumShiftPairBound_le_realSpectralRadius (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  refine le_trans ?_ h
  rw [Finset.le_inf'_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_tr G p.1 p.2]
  exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hG])

/-- Upper pairwise bound on the distance signless Laplacian spectral radius over distinct pairs:
`q^D(G) ≤ max_{i ≠ j} h(i, j)`. -/
theorem distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound {G : SimpleGraph V}
    (hG : G.Connected) :
    G.distSignlessLapSpectralRadius ≤
      (offDiagPairs V).sup' offDiagPairs_nonempty (fun p ↦ distSignlessLapPairBound G p.1 p.2) := by
  classical
  have h := realSpectralRadius_le_max_rowSumShiftPairBound (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  refine h.trans ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  rw [distanceMatrix_diagShiftPairBound_tr G p.1 p.2]
  exact Finset.le_sup' (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
    (by rwa [← distanceMatrix_nonzeroEntryPairs hG])

/-- Equality characterization for the upper distance signless Laplacian bound over distinct pairs:
`q^D(G) = max_{i ≠ j} h(i, j)` if and only if `D_i + T_i / D_i` is constant. -/
theorem distSignlessLapSpectralRadius_eq_max_distSignlessLapPairBound_iff
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius =
        (offDiagPairs V).sup' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) ↔
      ∀ i j : V, (G.transmission i : ℝ) + (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (G.transmission j : ℝ) + (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_max_rowSumShiftPairBound_iff (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  simp only [rowSum_distanceMatrix, secondRowSum_distanceMatrix] at h
  have hsup :
      (nonzeroEntryPairs (G.distanceMatrix ℝ)).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hG))
          (fun p ↦ diagShiftPairBound (G.distanceMatrix ℝ) (G.distanceMatrix ℝ).rowSum p.1 p.2) =
        (offDiagPairs V).sup' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_tr G p.1 p.2]
      exact Finset.le_sup' (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hG])
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_tr G p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ diagShiftPairBound (G.distanceMatrix ℝ)
          (G.distanceMatrix ℝ).rowSum e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hG])
  rwa [← hsup]

/-- Equality characterization for the lower distance signless Laplacian bound over distinct pairs:
`q^D(G) = min_{i ≠ j} h(i, j)` if and only if `D_i + T_i / D_i` is constant. -/
theorem distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius =
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) ↔
      ∀ i j : V, (G.transmission i : ℝ) + (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (G.transmission j : ℝ) + (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_min_rowSumShiftPairBound_iff (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  simp only [rowSum_distanceMatrix, secondRowSum_distanceMatrix] at h
  have hinf :
      (nonzeroEntryPairs (G.distanceMatrix ℝ)).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_distanceMatrix hG))
          (fun p ↦ diagShiftPairBound (G.distanceMatrix ℝ) (G.distanceMatrix ℝ).rowSum p.1 p.2) =
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [← distanceMatrix_diagShiftPairBound_tr G p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ diagShiftPairBound (G.distanceMatrix ℝ)
          (G.distanceMatrix ℝ).rowSum e.1 e.2)
        (by rwa [distanceMatrix_nonzeroEntryPairs hG])
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [distanceMatrix_diagShiftPairBound_tr G p.1 p.2]
      exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
        (by rwa [← distanceMatrix_nonzeroEntryPairs hG])
  rwa [← hinf]

/-- Lower all-pairs bound on the distance signless Laplacian spectral radius:
`min_{i, j} h(i, j) ≤ q^D(G)`. -/
theorem min_all_distSignlessLapPairBound_le_distSignlessLapSpectralRadius
    {G : SimpleGraph V} (hG : G.Connected) :
    (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
        (fun p ↦ distSignlessLapPairBound G p.1 p.2) ≤ G.distSignlessLapSpectralRadius := by
  refine le_trans ?_ (min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius hG)
  rw [Finset.le_inf'_iff]
  intro p _
  exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
    (Finset.mem_univ p)

/-- Upper all-pairs bound on the distance signless Laplacian spectral radius:
`q^D(G) ≤ max_{i, j} h(i, j)`. -/
theorem distSignlessLapSpectralRadius_le_max_all_distSignlessLapPairBound
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius ≤
      (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
        (fun p ↦ distSignlessLapPairBound G p.1 p.2) := by
  refine (distSignlessLapSpectralRadius_le_max_distSignlessLapPairBound hG).trans ?_
  rw [Finset.sup'_le_iff]
  intro p _
  exact Finset.le_sup' (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
    (Finset.mem_univ p)

/-- Equality characterization for the upper all-pairs distance signless Laplacian bound:
`q^D(G) = max_{i, j} h(i, j)` if and only if `D_i + T_i / D_i` is constant. -/
theorem distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius =
        (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) ↔
      ∀ i j : V, (G.transmission i : ℝ) + (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (G.transmission j : ℝ) + (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  classical
  have h := realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff (isIrreducible_distanceMatrix hG)
    (distanceMatrix_self G ℝ)
  rw [distanceMatrix_add_diagonal_rowSum, ← distSignlessLapSpectralRadius_def] at h
  simp only [rowSum_distanceMatrix, secondRowSum_distanceMatrix,
    distanceMatrix_diagShiftPairBound_tr] at h
  exact h

/-- Equality characterization for the lower all-pairs distance signless Laplacian bound:
`q^D(G) = min_{i, j} h(i, j)` if and only if `D_i + T_i / D_i` is constant. -/
theorem distSignlessLapSpectralRadius_eq_min_all_distSignlessLapPairBound_iff
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius =
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) ↔
      ∀ i j : V, (G.transmission i : ℝ) + (secondDistDegree G i : ℝ) / (G.transmission i : ℝ) =
        (G.transmission j : ℝ) + (secondDistDegree G j : ℝ) / (G.transmission j : ℝ) := by
  constructor
  · intro hEq
    have h1 := min_distSignlessLapPairBound_le_distSignlessLapSpectralRadius hG
    have h2 : (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
        (fun p ↦ distSignlessLapPairBound G p.1 p.2) ≤
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) := by
      rw [Finset.le_inf'_iff]
      intro p _
      exact Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
        (Finset.mem_univ p)
    exact (distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff hG).mp
      (le_antisymm (hEq ▸ h2) h1)
  · intro hconst
    have hrho := (distSignlessLapSpectralRadius_eq_min_distSignlessLapPairBound_iff hG).mpr hconst
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    set c := (G.transmission u : ℝ) + (secondDistDegree G u : ℝ) / (G.transmission u : ℝ)
    have hconst_pair : ∀ i j : V, distSignlessLapPairBound G i j = c := fun i j ↦ by
      have hmem := diagShiftPairBound_mem_Icc (isIrreducible_distanceMatrix hG)
        (G.distanceMatrix ℝ).rowSum i j
      rw [distanceMatrix_diagShiftPairBound_tr, rowSum_distanceMatrix, rowSum_distanceMatrix,
        secondRowSum_distanceMatrix, secondRowSum_distanceMatrix, hconst i u, hconst j u,
        min_self, max_self] at hmem
      exact le_antisymm hmem.2 hmem.1
    have hinf_all :
        (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) = c := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
          (Finset.mem_univ (u, u))).trans (hconst_pair u u).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    have hinf_off :
        (offDiagPairs V).inf' offDiagPairs_nonempty
          (fun p ↦ distSignlessLapPairBound G p.1 p.2) = c := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (f := fun e : V × V ↦ distSignlessLapPairBound G e.1 e.2)
          ((mem_offDiagPairs (p := (u, v))).mpr huv)).trans (hconst_pair u v).le
      · rw [Finset.le_inf'_iff]
        intro p _
        exact (hconst_pair p.1 p.2).ge
    rw [hrho, hinf_off, hinf_all]

end DistSignlessLapBounds

end Papers.arxiv_1507_07059.Graph
