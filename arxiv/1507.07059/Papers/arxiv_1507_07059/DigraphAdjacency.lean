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
# Adjacency and Signless Laplacian Spectral Radius Bounds for Digraphs

This module formalizes Subsections 4.1 and 4.2 of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp
upper and lower bounds for the spectral radius of a nonnegative irreducible matrix and its
applications* (`arXiv:1507.07059v1`), establishing sharp arc-wise upper and lower bounds and
equality characterizations for:

1. The **adjacency spectral radius** $\rho(\overrightarrow{G})$ (`\label{thm42}`, `\label{eq41}`),
   bounded by $\sqrt{m_i^+ m_j^+}$ over arcs $i \to j$, with equality iff $m_i^+$ is constant or
   $\overrightarrow{G}$ is bipartite with constant average out-degree on each part.
2. The **signless Laplacian spectral radius** $q(\overrightarrow{G})$ (`\label{thm44}`,
   `\label{eq42}`, and the subsequent Remark at lines 926–931), bounded by
   $G(i, j) = (d_i^+ + d_j^+ + \sqrt{(d_i^+ - d_j^+)^2 + 4 m_i^+ m_j^+}) / 2$ over arcs $i \to j$,
   with both the sharp constant-$d_i^+ + m_i^+$ characterization and the literal `(i) ∨ (ii)`
   (`l > 0`) bipartite-scaling characterization (where $t_i = d_i^+$ forces $l = 1$).

## Main declarations

- **Subsection 4.1 (`\label{thm42}`)**:
  `Papers.arxiv_1507_07059.DirectedGraph`
  (`min_sqrt_outNeighborAvgDegree_le_adjSpectralRadius`,
  `adjSpectralRadius_le_max_sqrt_outNeighborAvgDegree`,
  `adjSpectralRadius_eq_max_sqrt_outNeighborAvgDegree_iff`,
  `adjSpectralRadius_eq_min_sqrt_outNeighborAvgDegree_iff`).
- **Subsection 4.2 (`\label{thm44}` and Remark lines 926–931)**:
  `Papers.arxiv_1507_07059.DirectedGraph`
  (`min_signlessLapPairBound_le_signlessLapSpectralRadius`,
  `signlessLapSpectralRadius_le_max_signlessLapPairBound`,
  `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff`,
  `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff`,
  `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_or_bipartite`,
  `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff_or_bipartite`).

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Subsections 4.1–4.2):
  - `\label{thm42}` (`\label{eq41}`):
    `Papers.arxiv_1507_07059.DirectedGraph`
    (`min_sqrt_outNeighborAvgDegree_le_adjSpectralRadius`,
    `adjSpectralRadius_le_max_sqrt_outNeighborAvgDegree`,
    `adjSpectralRadius_eq_max_sqrt_outNeighborAvgDegree_iff`,
    `adjSpectralRadius_eq_min_sqrt_outNeighborAvgDegree_iff`).
  - `\label{thm44}` (`\label{eq42}`) and Remark (lines 926–931):
    `Papers.arxiv_1507_07059.DirectedGraph`
    (`min_signlessLapPairBound_le_signlessLapSpectralRadius`,
    `signlessLapSpectralRadius_le_max_signlessLapPairBound`,
    `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff`,
    `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff`,
    `signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_or_bipartite`,
    `signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff_or_bipartite`).
-/

public section

namespace Papers.arxiv_1507_07059.DirectedGraph

open Matrix Digraph
open scoped Matrix

/-! ### Subsection 4.1: Adjacency spectral radius of a digraph (`\label{thm42}`) -/

section AdjacencyBounds

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Lower arc-wise geometric-mean average-out-degree bound on the digraph adjacency spectral radius:
`min_{i → j} √(m_i^+ m_j^+) ≤ ρ(D)`. -/
theorem min_sqrt_outNeighborAvgDegree_le_adjSpectralRadius {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    (arcPairs D).inf' (arcPairs_nonempty hD)
        (fun p ↦ Real.sqrt (outNeighborAvgDegree D p.1 * outNeighborAvgDegree D p.2)) ≤
      adjSpectralRadius D := by
  classical
  have h := min_diagShiftPairBound_le_realSpectralRadius (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero] at h
  rw [adjSpectralRadius_def]
  refine le_trans ?_ h
  rw [Finset.le_inf'_iff]
  intro p hp
  rw [adjMatrix_diagShiftPairBound_zero D p.1 p.2]
  exact Finset.inf'_le
    (f := fun e : V × V ↦ Real.sqrt (outNeighborAvgDegree D e.1 * outNeighborAvgDegree D e.2))
    (by rwa [← adjMatrix_nonzeroEntryPairs])

/-- Upper arc-wise geometric-mean average-out-degree bound on the digraph adjacency spectral radius:
`ρ(D) ≤ max_{i → j} √(m_i^+ m_j^+)`. -/
theorem adjSpectralRadius_le_max_sqrt_outNeighborAvgDegree {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    adjSpectralRadius D ≤
      (arcPairs D).sup' (arcPairs_nonempty hD)
        (fun p ↦ Real.sqrt (outNeighborAvgDegree D p.1 * outNeighborAvgDegree D p.2)) := by
  classical
  have h := realSpectralRadius_le_max_diagShiftPairBound (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero] at h
  rw [adjSpectralRadius_def]
  refine h.trans ?_
  rw [Finset.sup'_le_iff]
  intro p hp
  rw [adjMatrix_diagShiftPairBound_zero D p.1 p.2]
  exact Finset.le_sup'
    (f := fun e : V × V ↦ Real.sqrt (outNeighborAvgDegree D e.1 * outNeighborAvgDegree D e.2))
    (by rwa [← adjMatrix_nonzeroEntryPairs])

private lemma hasBipartiteDiagBalance_zero_iff {D : Digraph V} (hD : D.IsStronglyConnected) :
    (∃ U W : Set V, ∃ l : ℝ, HasBipartiteDiagBalance (D.adjMatrix ℝ) (fun _ ↦ 0) U W l) ↔
      HasBipartiteConstOutNeighborAvgDegree D := by
  have hm_pos : ∀ i : V, 0 < outNeighborAvgDegree D i := fun i ↦ by
    rw [← secondRowSum_div_rowSum_adjMatrix D i]
    exact div_pos (secondRowSum_pos_of_isIrreducible (isIrreducible_adjMatrix hD) i)
      (rowSum_pos_of_isIrreducible (isIrreducible_adjMatrix hD) i)
  constructor
  · rintro ⟨U, W, l, ⟨hU_ne, hW_ne, hdisj, hunion, hsup⟩, hl, m, hU, hW⟩
    refine ⟨U, W, hU_ne, hW_ne, hdisj, hunion, fun u v huv ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_,
      fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    · exact hsup u v (by rw [D.adjMatrix_apply_of_adj huv]; exact one_ne_zero)
    · have h1 := hU u₁ hu₁
      have h2 := hU u₂ hu₂
      simp only [zero_add, mul_div_assoc, secondRowSum_div_rowSum_adjMatrix D] at h1 h2
      exact mul_left_cancel₀ hl.ne' (h1.trans h2.symm)
    · have h1 := hW w₁ hw₁
      have h2 := hW w₂ hw₂
      have hr : ∀ w, secondRowSum (D.adjMatrix ℝ) w / (l * (D.adjMatrix ℝ).rowSum w) =
          outNeighborAvgDegree D w / l := fun w ↦ by
        rw [← secondRowSum_div_rowSum_adjMatrix D w]; ring
      simp only [zero_add, hr] at h1 h2
      exact (div_left_inj₀ hl.ne').mp (h1.trans h2.symm)
  · rintro ⟨U, W, hU_ne, hW_ne, hdisj, hunion, hadj, hU_const, hW_const⟩
    obtain ⟨u₀, hu₀⟩ := hU_ne
    obtain ⟨w₀, hw₀⟩ := hW_ne
    set cU := outNeighborAvgDegree D u₀
    set cW := outNeighborAvgDegree D w₀
    have hcU : 0 < cU := hm_pos u₀
    have hcW : 0 < cW := hm_pos w₀
    let l : ℝ := Real.sqrt (cW / cU)
    have hl : 0 < l := Real.sqrt_pos.mpr (div_pos hcW hcU)
    refine ⟨U, W, l, ⟨⟨u₀, hu₀⟩, ⟨w₀, hw₀⟩, hdisj, hunion, fun i j hij ↦ ?_⟩, hl,
      Real.sqrt (cU * cW), fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · apply hadj
      by_contra hnot
      exact hij (D.adjMatrix_apply_of_not_adj hnot)
    · rw [zero_add, mul_div_assoc, secondRowSum_div_rowSum_adjMatrix D i, hU_const i hi u₀ hu₀]
      change Real.sqrt (cW / cU) * cU = Real.sqrt (cU * cW)
      rw [Real.sqrt_div hcW.le, Real.sqrt_mul hcU.le, div_mul_eq_mul_div,
        div_eq_iff (Real.sqrt_pos.mpr hcU).ne']
      calc Real.sqrt cW * cU
          = Real.sqrt cW * (Real.sqrt cU * Real.sqrt cU) := by rw [Real.mul_self_sqrt hcU.le]
        _ = (Real.sqrt cU * Real.sqrt cW) * Real.sqrt cU := by ring
    · have hr : secondRowSum (D.adjMatrix ℝ) j / (l * (D.adjMatrix ℝ).rowSum j) =
          outNeighborAvgDegree D j / l := by
        rw [← secondRowSum_div_rowSum_adjMatrix D j]; ring
      rw [zero_add, hr, hW_const j hj w₀ hw₀]
      change cW / Real.sqrt (cW / cU) = Real.sqrt (cU * cW)
      rw [Real.sqrt_div hcW.le, Real.sqrt_mul hcU.le, div_div_eq_mul_div,
        div_eq_iff (Real.sqrt_pos.mpr hcW).ne']
      calc cW * Real.sqrt cU
          = (Real.sqrt cW * Real.sqrt cW) * Real.sqrt cU := by rw [Real.mul_self_sqrt hcW.le]
        _ = (Real.sqrt cU * Real.sqrt cW) * Real.sqrt cW := by ring

/-- Equality characterization for the upper arc-wise digraph adjacency spectral bound:
`ρ(D) = max_{i → j} √(m_i^+ m_j^+)` if and only if either `m_i^+` is constant or `D` is bipartite
with constant average out-degree on each part. -/
theorem adjSpectralRadius_eq_max_sqrt_outNeighborAvgDegree_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    adjSpectralRadius D =
        (arcPairs D).sup' (arcPairs_nonempty hD)
          (fun p ↦ Real.sqrt (outNeighborAvgDegree D p.1 * outNeighborAvgDegree D p.2)) ↔
      (∀ i j : V, outNeighborAvgDegree D i = outNeighborAvgDegree D j) ∨
        HasBipartiteConstOutNeighborAvgDegree D := by
  classical
  have h := realSpectralRadius_eq_max_diagShiftPairBound_iff (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero, zero_add, secondRowSum_div_rowSum_adjMatrix D] at h
  rw [adjSpectralRadius_def, hasBipartiteDiagBalance_zero_iff hD] at *
  have hsup :
      (nonzeroEntryPairs (D.adjMatrix ℝ)).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_adjMatrix hD))
          (fun p ↦ diagShiftPairBound (D.adjMatrix ℝ) (fun _ ↦ 0) p.1 p.2) =
        (arcPairs D).sup' (arcPairs_nonempty hD)
          (fun p ↦ Real.sqrt (outNeighborAvgDegree D p.1 * outNeighborAvgDegree D p.2)) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [adjMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ Real.sqrt (outNeighborAvgDegree D e.1 * outNeighborAvgDegree D e.2))
        (by rwa [← adjMatrix_nonzeroEntryPairs])
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [← adjMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.le_sup'
        (f := fun e : V × V ↦ diagShiftPairBound (D.adjMatrix ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [adjMatrix_nonzeroEntryPairs])
  rwa [← hsup]

/-- Equality characterization for the lower arc-wise digraph adjacency spectral bound:
`ρ(D) = min_{i → j} √(m_i^+ m_j^+)` if and only if either `m_i^+` is constant or `D` is bipartite
with constant average out-degree on each part. -/
theorem adjSpectralRadius_eq_min_sqrt_outNeighborAvgDegree_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    adjSpectralRadius D =
        (arcPairs D).inf' (arcPairs_nonempty hD)
          (fun p ↦ Real.sqrt (outNeighborAvgDegree D p.1 * outNeighborAvgDegree D p.2)) ↔
      (∀ i j : V, outNeighborAvgDegree D i = outNeighborAvgDegree D j) ∨
        HasBipartiteConstOutNeighborAvgDegree D := by
  classical
  have h := realSpectralRadius_eq_min_diagShiftPairBound_iff (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop) (t := fun _ ↦ 0) (fun _ ↦ le_rfl)
  simp only [Matrix.diagonal_zero, add_zero, zero_add, secondRowSum_div_rowSum_adjMatrix D] at h
  rw [adjSpectralRadius_def, hasBipartiteDiagBalance_zero_iff hD] at *
  have hinf :
      (nonzeroEntryPairs (D.adjMatrix ℝ)).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_adjMatrix hD))
          (fun p ↦ diagShiftPairBound (D.adjMatrix ℝ) (fun _ ↦ 0) p.1 p.2) =
        (arcPairs D).inf' (arcPairs_nonempty hD)
          (fun p ↦ Real.sqrt (outNeighborAvgDegree D p.1 * outNeighborAvgDegree D p.2)) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [← adjMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ diagShiftPairBound (D.adjMatrix ℝ) (fun _ ↦ 0) e.1 e.2)
        (by rwa [adjMatrix_nonzeroEntryPairs])
    · rw [Finset.le_inf'_iff]
      intro p hp
      rw [adjMatrix_diagShiftPairBound_zero D p.1 p.2]
      exact Finset.inf'_le
        (f := fun e : V × V ↦ Real.sqrt (outNeighborAvgDegree D e.1 * outNeighborAvgDegree D e.2))
        (by rwa [← adjMatrix_nonzeroEntryPairs])
  rwa [← hinf]

end AdjacencyBounds

/-! ### Subsection 4.2: Signless Laplacian spectral radius of a digraph (`\label{thm44}`) -/

section SignlessLaplacianBounds

variable {V : Type*} [Fintype V]

private lemma hasBipartiteDiagBalance_rowSum_adjMatrix_iff (D : Digraph V)
    (U W : Set V) (l : ℝ) :
    HasBipartiteDiagBalance (D.adjMatrix ℝ) (D.adjMatrix ℝ).rowSum U W l ↔
      0 < l ∧ HasBipartiteSupport (D.adjMatrix ℝ) U W ∧
        ∃ m : ℝ,
          (∀ u ∈ U, (D.outDegree u : ℝ) + l * outNeighborAvgDegree D u = m) ∧
          (∀ w ∈ W, (D.outDegree w : ℝ) + outNeighborAvgDegree D w / l = m) := by
  rw [hasBipartiteDiagBalance_def, and_left_comm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun m ↦ ?_
  have hU_eq : ∀ u : V,
      (D.adjMatrix ℝ).rowSum u +
          l * secondRowSum (D.adjMatrix ℝ) u / (D.adjMatrix ℝ).rowSum u =
        (D.outDegree u : ℝ) + l * outNeighborAvgDegree D u := fun u ↦ by
    rw [mul_div_assoc, secondRowSum_div_rowSum_adjMatrix D u, rowSum_adjMatrix D u]
  have hW_eq : ∀ w : V,
      (D.adjMatrix ℝ).rowSum w +
          secondRowSum (D.adjMatrix ℝ) w / (l * (D.adjMatrix ℝ).rowSum w) =
        (D.outDegree w : ℝ) + outNeighborAvgDegree D w / l := fun w ↦ by
    have hdiv : secondRowSum (D.adjMatrix ℝ) w / (l * (D.adjMatrix ℝ).rowSum w) =
        (secondRowSum (D.adjMatrix ℝ) w / (D.adjMatrix ℝ).rowSum w) / l := by ring
    rw [hdiv, secondRowSum_div_rowSum_adjMatrix D w, rowSum_adjMatrix D w]
  simp_rw [hU_eq, hW_eq]

variable [Nontrivial V]

private lemma sup'_signlessLapPairBound_eq {D : Digraph V} (hD : D.IsStronglyConnected) :
    (nonzeroEntryPairs (D.adjMatrix ℝ)).sup'
        (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_adjMatrix hD))
        (fun p ↦ diagShiftPairBound (D.adjMatrix ℝ) (D.adjMatrix ℝ).rowSum p.1 p.2) =
      (arcPairs D).sup' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro p hp
    rw [adjMatrix_diagShiftPairBound_deg D p.1 p.2]
    exact Finset.le_sup' (f := fun e : V × V ↦ signlessLapPairBound D e.1 e.2)
      (by rwa [← adjMatrix_nonzeroEntryPairs])
  · rw [Finset.sup'_le_iff]
    intro p hp
    rw [← adjMatrix_diagShiftPairBound_deg D p.1 p.2]
    exact Finset.le_sup'
      (f := fun e : V × V ↦ diagShiftPairBound (D.adjMatrix ℝ) (D.adjMatrix ℝ).rowSum e.1 e.2)
      (by rwa [adjMatrix_nonzeroEntryPairs])

private lemma inf'_signlessLapPairBound_eq {D : Digraph V} (hD : D.IsStronglyConnected) :
    (nonzeroEntryPairs (D.adjMatrix ℝ)).inf'
        (nonzeroEntryPairs_nonempty_of_isIrreducible (isIrreducible_adjMatrix hD))
        (fun p ↦ diagShiftPairBound (D.adjMatrix ℝ) (D.adjMatrix ℝ).rowSum p.1 p.2) =
      (arcPairs D).inf' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro p hp
    rw [← adjMatrix_diagShiftPairBound_deg D p.1 p.2]
    exact Finset.inf'_le
      (f := fun e : V × V ↦ diagShiftPairBound (D.adjMatrix ℝ) (D.adjMatrix ℝ).rowSum e.1 e.2)
      (by rwa [adjMatrix_nonzeroEntryPairs])
  · rw [Finset.le_inf'_iff]
    intro p hp
    rw [adjMatrix_diagShiftPairBound_deg D p.1 p.2]
    exact Finset.inf'_le (f := fun e : V × V ↦ signlessLapPairBound D e.1 e.2)
      (by rwa [← adjMatrix_nonzeroEntryPairs])

/-- Lower arc-wise bound on the digraph signless Laplacian spectral radius:
`min_{i → j} G(i, j) ≤ q(D)`. -/
theorem min_signlessLapPairBound_le_signlessLapSpectralRadius {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    (arcPairs D).inf' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) ≤
      signlessLapSpectralRadius D := by
  classical
  have h := min_rowSumShiftPairBound_le_realSpectralRadius (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop)
  rwa [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def,
    inf'_signlessLapPairBound_eq hD] at h

/-- Upper arc-wise bound on the digraph signless Laplacian spectral radius:
`q(D) ≤ max_{i → j} G(i, j)`. -/
theorem signlessLapSpectralRadius_le_max_signlessLapPairBound {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    signlessLapSpectralRadius D ≤
      (arcPairs D).sup' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) := by
  classical
  have h := realSpectralRadius_le_max_rowSumShiftPairBound (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop)
  rwa [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def,
    sup'_signlessLapPairBound_eq hD] at h

/-- Disjunctive `(i) ∨ (ii)` (`l > 0`) equality characterization for the upper arc-wise digraph
signless Laplacian spectral bound: `q(D) = max_{i → j} G(i, j)` iff either `d_i^+ + m_i^+` is
constant across all vertices, or `A(D)` has bipartite support `(U, W)` with scaling `l > 0` such
that `d_u^+ + l * m_u^+` on `U` and `d_w^+ + m_w^+ / l` on `W` share a common value. -/
theorem signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_or_bipartite
    {D : Digraph V} (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    signlessLapSpectralRadius D =
        (arcPairs D).sup' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) ↔
      (∀ i j : V, (D.outDegree i : ℝ) + outNeighborAvgDegree D i =
        (D.outDegree j : ℝ) + outNeighborAvgDegree D j) ∨
        ∃ U W : Set V, ∃ l : ℝ, 0 < l ∧ HasBipartiteSupport (D.adjMatrix ℝ) U W ∧
          ∃ m : ℝ,
            (∀ u ∈ U, (D.outDegree u : ℝ) + l * outNeighborAvgDegree D u = m) ∧
            (∀ w ∈ W, (D.outDegree w : ℝ) + outNeighborAvgDegree D w / l = m) := by
  classical
  have h := realSpectralRadius_eq_max_rowSumShiftPairBound_iff_or_bipartite
    (isIrreducible_adjMatrix hD) (adjMatrix_diag_zero hloop)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def,
    sup'_signlessLapPairBound_eq hD] at h
  simp_rw [hasBipartiteDiagBalance_rowSum_adjMatrix_iff D, secondRowSum_div_rowSum_adjMatrix D,
    rowSum_adjMatrix] at h
  exact h

/-- Disjunctive `(i) ∨ (ii)` (`l > 0`) equality characterization for the lower arc-wise digraph
signless Laplacian spectral bound: `q(D) = min_{i → j} G(i, j)` iff either `d_i^+ + m_i^+` is
constant across all vertices, or `A(D)` has bipartite support `(U, W)` with scaling `l > 0` such
that `d_u^+ + l * m_u^+` on `U` and `d_w^+ + m_w^+ / l` on `W` share a common value. -/
theorem signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff_or_bipartite
    {D : Digraph V} (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    signlessLapSpectralRadius D =
        (arcPairs D).inf' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) ↔
      (∀ i j : V, (D.outDegree i : ℝ) + outNeighborAvgDegree D i =
        (D.outDegree j : ℝ) + outNeighborAvgDegree D j) ∨
        ∃ U W : Set V, ∃ l : ℝ, 0 < l ∧ HasBipartiteSupport (D.adjMatrix ℝ) U W ∧
          ∃ m : ℝ,
            (∀ u ∈ U, (D.outDegree u : ℝ) + l * outNeighborAvgDegree D u = m) ∧
            (∀ w ∈ W, (D.outDegree w : ℝ) + outNeighborAvgDegree D w / l = m) := by
  classical
  have h := realSpectralRadius_eq_min_rowSumShiftPairBound_iff_or_bipartite
    (isIrreducible_adjMatrix hD) (adjMatrix_diag_zero hloop)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def,
    inf'_signlessLapPairBound_eq hD] at h
  simp_rw [hasBipartiteDiagBalance_rowSum_adjMatrix_iff D, secondRowSum_div_rowSum_adjMatrix D,
    rowSum_adjMatrix] at h
  exact h

/-- Sharp equality characterization for the upper arc-wise digraph signless Laplacian bound:
`q(D) = max_{i → j} G(i, j)` if and only if `d_i^+ + m_i^+` is constant across all vertices
(since `t_i = d_i^+` forces `l = 1` in any bipartite scaling balance). -/
theorem signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    signlessLapSpectralRadius D =
        (arcPairs D).sup' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) ↔
      ∀ i j : V, (D.outDegree i : ℝ) + outNeighborAvgDegree D i =
        (D.outDegree j : ℝ) + outNeighborAvgDegree D j := by
  classical
  have h := realSpectralRadius_eq_max_rowSumShiftPairBound_iff (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def,
    sup'_signlessLapPairBound_eq hD] at h
  simp_rw [secondRowSum_div_rowSum_adjMatrix D, rowSum_adjMatrix] at h
  exact h

/-- Sharp equality characterization for the lower arc-wise digraph signless Laplacian bound:
`q(D) = min_{i → j} G(i, j)` if and only if `d_i^+ + m_i^+` is constant across all vertices. -/
theorem signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff
    {D : Digraph V} (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) :
    signlessLapSpectralRadius D =
        (arcPairs D).inf' (arcPairs_nonempty hD) (fun p ↦ signlessLapPairBound D p.1 p.2) ↔
      ∀ i j : V, (D.outDegree i : ℝ) + outNeighborAvgDegree D i =
        (D.outDegree j : ℝ) + outNeighborAvgDegree D j := by
  classical
  have h := realSpectralRadius_eq_min_rowSumShiftPairBound_iff (isIrreducible_adjMatrix hD)
    (adjMatrix_diag_zero hloop)
  rw [adjMatrix_add_diagonal_rowSum, ← signlessLapSpectralRadius_def,
    inf'_signlessLapPairBound_eq hD] at h
  simp_rw [secondRowSum_div_rowSum_adjMatrix D, rowSum_adjMatrix] at h
  exact h

end SignlessLaplacianBounds

end Papers.arxiv_1507_07059.DirectedGraph
