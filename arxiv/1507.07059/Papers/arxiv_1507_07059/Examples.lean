module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1507_07059.DigraphAdjacency
public import Papers.arxiv_1507_07059.DigraphDistance
public import Papers.arxiv_1507_07059.GraphDistance
public import Papers.arxiv_1507_07059.GraphSignlessLaplacian

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Concrete Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples

This module constructs genuine, non-degenerate finite matrix, graph, and digraph examples verifying:

1. **Joint intended-domain non-vacuity and sharpness** across Sections 2–4:
   - Bipartite diagonally shifted matrix $B = A(K_{1,2}) + \mathrm{diag}(4, 0, 0)$ on `Fin 3`,
     satisfying every standing hypothesis of Section 2 (`IsIrreducible`, zero diagonal of $A$,
     nonnegative shift $t \ge 0$), where condition (i) fails while condition (ii) holds with unique
     scaling factor $l = \sqrt{6} - 2 \in (0, 1)$ on the fixed bipartition $U = \{0\}$,
     $W = \{1, 2\}$.
   - Star graph $K_{1,2}$ on `Fin 3` (`starFin3`), a connected non-regular semi-regular bipartite
     graph achieving simultaneous upper and lower equality in the signless Laplacian spectral-radius
     bounds with unique scaling parameter $l = 1$.
   - Path graph $P_4$ on `Fin 4` (`pathFin4`), a connected bipartite non-semi-regular graph showing
     that in the open question (`\begin{prob}`, `main.tex` lines 791–794) the partition
     $(U, W)$ must be a bipartition of $G$: on the non-bipartition split $U = \{0, 3\}$,
     $W = \{1, 2\}$, $d_u + l m_u = d_w + m_w / l$ holds for $l = (1 + \sqrt{13}) / 4 > 0$.
   - Directed 3-cycle on `Fin 3` (`cycleFin3`), a strongly connected, loopless, non-symmetric
     digraph achieving equality in all four digraph spectral-radius bounds.
2. **Formal counterexamples for `README.md#formalization-notes`**:
   - `bipartite_shift_counterexample_fixed_partition`
   - `no_rowSum_bipartite_scale_ne_one`
   - `no_graph_signlessLap_bipartite_scale_ne_one`
   - `pathFin4_arbitrary_split_counterexample`

## Main declarations

- `Papers.arxiv_1507_07059.starAdjFin3`,
  `Papers.arxiv_1507_07059.starShiftVecFin3`,
  `Papers.arxiv_1507_07059.bipartite_shift_counterexample_fixed_partition`,
  `Papers.arxiv_1507_07059.no_rowSum_bipartite_scale_ne_one`.
- `Papers.arxiv_1507_07059.starFin3`,
  `Papers.arxiv_1507_07059.connected_starFin3`,
  `Papers.arxiv_1507_07059.isSemiRegularBipartite_and_not_isRegular_starFin3`,
  `Papers.arxiv_1507_07059.no_graph_signlessLap_bipartite_scale_ne_one`,
  `Papers.arxiv_1507_07059.pathFin4`,
  `Papers.arxiv_1507_07059.pathFin4_arbitrary_split_counterexample`.
- `Papers.arxiv_1507_07059.cycleFin3`,
  `Papers.arxiv_1507_07059.isStronglyConnected_cycleFin3`,
  `Papers.arxiv_1507_07059.isLoopless_cycleFin3`,
  `Papers.arxiv_1507_07059.not_isSymmetric_cycleFin3`,
  `Papers.arxiv_1507_07059.cycleFin3_all_equalities_hold`.

## Source correspondence

Supports `README.md#formalization-notes`, the open question (`\begin{prob}`, lines 791–794),
and intended-domain non-vacuity across Sections 2–4 of `main.tex`
(`arXiv:1507.07059v1`).

## Formalization notes

Provides the compiling counterexamples cited in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1507_07059

open Matrix
open scoped Matrix

section MatrixExamples

/-- Adjacency matrix of the star graph `K_{1,2}` on `Fin 3` (center `0`, leaves `1, 2`). -/
def starAdjFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0) then 1 else 0

/-- Diagonal shift vector `t = (4, 0, 0)` on `Fin 3`. -/
def starShiftVecFin3 : Fin 3 → ℝ
  | 0 => 4
  | 1 => 0
  | 2 => 0

/-- `starAdjFin3` has zero diagonal. -/
theorem starAdjFin3_diag_zero (i : Fin 3) : starAdjFin3 i i = 0 := by
  fin_cases i <;> simp [starAdjFin3]

/-- `starShiftVecFin3` is entrywise nonnegative. -/
theorem starShiftVecFin3_nonneg (i : Fin 3) : 0 ≤ starShiftVecFin3 i := by
  fin_cases i <;> norm_num [starShiftVecFin3]

/-- `starAdjFin3` is an irreducible nonnegative matrix. -/
theorem isIrreducible_starAdjFin3 : starAdjFin3.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ starAdjFin3 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [starAdjFin3]
  rw [isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  have h01 : 0 < (starAdjFin3 ^ 1) 0 1 := by simp [starAdjFin3]
  have h02 : 0 < (starAdjFin3 ^ 1) 0 2 := by simp [starAdjFin3]
  have h10 : 0 < (starAdjFin3 ^ 1) 1 0 := by simp [starAdjFin3]
  have h20 : 0 < (starAdjFin3 ^ 1) 2 0 := by simp [starAdjFin3]
  have h2 : ∀ a b : Fin 3, 0 < starAdjFin3 a 0 → 0 < starAdjFin3 0 b →
      0 < (starAdjFin3 ^ 2) a b := fun a b ha hb ↦ by
    rw [sq, Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hnn a k) (hnn k b))
      ⟨0, Finset.mem_univ 0, mul_pos ha hb⟩
  have h00 : 0 < (starAdjFin3 ^ 2) 0 0 := by
    rw [sq, Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hnn 0 k) (hnn k 0))
      ⟨1, Finset.mem_univ 1, by simp [starAdjFin3]⟩
  fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, h00⟩
  · exact ⟨1, by omega, by simpa using h01⟩
  · exact ⟨1, by omega, by simpa using h02⟩
  · exact ⟨1, by omega, by simpa using h10⟩
  · exact ⟨2, by omega, h2 1 1 (by simp [starAdjFin3]) (by simp [starAdjFin3])⟩
  · exact ⟨2, by omega, h2 1 2 (by simp [starAdjFin3]) (by simp [starAdjFin3])⟩
  · exact ⟨1, by omega, by simpa using h20⟩
  · exact ⟨2, by omega, h2 2 1 (by simp [starAdjFin3]) (by simp [starAdjFin3])⟩
  · exact ⟨2, by omega, h2 2 2 (by simp [starAdjFin3]) (by simp [starAdjFin3])⟩

private lemma starAdjFin3_rowSum :
    starAdjFin3.rowSum 0 = 2 ∧ starAdjFin3.rowSum 1 = 1 ∧ starAdjFin3.rowSum 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [rowSum_apply, Fin.sum_univ_three, starAdjFin3, Matrix.of_apply]
      norm_num

private lemma starAdjFin3_secondRowSum :
    secondRowSum starAdjFin3 0 = 2 ∧ secondRowSum starAdjFin3 1 = 2 ∧
      secondRowSum starAdjFin3 2 = 2 := by
  obtain ⟨r0, r1, r2⟩ := starAdjFin3_rowSum
  refine ⟨?_, ?_, ?_⟩
  · simp only [secondRowSum_def, Fin.sum_univ_three, starAdjFin3, Matrix.of_apply]
    have r1' : (Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0) then (1 : ℝ) else 0).rowSum 1 =
        1 := r1
    have r2' : (Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0) then (1 : ℝ) else 0).rowSum 2 =
        1 := r2
    norm_num [r1', r2']
  · simp only [secondRowSum_def, Fin.sum_univ_three, starAdjFin3, Matrix.of_apply]
    have r0' : (Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0) then (1 : ℝ) else 0).rowSum 0 =
        2 := r0
    norm_num [r0']
  · simp only [secondRowSum_def, Fin.sum_univ_three, starAdjFin3, Matrix.of_apply]
    have r0' : (Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0) then (1 : ℝ) else 0).rowSum 0 =
        2 := r0
    norm_num [r0']

/-- **Counterexample to fixed-partition `l > 1` / `l < 1` exclusivity**:
for `A = starAdjFin3` (`K_{1,2}`) and `t = (4, 0, 0)`, `A` is irreducible with zero diagonal and
`t ≥ 0`, `t_i + s_i / r_i` is non-constant, both the lower and upper pairwise equalities hold
simultaneously, and on the fixed block partition `U = {0}`, `W = {1, 2}`, there is a unique `l > 0`
satisfying `HasBipartiteDiagBalance`, namely `l = √6 - 2 < 1` (refuting `l > 1` on `(U, W)` even
though the lower equality holds; symmetrically, on `(W, U)` the unique parameter is
`(√6 + 2) / 2 > 1`, refuting `l < 1` on `(W, U)` even though the upper equality holds). -/
theorem bipartite_shift_counterexample_fixed_partition :
    starAdjFin3.IsIrreducible ∧
      (∀ i, starAdjFin3 i i = 0) ∧
      (∀ i, 0 ≤ starShiftVecFin3 i) ∧
      (¬ ∀ i j : Fin 3,
        starShiftVecFin3 i + secondRowSum starAdjFin3 i / starAdjFin3.rowSum i =
          starShiftVecFin3 j + secondRowSum starAdjFin3 j / starAdjFin3.rowSum j) ∧
      (starAdjFin3 + diagonal starShiftVecFin3).realSpectralRadius =
        (nonzeroEntryPairs starAdjFin3).inf'
          (nonzeroEntryPairs_nonempty_of_isIrreducible isIrreducible_starAdjFin3)
          (fun p ↦ diagShiftPairBound starAdjFin3 starShiftVecFin3 p.1 p.2) ∧
      (starAdjFin3 + diagonal starShiftVecFin3).realSpectralRadius =
        (nonzeroEntryPairs starAdjFin3).sup'
          (nonzeroEntryPairs_nonempty_of_isIrreducible isIrreducible_starAdjFin3)
          (fun p ↦ diagShiftPairBound starAdjFin3 starShiftVecFin3 p.1 p.2) ∧
      HasBipartiteDiagBalance starAdjFin3 starShiftVecFin3 {(0 : Fin 3)} {(1 : Fin 3), 2}
        (Real.sqrt 6 - 2) ∧
      (∀ l : ℝ,
        HasBipartiteDiagBalance starAdjFin3 starShiftVecFin3 {(0 : Fin 3)} {(1 : Fin 3), 2} l →
          l = Real.sqrt 6 - 2 ∧ l < 1) := by
  obtain ⟨r0, r1, r2⟩ := starAdjFin3_rowSum
  obtain ⟨s0, s1, s2⟩ := starAdjFin3_secondRowSum
  have hsqrt6_gt2 : (2 : ℝ) < Real.sqrt 6 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt6_lt3 : Real.sqrt 6 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hl_pos : 0 < Real.sqrt 6 - 2 := by linarith
  have hl_lt1 : Real.sqrt 6 - 2 < 1 := by linarith
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hbal : HasBipartiteDiagBalance starAdjFin3 starShiftVecFin3 {(0 : Fin 3)} {(1 : Fin 3), 2}
      (Real.sqrt 6 - 2) := by
    refine ⟨⟨⟨0, rfl⟩, ⟨1, by simp⟩, ?_, ?_, ?_⟩, hl_pos, Real.sqrt 6 + 2, ?_, ?_⟩
    · simp
    · ext i; fin_cases i <;> simp
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [starAdjFin3] at hij ⊢
    · intro i hi
      rw [Set.mem_singleton_iff.mp hi, r0, s0]
      simp only [starShiftVecFin3]
      ring
    · intro j hj
      rcases hj with rfl | rfl
      · rw [r1, s1]
        simp only [starShiftVecFin3, zero_add]
        rw [div_eq_iff (mul_ne_zero hl_pos.ne' one_ne_zero)]
        nlinarith [hsq6]
      · rw [r2, s2]
        simp only [starShiftVecFin3, zero_add]
        rw [div_eq_iff (mul_ne_zero hl_pos.ne' one_ne_zero)]
        nlinarith [hsq6]
  obtain ⟨⟨hmin, hmax⟩, _⟩ :=
    exists_hasBipartiteDiagBalance_lt_one_and_gt_one isIrreducible_starAdjFin3
      starAdjFin3_diag_zero starShiftVecFin3_nonneg hbal hl_lt1.ne
  refine ⟨isIrreducible_starAdjFin3, starAdjFin3_diag_zero, starShiftVecFin3_nonneg, ?_,
    hmin, hmax, hbal, ?_⟩
  · intro hconst
    have h01 := hconst 0 1
    rw [r0, s0, r1, s1] at h01
    norm_num [starShiftVecFin3] at h01
  · intro l hl_bal
    rcases hl_bal with ⟨_, hl0, m, hU, hW⟩
    have hm0 := hU 0 rfl
    have hm1 := hW 1 (Or.inl rfl)
    rw [r0, s0] at hm0
    rw [r1, s1] at hm1
    simp only [starShiftVecFin3, zero_add] at hm0 hm1
    have heq : 4 + l * 2 / 2 = 2 / (l * 1) := hm0.trans hm1.symm
    have hquad : (l + 2) ^ 2 = 6 := by
      field_simp [hl0.ne'] at heq
      nlinarith
    have hl2 : l + 2 = Real.sqrt 6 := by
      have : Real.sqrt ((l + 2) ^ 2) = Real.sqrt 6 := congrArg Real.sqrt hquad
      rwa [Real.sqrt_sq (by linarith)] at this
    exact ⟨by linarith, by linarith⟩

/-- **Non-existence of `l ≠ 1` for row-sum diagonal shifts**: for every nonnegative irreducible
matrix `A` with zero diagonal on a nonempty finite type, no bipartition `(U, W)` admits `l < 1` or
`1 < l` in `HasBipartiteDiagBalance A A.rowSum U W l`; and on `starAdjFin3` both equalities hold
with unique parameter `l = 1`. -/
theorem no_rowSum_bipartite_scale_ne_one :
    (∀ {V : Type*} [Fintype V] [Nonempty V] {A : Matrix V V ℝ},
      A.IsIrreducible → (∀ i, A i i = 0) → ∀ {U W : Set V} {l : ℝ},
      HasBipartiteDiagBalance A A.rowSum U W l → ¬ (l < 1 ∨ 1 < l)) ∧
    HasBipartiteDiagBalance starAdjFin3 starAdjFin3.rowSum {(0 : Fin 3)} {(1 : Fin 3), 2} 1 := by
  refine ⟨fun {V _ _ A} hA _ {U W l} hbal hne ↦ ?_, ?_⟩
  · have hl1 := eq_one_of_hasBipartiteDiagBalance_rowSum hA hbal
    rcases hne with h | h <;> linarith
  · obtain ⟨r0, r1, r2⟩ := starAdjFin3_rowSum
    obtain ⟨s0, s1, s2⟩ := starAdjFin3_secondRowSum
    refine ⟨⟨⟨0, rfl⟩, ⟨1, by simp⟩, by simp, ?_, ?_⟩, one_pos, 3, ?_, ?_⟩
    · ext i; fin_cases i <;> simp
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [starAdjFin3] at hij ⊢
    · intro i hi; rw [Set.mem_singleton_iff.mp hi, r0, s0]; norm_num
    · intro j hj
      rcases hj with rfl | rfl
      · rw [r1, s1]; norm_num
      · rw [r2, s2]; norm_num

end MatrixExamples

section GraphExamples

open SimpleGraph

/-- The star graph `K_{1,2}` on `Fin 3` with center `0` and leaves `1, 2`. -/
def starFin3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i; fin_cases i <;> simp⟩

/-- Decidability of adjacency in `starFin3`. -/
instance instDecidableRelStarFin3Adj : DecidableRel starFin3.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)))

/-- `starFin3` is connected. -/
theorem connected_starFin3 : starFin3.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by simp [starFin3] : starFin3.Adj 0 1)
  · exact Adj.reachable (by simp [starFin3] : starFin3.Adj 0 2)

/-- `starFin3` is semi-regular bipartite (`d₁ = 2`, `d₂ = 1`) and not regular. -/
theorem isSemiRegularBipartite_and_not_isRegular_starFin3 :
    starFin3.IsSemiRegularBipartite ∧ ¬ starFin3.IsRegular := by
  have hdeg0 : starFin3.degree 0 = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have : starFin3.neighborFinset 0 = {1, 2} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [starFin3]
    rw [this]; simp
  have hdeg1 : starFin3.degree 1 = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have : starFin3.neighborFinset 1 = {0} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [starFin3]
    rw [this]; simp
  have hdeg2 : starFin3.degree 2 = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have : starFin3.neighborFinset 2 = {0} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [starFin3]
    rw [this]; simp
  refine ⟨⟨{0}, {1, 2}, 2, 1, ⟨0, rfl⟩, ⟨1, by simp⟩, by simp, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp
  · intro u v huv; fin_cases u <;> fin_cases v <;> simp [starFin3] at huv ⊢
  · intro u hu; rw [Set.mem_singleton_iff.mp hu]; exact hdeg0
  · intro w hw; rcases hw with rfl | rfl <;> assumption
  · rintro ⟨k, hreg⟩
    have h0 := hreg 0
    have h1 := hreg 1
    omega

/-- **Non-existence of `l ≠ 1` in signless Laplacian bipartite scaling**: for every connected
simple graph `G` on at least two vertices, no bipartition `(U, W)` admits `l < 1` or `1 < l` with
`d_u + l m_u = d_w + m_w / l = m`; while on `starFin3` (`K_{1,2}`), both the lower and upper
signless Laplacian pairwise equalities hold simultaneously with `l = 1`. -/
theorem no_graph_signlessLap_bipartite_scale_ne_one :
    (∀ {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj],
      G.Connected → ∀ {U W : Set V} {l m : ℝ},
      0 < l → U.Nonempty → W.Nonempty → Disjoint U W → U ∪ W = Set.univ →
      (∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) →
      (∀ u ∈ U, (G.degree u : ℝ) + l * G.neighborAvgDegree u = m) →
      (∀ w ∈ W, (G.degree w : ℝ) + G.neighborAvgDegree w / l = m) →
      l = 1) ∧
    (starFin3.signlessLapSpectralRadius =
      (Graph.adjPairs starFin3).inf' (Graph.adjPairs_nonempty connected_starFin3)
        (fun p ↦ Graph.signlessLapPairBound starFin3 p.1 p.2) ∧
    starFin3.signlessLapSpectralRadius =
      (Graph.adjPairs starFin3).sup' (Graph.adjPairs_nonempty connected_starFin3)
        (fun p ↦ Graph.signlessLapPairBound starFin3 p.1 p.2)) := by
  refine ⟨fun {V _ _ G _} hG {U W l m} hl hU_ne hW_ne hdisj hunion hadj hU hW ↦ ?_, ?_⟩
  · have hbal : HasBipartiteDiagBalance (G.adjMatrix ℝ) (G.adjMatrix ℝ).rowSum U W l := by
      refine ⟨⟨hU_ne, hW_ne, hdisj, hunion, fun i j hij ↦ ?_⟩, hl, m, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · apply hadj
        by_contra hnot
        exact hij (by simp [adjMatrix_apply, hnot])
      · rw [mul_div_assoc, Graph.secondRowSum_div_rowSum_adjMatrix hG i, Graph.rowSum_adjMatrix]
        exact hU i hi
      · have hr : secondRowSum (G.adjMatrix ℝ) j / (l * (G.adjMatrix ℝ).rowSum j) =
            G.neighborAvgDegree j / l := by
          rw [← Graph.secondRowSum_div_rowSum_adjMatrix hG j]; ring
        rw [hr, Graph.rowSum_adjMatrix]
        exact hW j hj
    exact eq_one_of_hasBipartiteDiagBalance_rowSum hG.isIrreducible_adjMatrix hbal
  · have hsr := isSemiRegularBipartite_and_not_isRegular_starFin3.1
    exact ⟨(Graph.signlessLapSpectralRadius_eq_min_signlessLapPairBound_iff connected_starFin3).mpr
        (Or.inr hsr),
      (Graph.signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff connected_starFin3).mpr
        (Or.inr hsr)⟩

/-- The 4-vertex path graph `P_4` (`0 - 1 - 2 - 3`) on `Fin 4`. -/
def pathFin4 : SimpleGraph (Fin 4) where
  Adj i j := (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i h; omega⟩

/-- Decidability of adjacency in `pathFin4`. -/
instance instDecidableRelPathFin4Adj : DecidableRel pathFin4.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))

/-- **Necessity of the bipartition hypothesis in the Section 3.2 open question**: `pathFin4` (`P_4`)
is a connected bipartite graph that is not semi-regular bipartite, yet on the non-bipartition split
`U = {0, 3}`, `W = {1, 2}` and `l = (1 + √13) / 4 > 0`, `d_u + l m_u = d_w + m_w / l` holds across
`U` and `W`. -/
theorem pathFin4_arbitrary_split_counterexample :
    pathFin4.Connected ∧ pathFin4.IsBipartite ∧ ¬ pathFin4.IsSemiRegularBipartite ∧
      ∃ U W : Set (Fin 4), ∃ l m : ℝ, 0 < l ∧
        U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
        (∀ u ∈ U, (pathFin4.degree u : ℝ) + l * pathFin4.neighborAvgDegree u = m) ∧
        (∀ w ∈ W, (pathFin4.degree w : ℝ) + pathFin4.neighborAvgDegree w / l = m) := by
  have h01 : pathFin4.Adj 0 1 := Or.inl rfl
  have h12 : pathFin4.Adj 1 2 := Or.inl rfl
  have h23 : pathFin4.Adj 2 3 := Or.inl rfl
  have hconn : pathFin4.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  have hbip : pathFin4.IsBipartite := by
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ (⟨v.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [pathFin4] at huv ⊢
  have hdeg : pathFin4.degree 0 = 1 ∧ pathFin4.degree 1 = 2 ∧
      pathFin4.degree 2 = 2 ∧ pathFin4.degree 3 = 1 := by
    have hn0 : pathFin4.neighborFinset 0 = {1} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    have hn1 : pathFin4.neighborFinset 1 = {0, 2} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    have hn2 : pathFin4.neighborFinset 2 = {1, 3} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    have hn3 : pathFin4.neighborFinset 3 = {2} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← card_neighborFinset_eq_degree]
    · rw [hn0]; simp
    · rw [hn1]; simp
    · rw [hn2]; simp
    · rw [hn3]; simp
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdeg
  have hnotsr : ¬ pathFin4.IsSemiRegularBipartite := by
    rintro ⟨A, B, d₁, d₂, _, _, hdisj, _, hadj, hdegA, hdegB⟩
    rcases hadj 0 1 h01 with ⟨h0A, h1B⟩ | ⟨h0B, h1A⟩
    · have h2A : (2 : Fin 4) ∈ A := by
        rcases hadj 1 2 h12 with ⟨h1A, _⟩ | ⟨_, h2A⟩
        · exact absurd h1A (Set.disjoint_left.mp hdisj.symm h1B)
        · exact h2A
      have e0 := hdegA 0 h0A
      have e2 := hdegA 2 h2A
      omega
    · have h2B : (2 : Fin 4) ∈ B := by
        rcases hadj 1 2 h12 with ⟨_, h2B⟩ | ⟨h1B, _⟩
        · exact h2B
        · exact absurd h1B (Set.disjoint_left.mp hdisj h1A)
      have e0 := hdegB 0 h0B
      have e2 := hdegB 2 h2B
      omega
  have hm0 : pathFin4.neighborAvgDegree 0 = 2 := by
    have hn0 : pathFin4.neighborFinset 0 = {1} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    rw [neighborAvgDegree_def, hn0, hd0, Finset.sum_singleton, hd1]; norm_num
  have hm3 : pathFin4.neighborAvgDegree 3 = 2 := by
    have hn3 : pathFin4.neighborFinset 3 = {2} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    rw [neighborAvgDegree_def, hn3, hd3, Finset.sum_singleton, hd2]; norm_num
  have hm1 : pathFin4.neighborAvgDegree 1 = 3 / 2 := by
    have hn1 : pathFin4.neighborFinset 1 = {0, 2} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    rw [neighborAvgDegree_def, hn1, hd1]
    simp [hd0, hd2]; norm_num
  have hm2 : pathFin4.neighborAvgDegree 2 = 3 / 2 := by
    have hn2 : pathFin4.neighborFinset 2 = {1, 3} := by
      ext j; rw [mem_neighborFinset]; fin_cases j <;> simp [pathFin4]
    rw [neighborAvgDegree_def, hn2, hd2]
    simp [hd1, hd3]; norm_num
  refine ⟨hconn, hbip, hnotsr, {(0 : Fin 4), 3}, {(1 : Fin 4), 2},
    (1 + Real.sqrt 13) / 4, (3 + Real.sqrt 13) / 2, by positivity,
    ⟨0, by simp⟩, ⟨1, by simp⟩, by simp, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · intro u hu
    rcases hu with rfl | rfl
    · rw [hd0, hm0]; norm_num; ring
    · rw [hd3, hm3]; norm_num; ring
  · have hl_pos : 0 < (1 + Real.sqrt 13) / 4 := by positivity
    have hsq13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
    intro w hw
    rcases hw with rfl | rfl
    · rw [hd1, hm1]; norm_num
      field_simp [hl_pos.ne']
      nlinarith [hsq13]
    · rw [hd2, hm2]; norm_num
      field_simp [hl_pos.ne']
      nlinarith [hsq13]

end GraphExamples

section DigraphExamples

open Digraph

/-- The directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3` (a genuinely asymmetric, loopless, strongly
connected digraph). -/
def cycleFin3 : Digraph (Fin 3) where
  Adj i j := j = i + 1

/-- Decidability of adjacency in `cycleFin3`. -/
local instance instDecidableRelCycleFin3Adj : DecidableRel cycleFin3.Adj := fun i j ↦
  inferInstanceAs (Decidable (j = i + 1))

/-- `cycleFin3` is loopless. -/
theorem isLoopless_cycleFin3 : cycleFin3.IsLoopless := by
  intro i
  fin_cases i <;> decide

/-- `cycleFin3` is not symmetric (`0 → 1` holds, `1 → 0` does not). -/
theorem not_isSymmetric_cycleFin3 : ¬ cycleFin3.IsSymmetric := by
  intro hsymm
  have h01 : cycleFin3.Adj 0 1 := by decide
  have h10 : cycleFin3.Adj 1 0 := hsymm h01
  revert h10; decide

/-- `cycleFin3` is strongly connected. -/
theorem isStronglyConnected_cycleFin3 : cycleFin3.IsStronglyConnected := by
  intro i j
  have h01 : cycleFin3.Adj 0 1 := by decide
  have h12 : cycleFin3.Adj 1 2 := by decide
  have h20 : cycleFin3.Adj 2 0 := by decide
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact .refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact .refl

/-- Joint intended-domain non-vacuity witness for strongly connected asymmetric digraphs:
`cycleFin3` is a strongly connected, loopless, non-symmetric digraph on `Fin 3` achieving equality
in the adjacency, signless Laplacian, distance, and distance signless Laplacian spectral-radius
bounds via vertex-transitive regularity. -/
theorem cycleFin3_all_equalities_hold :
    cycleFin3.IsStronglyConnected ∧ cycleFin3.IsLoopless ∧ ¬ cycleFin3.IsSymmetric ∧
      DirectedGraph.adjSpectralRadius cycleFin3 =
        (DirectedGraph.arcPairs cycleFin3).sup'
          (DirectedGraph.arcPairs_nonempty isStronglyConnected_cycleFin3)
          (fun p ↦ Real.sqrt (DirectedGraph.outNeighborAvgDegree cycleFin3 p.1 *
            DirectedGraph.outNeighborAvgDegree cycleFin3 p.2)) ∧
      DirectedGraph.signlessLapSpectralRadius cycleFin3 =
        (DirectedGraph.arcPairs cycleFin3).sup'
          (DirectedGraph.arcPairs_nonempty isStronglyConnected_cycleFin3)
          (fun p ↦ DirectedGraph.signlessLapPairBound cycleFin3 p.1 p.2) ∧
      DirectedGraph.distSpectralRadius cycleFin3 =
        (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty
          (fun p ↦ DirectedGraph.distPairBound cycleFin3 p.1 p.2) ∧
      DirectedGraph.distSignlessLapSpectralRadius cycleFin3 =
        (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty
          (fun p ↦ DirectedGraph.distSignlessLapPairBound cycleFin3 p.1 p.2) := by
  let rot : cycleFin3.Iso cycleFin3 := {
    toEquiv := Equiv.addRight (1 : Fin 3)
    map_rel_iff' := by
      intro a b
      change (b + 1 = (a + 1) + 1) ↔ (b = a + 1)
      omega
  }
  have hout : ∀ i : Fin 3, cycleFin3.outDegree i = 1 := by
    intro i
    rw [Digraph.outDegree_eq_card_filter]
    fin_cases i <;> decide
  have hm : ∀ i : Fin 3, DirectedGraph.outNeighborAvgDegree cycleFin3 i = 1 := by
    intro i
    rw [DirectedGraph.outNeighborAvgDegree_def, hout i]
    have hsum : ∑ j : Fin 3, (if cycleFin3.Adj i j then (cycleFin3.outDegree j : ℝ) else 0) =
        ∑ j : Fin 3, (if cycleFin3.Adj i j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hout j]; simp
    rw [hsum]
    fin_cases i <;> simp [Fin.sum_univ_three, cycleFin3]
  have htr_rot : ∀ i : Fin 3,
      DirectedGraph.transmission cycleFin3 (rot i) = DirectedGraph.transmission cycleFin3 i := by
    intro i
    rw [DirectedGraph.transmission_def, DirectedGraph.transmission_def]
    exact (Fintype.sum_equiv rot.toEquiv
      (fun j ↦ cycleFin3.dist i j) (fun j ↦ cycleFin3.dist (rot i) j)
      fun j ↦ (rot.dist_eq i j).symm).symm
  have htr_const : ∀ i j : Fin 3,
      DirectedGraph.transmission cycleFin3 i = DirectedGraph.transmission cycleFin3 j := by
    have h01 : DirectedGraph.transmission cycleFin3 1 =
      DirectedGraph.transmission cycleFin3 0 := htr_rot 0
    have h12 : DirectedGraph.transmission cycleFin3 2 =
      DirectedGraph.transmission cycleFin3 1 := htr_rot 1
    intro i j; fin_cases i <;> fin_cases j <;> simp [h01, h12]
  have hsec_const : ∀ i j : Fin 3,
      DirectedGraph.secondDistOutDegree cycleFin3 i =
        DirectedGraph.secondDistOutDegree cycleFin3 j := by
    have hsec : ∀ i : Fin 3,
        DirectedGraph.secondDistOutDegree cycleFin3 i =
          DirectedGraph.transmission cycleFin3 i * DirectedGraph.transmission cycleFin3 0 := by
      intro i
      rw [DirectedGraph.secondDistOutDegree_def, DirectedGraph.transmission_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [htr_const j 0]
    intro i j
    rw [hsec i, hsec j, htr_const i j]
  refine ⟨isStronglyConnected_cycleFin3, isLoopless_cycleFin3, not_isSymmetric_cycleFin3,
    ?_, ?_, ?_, ?_⟩
  · exact (DirectedGraph.adjSpectralRadius_eq_max_sqrt_outNeighborAvgDegree_iff
      isStronglyConnected_cycleFin3 isLoopless_cycleFin3).mpr (Or.inl fun i j ↦ by rw [hm i, hm j])
  · exact (DirectedGraph.signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff
      isStronglyConnected_cycleFin3 isLoopless_cycleFin3).mpr
      fun i j ↦ by rw [hout i, hout j, hm i, hm j]
  · exact (DirectedGraph.distSpectralRadius_eq_max_all_distPairBound_iff
      isStronglyConnected_cycleFin3).mpr fun i j ↦ by rw [hsec_const i j, htr_const i j]
  · exact (DirectedGraph.distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff
      isStronglyConnected_cycleFin3).mpr fun i j ↦ by rw [htr_const i j, hsec_const i j]

end DigraphExamples

end Papers.arxiv_1507_07059
