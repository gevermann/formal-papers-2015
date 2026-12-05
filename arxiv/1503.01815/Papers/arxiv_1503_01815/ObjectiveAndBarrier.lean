module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Walter Murray, "Finding
   a Hamiltonian cycle by finding the global minimizer of a linearly constrained problem",
   arXiv:1503.01815, https://arxiv.org/abs/1503.01815. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1503_01815.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Determinant Objectives, Cycle Evaluation, and Barrier Minimization

This module formalizes the mathematical results of Sections 1, 2, and 4 of Haythorpe and Murray
(`arXiv:1503.01815v2`):

* **Objective equivalence on doubly stochastic matrices**
  (`dipa_algorithm_revised_final.tex:211, 231`):
  For every matrix `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` with zero row and column sums,
  `det(A + c e eᵀ) = (m + 1)^2 * c * det(M)` where `M` is the leading `m × m` principal
  submatrix of `A`. In particular, `rankOneShiftDetObj P = (m + 1) * leadingMinorObj P` for
  every `P ∈ doublyStochastic ℝ (Fin (m + 1))`, whereas strictly positive column-stochastic,
  row-stochastic, and graph-supported stochastic matrices need not satisfy this identity.
* **Reverse-cycle symmetry** (`dipa_algorithm_revised_final.tex:235`): transposition and dart
  reversal `d ↦ d.symm` preserve both `rankOneShiftDetObj` and `leadingMinorObj`, and averaging an
  interior doubly stochastic point with its reverse yields a twin-symmetric feasible point.
* **Hamiltonian cycle evaluation** (`dipa_algorithm_revised_final.tex:200-215`): every full-cycle
  permutation matrix `σ.permMatrix ℝ` satisfies `leadingMinorObj (σ.permMatrix ℝ) = -1` and
  `rankOneShiftDetObj (σ.permMatrix ℝ) = -(m + 1)`. Every `SimpleGraph.Walk.IsHamiltonianCycle`
  induces such a binary `doublyStochasticFeasible` dart vector realizing these values.
* **Implicit upper bounds, neutral barriers, and descent directions**
  (`dipa_algorithm_revised_final.tex:436-515`): nonnegative stochastic feasibility implies
  `x d ≤ 1`; the one-sided and two-sided logarithmic barriers are uniquely minimized on probability
  simplices at the uniform point `1 / d` (giving `1 / k` on `k`-regular graphs and `1 / 3` on
  cubic graphs); and solving `Rᵀ R p_z = -Zᵀ g` with `A Z = 0` yields a feasible sufficient descent
  direction `p = Z p_z`, while negative-curvature null-space directions satisfy the Rayleigh bound
  and sign-choice condition.

## Main declarations

* `Papers.«arxiv-1503.01815».det_one_sub_add_const_of_row_col_sum`
* `Papers.«arxiv-1503.01815».rankOneShiftDetObj_eq_card_mul_leadingMinorObj_of_mem_doublyStochastic`
* `Papers.«arxiv-1503.01815».not_rankOneShiftDetObj_eq_card_mul_leadingMinorObj_colStochastic`
* `Papers.«arxiv-1503.01815».rankOneShiftDetObj_transpose`,
  `Papers.«arxiv-1503.01815».leadingMinorObj_transpose`
* `Papers.«arxiv-1503.01815».det_submatrix_one_sub_permMatrix_of_transitive`,
  `Papers.«arxiv-1503.01815».exists_doublyStochasticFeasible_hamiltonianCycle_eval`
* `Papers.«arxiv-1503.01815».le_one_of_stochasticFeasible`,
  `Papers.«arxiv-1503.01815».le_one_of_doublyStochasticFeasible`
* `Papers.«arxiv-1503.01815».neg_sum_log_ge_of_sum_eq_one`,
  `Papers.«arxiv-1503.01815».barrier_two_sided_min_uniform`
* `Papers.«arxiv-1503.01815».sufficient_descent_of_posDef_cholesky`
* `Papers.«arxiv-1503.01815».negative_curvature_direction_bound`,
  `Papers.«arxiv-1503.01815».negative_curvature_direction_bound_of_orthonormal`,
  `Papers.«arxiv-1503.01815».negative_curvature_direction_bound_metric`,
  `Papers.«arxiv-1503.01815».negative_curvature_direction_bound_of_rayleigh_le`,
  `Papers.«arxiv-1503.01815».counterexample_negative_curvature_direction_bound`

## Source correspondence

* Section 1 (`dipa_algorithm_revised_final.tex:197-240`, `eqn-det` at `205`,
  `eq-DS1`–`eq-DS3` at `227-229`)
* Section 2 (`dipa_algorithm_revised_final.tex:242-253`)
* Section 4 (`dipa_algorithm_revised_final.tex:430-520`, `eq-problem`)

## Formalization notes

Section 4.1 (`dipa_algorithm_revised_final.tex:495, 502-506`) forms the modified Cholesky
factorization of `Z^T H Z + δ I` (`0 < δ` in the indefinite regime) and states
`d^T H d ≤ -δ d^T d` (`505`) for `d = Z d_z` when `d_z^T (Z^T H Z + δ I) d_z ≤ 0`. This bound
holds literally for orthonormal `Z` (`Zᵀ * Z = 1`) and in the `Zᵀ * Z`-metric, whereas for
general non-orthonormal `Z` (`d_z ⬝ᵥ d_z < d ⬝ᵥ d`) only `d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d_z ⬝ᵥ d_z)`
(or `(-δ / C) * (d ⬝ᵥ d)` under `Zᵀ * Z ≤ C • 1` with `0 ≤ δ`) holds; see
`counterexample_negative_curvature_direction_bound` and the adjusted bounds below. (Also
`dipa_algorithm_revised_final.tex:462` omits outer parentheses in the two-sided barrier display.)
-/

public section

namespace Papers.arxiv_1503_01815

open Matrix SimpleGraph Finset

section ObjectiveEquivalence

/-- Determinant identity for rank-one constant perturbations of matrices with zero row and
column sums: adding `c` to every entry scales the leading principal minor by `(m + 1)^2 * c`. -/
theorem det_one_sub_add_const_of_row_col_sum {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hcol : ∀ j, ∑ i, A i j = 0) (hrow : ∀ i, ∑ j, A i j = 0) (c : ℝ) :
    (A + c • Matrix.of fun _ _ ↦ (1 : ℝ)).det =
      ((m + 1 : ℕ) : ℝ) ^ 2 * c * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  let B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A + c • Matrix.of fun _ _ ↦ (1 : ℝ)
  let B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    B₀.updateRow (Fin.last m) (∑ k : Fin (m + 1), fun j ↦ B₀ k j)
  let B₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = Fin.last m then B₁ (Fin.last m) j else A i j
  let B₃ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    B₂.updateCol (Fin.last m) (fun k ↦ ∑ j, (1 : ℝ) • B₂ k j)
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hB₀₁ : B₀.det = B₁.det := by
    have hsum_eq : (∑ k : Fin (m + 1), fun j ↦ B₀ k j) = ∑ k : Fin (m + 1), (1 : ℝ) • B₀ k := by
      ext j
      simpa using (Finset.sum_apply j Finset.univ (fun k ↦ (B₀ k : Fin (m + 1) → ℝ))).symm
    simpa [B₁, hsum_eq] using (Matrix.det_updateRow_sum B₀ (Fin.last m) 1).symm
  have hB₁_last : ∀ j, B₁ (Fin.last m) j = ((m + 1 : ℕ) : ℝ) * c := fun j ↦ by
    dsimp only [B₁]
    rw [Matrix.updateRow_self, Finset.sum_apply]
    simp [B₀, Finset.sum_add_distrib, hcol j]
  have hB₁₂ : B₁.det = B₂.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i ↦ if i = Fin.last m then 0 else ((m + 1 : ℕ) : ℝ)⁻¹) (Fin.last m) (by simp)
      fun i j ↦ ?_
    by_cases hi : i = Fin.last m
    · simp [B₂, hi]
    · have h1 : B₁ i j = A i j + c := by simp [B₁, B₀, hi]
      have h2 : B₂ i j = A i j := by simp [B₂, hi]
      have h3 : B₂ (Fin.last m) j = ((m + 1 : ℕ) : ℝ) * c := by simp [B₂, hB₁_last j]
      rw [h1, h2, h3]
      simp only [hi, ↓reduceIte]
      field_simp
  have hB₂₃ : B₂.det = B₃.det := by
    simpa [B₃] using (Matrix.det_updateCol_sum B₂ (Fin.last m) 1).symm
  have hB₃_col_ne : ∀ i, i ≠ Fin.last m → B₃ i (Fin.last m) = 0 := fun i hi ↦ by
    simp [B₃, B₂, hi, hrow i]
  have hB₃_last : B₃ (Fin.last m) (Fin.last m) = ((m + 1 : ℕ) : ℝ) ^ 2 * c := by
    simp [B₃, B₂, hB₁_last]
    ring
  have hB₃_sub :
      B₃.submatrix Fin.castSucc Fin.castSucc = A.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    simp [B₃, B₂, (Fin.castSucc_lt_last j).ne, (Fin.castSucc_lt_last i).ne]
  have hdet3 : B₃.det =
      ((m + 1 : ℕ) : ℝ) ^ 2 * c * (B₃.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_column B₃ (Fin.last m), Finset.sum_eq_single (Fin.last m)]
    · rw [Fin.succAbove_last]
      simp [← two_mul, pow_mul, hB₃_last]
    · intro i _ hi
      simp [hB₃_col_ne i hi]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  calc
    (A + c • Matrix.of fun _ _ ↦ (1 : ℝ)).det = B₀.det := rfl
    _ = B₃.det := by rw [hB₀₁, hB₁₂, hB₂₃]
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * c * (A.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [hdet3, hB₃_sub]

/-- On doubly stochastic matrices of size `m + 1`, the rank-one-shifted determinant objective is
exactly `(m + 1)` times the leading principal minor objective. -/
theorem rankOneShiftDetObj_eq_card_mul_leadingMinorObj_of_mem_doublyStochastic {m : ℕ}
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin (m + 1))) :
    rankOneShiftDetObj P = ((m + 1 : ℕ) : ℝ) * leadingMinorObj P := by
  obtain ⟨hSc, hSr⟩ := one_sub_isPropertySc_and_isPropertySr_of_mem_doublyStochastic hP
  rw [← neg_inj, neg_rankOneShiftDetObj, ← mul_neg, neg_leadingMinorObj]
  have hdet := det_one_sub_add_const_of_row_col_sum (1 - P) hSc.sum_col hSr.sum_row
    (1 / ((m + 1 : ℕ) : ℝ))
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hdet]
  field_simp

/-- On doubly stochastic graph-supported vectors `x ∈ doublyStochasticFeasible G`, the two
determinant objectives agree up to the factor `m + 1`. -/
theorem rankOneShiftDetObj_dartMatrix_eq_card_mul_leadingMinorObj {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} {x : G.Dart → ℝ} (hx : x ∈ doublyStochasticFeasible G) :
    rankOneShiftDetObj (dartMatrix G x) =
      ((m + 1 : ℕ) : ℝ) * leadingMinorObj (dartMatrix G x) := by
  rw [mem_doublyStochasticFeasible_iff_doublyStochastic] at hx
  exact rankOneShiftDetObj_eq_card_mul_leadingMinorObj_of_mem_doublyStochastic hx.2

/-- A strictly positive column-stochastic `2 × 2` matrix need not satisfy the factor-`N`
objective identity with the leading principal minor. -/
theorem not_rankOneShiftDetObj_eq_card_mul_leadingMinorObj_colStochastic :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < P i j) ∧
      P ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      rankOneShiftDetObj P ≠ ((2 : ℕ) : ℝ) * leadingMinorObj P := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 4; 1 / 2, 3 / 4]
  refine ⟨P, fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [P]
  · rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases j <;> simp [Fin.sum_univ_two, P] <;> norm_num
  · have hshift :
        (1 - P + (1 / ((2 : ℕ) : ℝ)) • (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))).det = 3 / 4 := by
      have hmat :
          1 - P + (1 / ((2 : ℕ) : ℝ)) • (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) =
            !![(1 : ℝ), 1 / 4; 0, 3 / 4] := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [P]
      rw [hmat, Matrix.det_fin_two_of]
      norm_num
    have hminor : ((1 - P).submatrix Fin.castSucc Fin.castSucc).det = 1 / 2 := by
      rw [Matrix.det_fin_one]
      norm_num [P]
    rw [ne_eq, ← neg_inj, neg_rankOneShiftDetObj, ← mul_neg, neg_leadingMinorObj, hshift, hminor]
    norm_num

/-- A strictly positive row-stochastic `2 × 2` matrix need not satisfy the factor-`N`
objective identity with the leading principal minor. -/
theorem not_rankOneShiftDetObj_eq_card_mul_leadingMinorObj_rowStochastic :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < P i j) ∧
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      rankOneShiftDetObj P ≠ ((2 : ℕ) : ℝ) * leadingMinorObj P := by
  obtain ⟨P, hpos, hcol, hne⟩ := not_rankOneShiftDetObj_eq_card_mul_leadingMinorObj_colStochastic
  refine ⟨Pᵀ, fun i j ↦ hpos j i,
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hcol, ?_⟩
  have h1 : rankOneShiftDetObj Pᵀ = rankOneShiftDetObj P := by
    rw [← neg_inj, neg_rankOneShiftDetObj, neg_rankOneShiftDetObj]
    have htr : (1 - Pᵀ + (1 / ((2 : ℕ) : ℝ)) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) =
        (1 - P + (1 / ((2 : ℕ) : ℝ)) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))ᵀ := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [htr, Matrix.det_transpose]
  have h2 : leadingMinorObj Pᵀ = leadingMinorObj P := by
    rw [← neg_inj, neg_leadingMinorObj, neg_leadingMinorObj]
    have htr : (1 - Pᵀ).submatrix Fin.castSucc Fin.castSucc =
        ((1 - P).submatrix Fin.castSucc Fin.castSucc)ᵀ := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [htr, Matrix.det_transpose]
  rwa [h1, h2]

/-- Even for a strictly positive graph-supported stochastic vector `x ∈ stochasticFeasible G` on
`K₃`, `rankOneShiftDetObj (dartMatrix G x)` can differ from
`N * leadingMinorObj (dartMatrix G x)`. -/
theorem not_rankOneShiftDetObj_eq_card_mul_leadingMinorObj_stochasticFeasible :
    ∃ x : (completeGraph (Fin 3)).Dart → ℝ, (∀ d, 0 < x d) ∧
      x ∈ stochasticFeasible (completeGraph (Fin 3)) ∧
      rankOneShiftDetObj (dartMatrix (completeGraph (Fin 3)) x) ≠
        ((3 : ℕ) : ℝ) * leadingMinorObj (dartMatrix (completeGraph (Fin 3)) x) := by
  let x : (completeGraph (Fin 3)).Dart → ℝ := fun d ↦
    if d.fst = 0 then 1 / 2
    else if d.fst = 1 then (if d.snd = 0 then 1 / 3 else 2 / 3)
    else (if d.snd = 0 then 2 / 3 else 1 / 3)
  let P : Matrix (Fin 3) (Fin 3) ℝ := dartMatrix (completeGraph (Fin 3)) x
  have hP_eq : P = !![(0 : ℝ), 1 / 2, 1 / 2; 1 / 3, 0, 2 / 3; 2 / 3, 1 / 3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, x]
  refine ⟨x, fun d ↦ ?_, ?_, ?_⟩
  · dsimp only [x]
    split_ifs <;> norm_num
  · rw [mem_stochasticFeasible_iff_rowStochastic]
    refine ⟨fun d ↦ ?_, ?_⟩
    · dsimp only [x]
      split_ifs <;> norm_num
    · rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · change 0 ≤ P i j
        rw [hP_eq]
        fin_cases i <;> fin_cases j <;> norm_num
      · change ∑ j, P i j = 1
        rw [hP_eq]
        fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  · change rankOneShiftDetObj P ≠ ((3 : ℕ) : ℝ) * leadingMinorObj P
    have hshift :
        (1 - P + (1 / ((3 : ℕ) : ℝ)) • (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ))).det = 41 / 18 := by
      have hmat :
          1 - P + (1 / ((3 : ℕ) : ℝ)) • (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) =
            !![(4 / 3 : ℝ), -1 / 6, -1 / 6; 0, 4 / 3, -1 / 3; -1 / 3, 0, 4 / 3] := by
        rw [hP_eq]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num
      rw [hmat, Matrix.det_fin_three]
      norm_num
    have hminor : ((1 - P).submatrix Fin.castSucc Fin.castSucc).det = 5 / 6 := by
      have hsub : (1 - P).submatrix Fin.castSucc Fin.castSucc =
          !![(1 : ℝ), -1 / 2; -1 / 3, 1] := by
        rw [hP_eq]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num
      rw [hsub, Matrix.det_fin_two_of]
      norm_num
    rw [ne_eq, ← neg_inj, neg_rankOneShiftDetObj, ← mul_neg, neg_leadingMinorObj, hshift, hminor]
    norm_num

end ObjectiveEquivalence

section TransposeSymmetry

/-- Transposing a matrix preserves `rankOneShiftDetObj`. -/
@[simp]
theorem rankOneShiftDetObj_transpose {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    rankOneShiftDetObj Pᵀ = rankOneShiftDetObj P := by
  rw [← neg_inj, neg_rankOneShiftDetObj, neg_rankOneShiftDetObj]
  have htr : (1 - Pᵀ + (1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) =
      (1 - P + (1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ))ᵀ := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [htr, Matrix.det_transpose]

/-- Transposing a matrix preserves `leadingMinorObj`. -/
@[simp]
theorem leadingMinorObj_transpose {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    leadingMinorObj Pᵀ = leadingMinorObj P := by
  rw [← neg_inj, neg_leadingMinorObj, neg_leadingMinorObj]
  have htr : (1 - Pᵀ).submatrix Fin.castSucc Fin.castSucc =
      ((1 - P).submatrix Fin.castSucc Fin.castSucc)ᵀ := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [htr, Matrix.det_transpose]

/-- Reversing all directed arcs preserves `rankOneShiftDetObj`. -/
theorem rankOneShiftDetObj_dartMatrix_symm {n : ℕ} (G : SimpleGraph (Fin n)) (x : G.Dart → ℝ) :
    rankOneShiftDetObj (dartMatrix G (fun d ↦ x d.symm)) =
      rankOneShiftDetObj (dartMatrix G x) := by
  rw [← dartMatrix_transpose, rankOneShiftDetObj_transpose]

/-- Reversing all directed arcs preserves `leadingMinorObj`. -/
theorem leadingMinorObj_dartMatrix_symm {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (x : G.Dart → ℝ) :
    leadingMinorObj (dartMatrix G (fun d ↦ x d.symm)) =
      leadingMinorObj (dartMatrix G x) := by
  rw [← dartMatrix_transpose, leadingMinorObj_transpose]

/-- Symmetrizing any doubly stochastic dart vector across twin arcs `(d, d.symm)` preserves
doubly stochastic feasibility and equates twin entries. -/
theorem midpoint_symm_mem_doublyStochasticFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : G.Dart → ℝ} (hx : x ∈ doublyStochasticFeasible G) :
    (fun d : G.Dart ↦ (x d + x d.symm) / 2) ∈ doublyStochasticFeasible G ∧
      ∀ d : G.Dart, (x d.symm + x d.symm.symm) / 2 = (x d + x d.symm) / 2 := by
  classical
  have hsymm : (fun d : G.Dart ↦ x d.symm) ∈ doublyStochasticFeasible G :=
    symm_mem_doublyStochasticFeasible_iff.mpr hx
  rw [mem_doublyStochasticFeasible_iff] at hx hsymm ⊢
  refine ⟨⟨fun d ↦ by linarith [hx.1 d, hsymm.1 d], fun i ↦ ?_, fun j ↦ ?_⟩, fun d ↦ ?_⟩
  · simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hx.2.1 i, hsymm.2.1 i]
    norm_num
  · simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hx.2.2 j, hsymm.2.2 j]
    norm_num
  · simp [add_comm]

end TransposeSymmetry

section HamiltonianCycleEvaluation

/-- Indicator dart vector associated with a vertex permutation `σ`: assigns `1` to each arc
`(i, σ i)` and `0` to all other arcs. -/
def permDartIndicator {V : Type*} [DecidableEq V] (G : SimpleGraph V) (σ : Equiv.Perm V)
    (d : G.Dart) : ℝ :=
  if d.snd = σ d.fst then 1 else 0

/-- Evaluation of `permDartIndicator` at a dart `d`. -/
theorem permDartIndicator_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) (σ : Equiv.Perm V)
    (d : G.Dart) : permDartIndicator G σ d = if d.snd = σ d.fst then 1 else 0 := by
  rfl

/-- If every step `i ↦ σ i` is an edge of `G`, the graph transition matrix of `permDartIndicator`
equals the permutation matrix `σ.permMatrix ℝ`. -/
theorem dartMatrix_permDartIndicator {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {σ : Equiv.Perm V} (hσ : ∀ i : V, G.Adj i (σ i)) :
    dartMatrix G (permDartIndicator G σ) = σ.permMatrix ℝ := by
  ext i j
  by_cases hij : G.Adj i j
  · simp [hij, permDartIndicator_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  · have hne : σ i ≠ j := fun heq ↦ hij (heq ▸ hσ i)
    simp [hij, hne, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- If every step `i ↦ σ i` is an edge of `G`, then `permDartIndicator G σ` is doubly stochastic
feasible. -/
theorem permDartIndicator_mem_doublyStochasticFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} (hσ : ∀ i : V, G.Adj i (σ i)) :
    permDartIndicator G σ ∈ doublyStochasticFeasible G := by
  rw [mem_doublyStochasticFeasible_iff_doublyStochastic, dartMatrix_permDartIndicator hσ]
  refine ⟨fun d ↦ ?_, permMatrix_mem_doublyStochastic⟩
  rw [permDartIndicator_apply]
  split_ifs <;> norm_num

/-- A single cycle permutation with full support acts transitively on a finite type. -/
theorem forall_exists_pow_eq_of_isCycle_of_support_eq_univ {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hcyc : σ.IsCycle) (hsupp : σ.support = Finset.univ) (i j : α) :
    ∃ k : ℕ, (σ ^ k) i = j := by
  have hi : σ i ≠ i := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ i)
  have hj : σ j ≠ j := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ j)
  exact hcyc.exists_pow_eq hi hj

/-- For any transitive permutation `σ` of `Fin (m + 1)`, the leading `m × m` principal minor of
`1 - σ.permMatrix ℝ` equals `1`. -/
theorem det_submatrix_one_sub_permMatrix_of_transitive {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 1))} (hσ : ∀ i j : Fin (m + 1), ∃ k : ℕ, (σ ^ k) i = j) :
    ((1 - σ.permMatrix ℝ).submatrix Fin.castSucc Fin.castSucc).det = 1 := by
  let f₀ : Fin (m + 1) → Fin (m + 1) := fun k ↦ (σ ^ k.1) (Fin.last m)
  have hpow_add : ∀ a b : ℕ, (σ ^ (a + b)) (Fin.last m) = (σ ^ a) ((σ ^ b) (Fin.last m)) :=
    fun a b ↦ by rw [pow_add, Equiv.Perm.coe_mul, Function.comp_apply]
  have hlt_false : ∀ {k₁ k₂ : Fin (m + 1)}, k₁ < k₂ → f₀ k₁ = f₀ k₂ → False := by
    intro k₁ k₂ hlt hkk
    let d : ℕ := k₂.1 - k₁.1
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hfixed : (σ ^ d) (Fin.last m) = Fin.last m := by
      apply (σ ^ k₁.1).injective
      rw [← hpow_add, show k₁.1 + d = k₂.1 by lia]
      exact hkk.symm
    have hdiv : ∀ q : ℕ, (σ ^ (d * q)) (Fin.last m) = Fin.last m := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm (d * q) d, hpow_add, ih, hfixed]
    have hpow_mod : ∀ k : ℕ, (σ ^ k) (Fin.last m) = (σ ^ (k % d)) (Fin.last m) := fun k ↦ by
      calc (σ ^ k) (Fin.last m) = (σ ^ (k % d + d * (k / d))) (Fin.last m) := by
            rw [add_comm (k % d) (d * (k / d)), Nat.div_add_mod]
        _ = (σ ^ (k % d)) ((σ ^ (d * (k / d))) (Fin.last m)) := hpow_add _ _
        _ = (σ ^ (k % d)) (Fin.last m) := by rw [hdiv]
    have huniv_sub : Finset.univ ⊆ (Finset.range d).image (fun r ↦ (σ ^ r) (Fin.last m)) :=
      fun j _ ↦ let ⟨k, hk⟩ := hσ (Fin.last m) j
      Finset.mem_image.mpr
        ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k hd_pos), by rw [← hpow_mod, hk]⟩
    have hcard_le : m + 1 ≤ d := by
      calc m + 1 = Fintype.card (Fin (m + 1)) := (Fintype.card_fin (m + 1)).symm
        _ ≤ ((Finset.range d).image (fun r ↦ (σ ^ r) (Fin.last m))).card :=
          Finset.card_le_card huniv_sub
        _ ≤ d := (Finset.card_image_le).trans (Finset.card_range d).le
    lia
  have hf₀_inj : Function.Injective f₀ := fun k₁ k₂ hkk ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd hkk (hlt_false hlt)
    · rfl
    · exact absurd hkk.symm (hlt_false hgt)
  let e₀ : Fin (m + 1) ≃ Fin (m + 1) :=
    Equiv.ofBijective f₀ ((Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hf₀_inj, rfl⟩)
  have he₀_zero : e₀ 0 = Fin.last m := by simp [e₀, f₀]
  have hσ_succ_last : (σ ^ (m + 1)) (Fin.last m) = Fin.last m := by
    obtain ⟨r, hr⟩ := e₀.surjective ((σ ^ (m + 1)) (Fin.last m))
    have hr0 : r.1 = 0 := by
      by_contra hr_ne
      have hpow_split : (σ ^ (m + 1)) (Fin.last m) =
          (σ ^ r.1) ((σ ^ (m + 1 - r.1)) (Fin.last m)) := by
        rw [← hpow_add, Nat.add_sub_of_le (by lia)]
      have hdiff : (σ ^ (m + 1 - r.1)) (Fin.last m) = Fin.last m :=
        (σ ^ r.1).injective (by rw [← hpow_split, ← hr]; rfl)
      have hk'0 : (⟨m + 1 - r.1, by lia⟩ : Fin (m + 1)) = 0 :=
        hf₀_inj (by simpa [f₀] using hdiff)
      have : m + 1 - r.1 = 0 := congrArg Fin.val hk'0
      lia
    have hr' : r = 0 := Fin.ext hr0
    rw [← hr, hr', he₀_zero]
  have hf_ne_last : ∀ i : Fin m, e₀ i.succ ≠ Fin.last m := fun i heq ↦
    absurd (e₀.injective (heq.trans he₀_zero.symm)) (Fin.succ_ne_zero i)
  let f : Fin m → Fin m := fun i ↦ (e₀ i.succ).castPred (hf_ne_last i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.succ_injective _ (e₀.injective (by simpa [f] using congrArg Fin.castSucc hij))
  let e : Fin m ≃ Fin m :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have he_cast : ∀ i : Fin m, (e i).castSucc = (σ ^ (i.1 + 1)) (Fin.last m) := fun i ↦ by
    simp [e, f, e₀, f₀]
  have hstep : ∀ i : Fin m, σ ((σ ^ (i.1 + 1)) (Fin.last m)) = (σ ^ (i.1 + 2)) (Fin.last m) :=
    fun i ↦ by rw [show i.1 + 2 = 1 + (i.1 + 1) by lia, hpow_add 1 (i.1 + 1), pow_one]
  let M : Matrix (Fin m) (Fin m) ℝ :=
    ((1 - σ.permMatrix ℝ).submatrix Fin.castSucc Fin.castSucc).submatrix e e
  have hne_σ : ∀ i k : Fin m, k ≤ i → σ ((e i).castSucc) ≠ (e k).castSucc := by
    intro i k hki h
    rw [he_cast i, he_cast k, hstep i] at h
    by_cases him : i.1 + 1 < m
    · let i' : Fin (m + 1) := ⟨i.1 + 2, by lia⟩
      have heq : f₀ i' = f₀ k.succ := by simpa [f₀, i'] using h
      have hik_val : i.1 + 2 = k.1 + 1 := congrArg Fin.val (hf₀_inj heq)
      have hki_nat : k.1 ≤ i.1 := hki
      lia
    · have hm2 : i.1 + 2 = m + 1 := by lia
      rw [hm2, hσ_succ_last] at h
      exact hf_ne_last k (by simpa [e₀, f₀] using h.symm)
  have hM_unitri : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hne : (e i).castSucc ≠ (e j).castSucc := fun h ↦
        hij.ne (e.injective (Fin.castSucc_inj.mp h)).symm
      simp [M, hne, hne_σ i j hij.le, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · simp [M, hne_σ i i le_rfl, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [← Matrix.det_submatrix_equiv_self e
    ((1 - σ.permMatrix ℝ).submatrix Fin.castSucc Fin.castSucc)]
  exact hM_unitri.det_eq_one

/-- For any transitive permutation `σ` of `Fin (m + 1)`, `leadingMinorObj (σ.permMatrix ℝ) = -1`. -/
theorem leadingMinorObj_permMatrix_of_transitive {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 1))} (hσ : ∀ i j : Fin (m + 1), ∃ k : ℕ, (σ ^ k) i = j) :
    leadingMinorObj (σ.permMatrix ℝ) = -1 := by
  rw [← neg_inj, neg_leadingMinorObj, neg_neg,
    det_submatrix_one_sub_permMatrix_of_transitive hσ]

/-- For any transitive permutation `σ` of `Fin (m + 1)`,
`rankOneShiftDetObj (σ.permMatrix ℝ) = -(m + 1)`. -/
theorem rankOneShiftDetObj_permMatrix_of_transitive {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 1))} (hσ : ∀ i j : Fin (m + 1), ∃ k : ℕ, (σ ^ k) i = j) :
    rankOneShiftDetObj (σ.permMatrix ℝ) = -((m + 1 : ℕ) : ℝ) := by
  rw [rankOneShiftDetObj_eq_card_mul_leadingMinorObj_of_mem_doublyStochastic
      permMatrix_mem_doublyStochastic,
    leadingMinorObj_permMatrix_of_transitive hσ]
  ring

/-- For a full-cycle permutation `σ` (`σ.IsCycle` and `σ.support = Finset.univ`),
`leadingMinorObj (σ.permMatrix ℝ) = -1`. -/
theorem leadingMinorObj_permMatrix_of_isCycle {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hcyc : σ.IsCycle) (hsupp : σ.support = Finset.univ) :
    leadingMinorObj (σ.permMatrix ℝ) = -1 :=
  leadingMinorObj_permMatrix_of_transitive
    (forall_exists_pow_eq_of_isCycle_of_support_eq_univ hcyc hsupp)

/-- For a full-cycle permutation `σ` (`σ.IsCycle` and `σ.support = Finset.univ`),
`rankOneShiftDetObj (σ.permMatrix ℝ) = -(m + 1)`. -/
theorem rankOneShiftDetObj_permMatrix_of_isCycle {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hcyc : σ.IsCycle) (hsupp : σ.support = Finset.univ) :
    rankOneShiftDetObj (σ.permMatrix ℝ) = -((m + 1 : ℕ) : ℝ) :=
  rankOneShiftDetObj_permMatrix_of_transitive
    (forall_exists_pow_eq_of_isCycle_of_support_eq_univ hcyc hsupp)

/-- Cyclic shift permutation `k ↦ k + 1 (mod n)` on `Fin n` when `0 < n`. -/
private def cyclePermFin {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun k := ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun k := ⟨(k.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv k := Fin.ext <| by
    dsimp only
    have hlt : k.1 < n := k.2
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hn, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt]
  right_inv k := Fin.ext <| by
    dsimp only
    have hlt : k.1 < n := k.2
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hn, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt]

private theorem cyclePermFin_pow_apply {n : ℕ} (hn : 0 < n) (r : ℕ) (k : Fin n) :
    ((cyclePermFin hn ^ r) k).1 = (k.1 + r) % n := by
  induction r with
  | zero =>
    simp [Nat.mod_eq_of_lt k.2]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
    change (((cyclePermFin hn ^ r) k).1 + 1) % n = (k.1 + (r + 1)) % n
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Vertex equivalence `Fin p.length ≃ V` indexing vertices along a Hamiltonian cycle `p`. -/
private noncomputable def hamiltonianCycleVertexEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle) :
    Fin p.length ≃ V :=
  Equiv.ofBijective (fun k : Fin p.length ↦ p.getVert k.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun k₁ k₂ hk ↦ Fin.ext <| hp.isCycle.getVert_injOn'
        (by simpa [Set.mem_ofPred_eq] using Nat.le_pred_of_lt k₁.2)
        (by simpa [Set.mem_ofPred_eq] using Nat.le_pred_of_lt k₂.2) hk,
      by rw [Fintype.card_fin, hp.length_eq]⟩)

/-- The full-cycle vertex permutation induced by traversing a Hamiltonian cycle `p`. -/
noncomputable def permOfHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle) : Equiv.Perm V :=
  let e := hamiltonianCycleVertexEquiv hp
  have hp_pos : 0 < p.length := Nat.lt_of_lt_of_le (by decide) hp.isCycle.three_le_length
  e.symm.trans ((cyclePermFin hp_pos).trans e)

/-- Every vertex is adjacent in `G` to its successor under `permOfHamiltonianCycle hp`. -/
theorem permOfHamiltonianCycle_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle) (i : V) :
    G.Adj i (permOfHamiltonianCycle hp i) := by
  let e := hamiltonianCycleVertexEquiv hp
  let k : Fin p.length := e.symm i
  have hi : i = p.getVert k.1 := by
    change i = e k
    simp [k]
  have hnext : permOfHamiltonianCycle hp i = p.getVert ((k.1 + 1) % p.length) := rfl
  rw [hnext, hi]
  by_cases hk : k.1 + 1 < p.length
  · rw [Nat.mod_eq_of_lt hk]
    exact p.adj_getVert_succ k.2
  · have hk_eq : k.1 + 1 = p.length := by lia
    have hpen : k.1 = p.length - 1 := by lia
    rw [hk_eq, Nat.mod_self, hpen, Walk.getVert_zero]
    exact p.adj_penultimate hp.isCycle.not_nil

/-- `permOfHamiltonianCycle hp` acts transitively on `V`. -/
theorem permOfHamiltonianCycle_transitive {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle) (i j : V) :
    ∃ k : ℕ, (permOfHamiltonianCycle hp ^ k) i = j := by
  let e := hamiltonianCycleVertexEquiv hp
  have hp_pos : 0 < p.length := Nat.lt_of_lt_of_le (by decide) hp.isCycle.three_le_length
  have hstep : ∀ y : Fin p.length, permOfHamiltonianCycle hp (e y) = e (cyclePermFin hp_pos y) :=
    fun y ↦ by simp [permOfHamiltonianCycle, e]
  have hpow : ∀ (r : ℕ) (x : Fin p.length),
      (permOfHamiltonianCycle hp ^ r) (e x) = e ((cyclePermFin hp_pos ^ r) x) := fun r ↦ by
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hstep]
      congr 1; rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
  let x := e.symm i
  let y := e.symm j
  let r : ℕ := y.1 + (p.length - x.1)
  have hcyc_eq : (cyclePermFin hp_pos ^ r) x = y := Fin.ext <| by
    rw [cyclePermFin_pow_apply]
    have hx_le : x.1 ≤ p.length := x.2.le
    rw [show x.1 + r = p.length + y.1 by dsimp only [r]; lia, Nat.add_mod_left,
      Nat.mod_eq_of_lt y.2]
  have hres : (permOfHamiltonianCycle hp ^ r) i = j := by
    calc (permOfHamiltonianCycle hp ^ r) i = (permOfHamiltonianCycle hp ^ r) (e x) := by simp [x]
      _ = e ((cyclePermFin hp_pos ^ r) x) := hpow r x
      _ = j := by rw [hcyc_eq]; simp [y]
  exact ⟨r, hres⟩

/-- `permOfHamiltonianCycle hp` is a single cycle with full support. -/
theorem permOfHamiltonianCycle_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle) :
    (permOfHamiltonianCycle hp).IsCycle ∧
      (permOfHamiltonianCycle hp).support = Finset.univ := by
  have hnofix : ∀ i : V, permOfHamiltonianCycle hp i ≠ i := fun i h ↦
    (permOfHamiltonianCycle_adj hp i).ne h.symm
  have hsupp : (permOfHamiltonianCycle hp).support = Finset.univ := by
    ext i; simp [hnofix i]
  refine ⟨⟨a, hnofix a, fun {y} _ ↦ ?_⟩, hsupp⟩
  obtain ⟨k, hk⟩ := permOfHamiltonianCycle_transitive hp a y
  exact ⟨(k : ℤ), by simpa using hk⟩

/-- Any Hamiltonian cycle in `G : SimpleGraph (Fin (m + 1))` produces a binary
`doublyStochasticFeasible` dart vector at which `leadingMinorObj = -1` and
`rankOneShiftDetObj = -(m + 1)`. -/
theorem exists_doublyStochasticFeasible_hamiltonianCycle_eval {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} {a : Fin (m + 1)} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) :
    ∃ x ∈ doublyStochasticFeasible G,
      (∀ d, x d = 0 ∨ x d = 1) ∧
      leadingMinorObj (dartMatrix G x) = -1 ∧
      rankOneShiftDetObj (dartMatrix G x) = -((m + 1 : ℕ) : ℝ) := by
  let σ := permOfHamiltonianCycle hp
  have hadj := permOfHamiltonianCycle_adj hp
  have htrans := permOfHamiltonianCycle_transitive hp
  refine ⟨permDartIndicator G σ, permDartIndicator_mem_doublyStochasticFeasible hadj, ?_, ?_, ?_⟩
  · intro d; rw [permDartIndicator_apply]; split_ifs <;> simp
  · rw [dartMatrix_permDartIndicator hadj]; exact leadingMinorObj_permMatrix_of_transitive htrans
  · rw [dartMatrix_permDartIndicator hadj]; exact rankOneShiftDetObj_permMatrix_of_transitive htrans

end HamiltonianCycleEvaluation

section ImplicitBoundsAndBarriers

/-- Nonnegativity and the row-stochastic constraints automatically force `x d ≤ 1` on every dart. -/
theorem le_one_of_stochasticFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : G.Dart → ℝ} (hx : x ∈ stochasticFeasible G) (d : G.Dart) :
    x d ≤ 1 := by
  rw [mem_stochasticFeasible_iff_rowStochastic] at hx
  rw [← dartMatrix_apply_of_adj x d.adj]
  exact Matrix.le_one_of_mem_rowStochastic hx.2

/-- Doubly stochastic feasibility implies stochastic feasibility. -/
theorem doublyStochasticFeasible_subset_stochasticFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : doublyStochasticFeasible G ⊆ stochasticFeasible G := by
  intro x hx
  rw [mem_doublyStochasticFeasible_iff_doublyStochastic,
    mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic] at hx
  rw [mem_stochasticFeasible_iff_rowStochastic]
  exact ⟨hx.1, hx.2.1⟩

/-- Nonnegativity and the doubly stochastic constraints automatically force `x d ≤ 1` on every
dart. -/
theorem le_one_of_doublyStochasticFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : G.Dart → ℝ} (hx : x ∈ doublyStochasticFeasible G) (d : G.Dart) :
    x d ≤ 1 :=
  le_one_of_stochasticFeasible (doublyStochasticFeasible_subset_stochasticFeasible G hx) d

/-- The one-sided logarithmic barrier `-∑ a, Real.log (x a)`. -/
noncomputable def oneSidedLogBarrier {α : Type*} [Fintype α] (x : α → ℝ) : ℝ :=
  -∑ a : α, Real.log (x a)

/-- Evaluation of `oneSidedLogBarrier`. -/
theorem oneSidedLogBarrier_apply {α : Type*} [Fintype α] (x : α → ℝ) :
    oneSidedLogBarrier x = -∑ a : α, Real.log (x a) := by
  rfl

/-- The two-sided logarithmic barrier `-∑ a, (Real.log (x a) + Real.log (1 - x a))`. -/
noncomputable def twoSidedLogBarrier {α : Type*} [Fintype α] (x : α → ℝ) : ℝ :=
  -∑ a : α, (Real.log (x a) + Real.log (1 - x a))

/-- Evaluation of `twoSidedLogBarrier`. -/
theorem twoSidedLogBarrier_apply {α : Type*} [Fintype α] (x : α → ℝ) :
    twoSidedLogBarrier x = -∑ a : α, (Real.log (x a) + Real.log (1 - x a)) := by
  rfl

/-- Finset-level one-sided logarithmic barrier lower bound and unique equality criterion. -/
private theorem neg_sum_log_ge_of_sum_finset_eq_one {β : Type*} {s : Finset β}
    (hs : s.Nonempty) {x : β → ℝ} (hx : ∀ a ∈ s, 0 < x a) (hsum : ∑ a ∈ s, x a = 1) :
    (s.card : ℝ) * Real.log (s.card : ℝ) ≤ -∑ a ∈ s, Real.log (x a) ∧
      (-∑ a ∈ s, Real.log (x a) = (s.card : ℝ) * Real.log (s.card : ℝ) ↔
        ∀ a ∈ s, x a = 1 / (s.card : ℝ)) := by
  let d : ℝ := s.card
  have hd : 0 < d := Nat.cast_pos.mpr hs.card_pos
  have hpoint : ∀ a ∈ s, Real.log d + Real.log (x a) ≤ d * x a - 1 := fun a ha ↦ by
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hd (hx a ha))
    rwa [Real.log_mul hd.ne' (hx a ha).ne'] at hlog
  have hsum_le : ∑ a ∈ s, (Real.log d + Real.log (x a)) ≤ ∑ a ∈ s, (d * x a - 1) :=
    Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, hsum, mul_one] at hsum_le
  have hge : d * Real.log d ≤ -∑ a ∈ s, Real.log (x a) := by
    dsimp only [d] at hsum_le ⊢
    linarith
  refine ⟨hge, ⟨fun heq a ha ↦ ?_, fun hunif ↦ ?_⟩⟩
  · let g : β → ℝ := fun b ↦ (d * x b - 1) - (Real.log d + Real.log (x b))
    have hg_nonneg : ∀ b ∈ s, 0 ≤ g b := fun b hb ↦ by
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hd (hx b hb))
      rw [Real.log_mul hd.ne' (hx b hb).ne'] at hlog
      dsimp only [g]
      linarith
    have hg_sum : ∑ b ∈ s, g b = 0 := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hsum, mul_one]
      dsimp only [d] at heq ⊢
      linarith
    have hga : g a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hg_nonneg).mp hg_sum a ha
    have hlog_eq : Real.log (d * x a) = d * x a - 1 := by
      rw [Real.log_mul hd.ne' (hx a ha).ne']
      dsimp only [g] at hga
      linarith
    have hdx_eq : d * x a = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (mul_pos hd (hx a ha)) hne).ne hlog_eq
    exact (eq_div_iff hd.ne').mpr (by linarith)
  · have hsum_unif : ∑ a ∈ s, Real.log (x a) = ∑ _a ∈ s, (-Real.log (s.card : ℝ)) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [hunif a ha, one_div, Real.log_inv]
    rw [hsum_unif, Finset.sum_neg_distrib, neg_neg, Finset.sum_const, nsmul_eq_mul]

/-- On a finite nonempty simplex `∑ a, x a = 1` with `0 < x a`, the one-sided logarithmic
barrier `-∑ a, Real.log (x a)` is bounded below by `(card α) * Real.log (card α)`. -/
theorem neg_sum_log_ge_of_sum_eq_one {α : Type*} [Fintype α] [Nonempty α]
    {x : α → ℝ} (hx : ∀ a, 0 < x a) (hsum : ∑ a, x a = 1) :
    (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) ≤ -∑ a, Real.log (x a) := by
  simpa using (neg_sum_log_ge_of_sum_finset_eq_one (Finset.univ_nonempty (α := α))
    (fun a _ ↦ hx a) hsum).1

/-- On a finite nonempty simplex `∑ a, x a = 1` with `0 < x a`, the one-sided logarithmic
barrier attains its minimum `(card α) * Real.log (card α)` if and only if `x` is uniform. -/
theorem neg_sum_log_eq_iff_uniform_of_sum_eq_one {α : Type*} [Fintype α] [Nonempty α]
    {x : α → ℝ} (hx : ∀ a, 0 < x a) (hsum : ∑ a, x a = 1) :
    -∑ a, Real.log (x a) = (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) ↔
      ∀ a, x a = 1 / (Fintype.card α : ℝ) := by
  simpa using (neg_sum_log_ge_of_sum_finset_eq_one (Finset.univ_nonempty (α := α))
    (fun a _ ↦ hx a) hsum).2

/-- Auxiliary lower bound and equality characterization for `-∑ a, Real.log (1 - x a)` on an
open probability simplex of dimension at least `2`. -/
private theorem neg_sum_log_one_sub_ge_of_sum_eq_one {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {x : α → ℝ} (hx1 : ∀ a, x a < 1) (hsum : ∑ a, x a = 1) :
    -((Fintype.card α : ℝ) * Real.log (1 - 1 / (Fintype.card α : ℝ))) ≤
        -∑ a, Real.log (1 - x a) ∧
      (-∑ a, Real.log (1 - x a) =
          -((Fintype.card α : ℝ) * Real.log (1 - 1 / (Fintype.card α : ℝ))) ↔
        ∀ a, x a = 1 / (Fintype.card α : ℝ)) := by
  let d : ℝ := Fintype.card α
  have hd2 : (2 : ℝ) ≤ d := by
    dsimp only [d]
    exact_mod_cast hcard
  have hd : 0 < d := by linarith
  have hS : 0 < d - 1 := by linarith
  let y : α → ℝ := fun a ↦ (1 - x a) / (d - 1)
  have hy_pos : ∀ a ∈ (Finset.univ : Finset α), 0 < y a := fun a _ ↦
    div_pos (sub_pos.mpr (hx1 a)) hS
  have hy_sum : ∑ a : α, y a = 1 := by
    simp only [y, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hsum, mul_one]
    exact div_self hS.ne'
  have hne : (Finset.univ : Finset α).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by lia))
  obtain ⟨hge, heq⟩ := neg_sum_log_ge_of_sum_finset_eq_one hne hy_pos hy_sum
  have hsum_rel : ∑ a : α, Real.log (y a) = ∑ a : α, Real.log (1 - x a) - d * Real.log (d - 1) := by
    simp only [y, Real.log_div (sub_pos.mpr (hx1 _)).ne' hS.ne', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hc_eq : 1 - 1 / d = (d - 1) / d := by field_simp [hd.ne']
  have hlog_rel : -(d * Real.log (1 - 1 / d)) = d * Real.log d - d * Real.log (d - 1) := by
    rw [hc_eq, Real.log_div hS.ne' hd.ne']
    ring
  rw [Finset.card_univ, hsum_rel] at hge heq
  change d * Real.log d ≤ -(∑ a : α, Real.log (1 - x a) - d * Real.log (d - 1)) at hge
  change -(∑ a : α, Real.log (1 - x a) - d * Real.log (d - 1)) = d * Real.log d ↔ _ at heq
  refine ⟨by rw [hlog_rel]; linarith, ⟨fun h a ↦ ?_, fun hunif ↦ ?_⟩⟩
  · have h' : -(∑ b : α, Real.log (1 - x b) - d * Real.log (d - 1)) = d * Real.log d := by
      change -∑ b : α, Real.log (1 - x b) = -(d * Real.log (1 - 1 / d)) at h
      linarith [hlog_rel]
    have hya : y a = 1 / d := heq.mp h' a (Finset.mem_univ a)
    dsimp only [y] at hya
    have h1x : 1 - x a = (d - 1) / d := by
      have := (div_eq_iff hS.ne').mp hya
      linarith [show 1 / d * (d - 1) = (d - 1) / d by ring]
    change x a = 1 / d
    linarith [hc_eq]
  · simp only [hunif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Lower bound for the two-sided logarithmic barrier on the open probability simplex when
`2 ≤ Fintype.card α`. -/
theorem barrier_two_sided_ge_of_sum_eq_one {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {x : α → ℝ}
    (hx0 : ∀ a, 0 < x a) (hx1 : ∀ a, x a < 1) (hsum : ∑ a, x a = 1) :
    -((Fintype.card α : ℝ) * (Real.log (1 / (Fintype.card α : ℝ)) +
        Real.log (1 - 1 / (Fintype.card α : ℝ)))) ≤
      -∑ a, (Real.log (x a) + Real.log (1 - x a)) := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by lia)
  have h1 := neg_sum_log_ge_of_sum_eq_one hx0 hsum
  have h2 := (neg_sum_log_one_sub_ge_of_sum_eq_one hcard hx1 hsum).1
  have hlog_inv : Real.log (1 / (Fintype.card α : ℝ)) = -Real.log (Fintype.card α : ℝ) := by
    rw [one_div, Real.log_inv]
  rw [Finset.sum_add_distrib, neg_add, hlog_inv, mul_add, mul_neg]
  linarith

/-- On an open probability simplex of dimension at least `2`, the two-sided logarithmic barrier
`-∑ a, (Real.log (x a) + Real.log (1 - x a))` attains its global minimum uniquely at the uniform
point `x a = 1 / Fintype.card α`. -/
theorem barrier_two_sided_min_uniform {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {x : α → ℝ}
    (hx0 : ∀ a, 0 < x a) (hx1 : ∀ a, x a < 1) (hsum : ∑ a, x a = 1) :
    (-∑ a, (Real.log (x a) + Real.log (1 - x a)) =
      -((Fintype.card α : ℝ) * (Real.log (1 / (Fintype.card α : ℝ)) +
          Real.log (1 - 1 / (Fintype.card α : ℝ))))) ↔
      ∀ a, x a = 1 / (Fintype.card α : ℝ) := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by lia)
  have h1 := neg_sum_log_ge_of_sum_eq_one hx0 hsum
  have h2 := neg_sum_log_one_sub_ge_of_sum_eq_one hcard hx1 hsum
  have hlog_inv : Real.log (1 / (Fintype.card α : ℝ)) = -Real.log (Fintype.card α : ℝ) := by
    rw [one_div, Real.log_inv]
  constructor
  · intro heq
    rw [Finset.sum_add_distrib, neg_add, hlog_inv, mul_add, mul_neg] at heq
    have h1_eq : -∑ a, Real.log (x a) = (Fintype.card α : ℝ) * Real.log (Fintype.card α : ℝ) := by
      linarith [h2.1]
    exact (neg_sum_log_eq_iff_uniform_of_sum_eq_one hx0 hsum).mp h1_eq
  · intro hunif
    simp only [hunif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On a `k`-regular graph with `k ≥ 1`, the uniform vector `d ↦ 1 / k` is twin-symmetric,
doubly stochastic feasible, and uniquely minimizes the one-sided logarithmic barrier over all
strictly positive stochastic feasible points (with `x d = 1 / 3` for cubic graphs). -/
theorem uniformDart_min_oneSidedLogBarrier_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (hreg : ∀ v, G.degree v = k) :
    let u : G.Dart → ℝ := fun _ ↦ 1 / (k : ℝ)
    u ∈ doublyStochasticFeasible G ∧ (∀ d : G.Dart, u d.symm = u d) ∧
      ∀ {x : G.Dart → ℝ}, (∀ d, 0 < x d) → x ∈ stochasticFeasible G →
        oneSidedLogBarrier u ≤ oneSidedLogBarrier x ∧
          (oneSidedLogBarrier x = oneSidedLogBarrier u ↔ x = u) := by
  intro u
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfst_card : ∀ v : V, #{d : G.Dart | d.fst = v} = k := fun v ↦ by
    simpa [hreg v] using G.dart_fst_fiber_card_eq_degree v
  have hsnd_card : ∀ v : V, #{d : G.Dart | d.snd = v} = k := fun v ↦ by
    have heq : Finset.univ.filter (fun d : G.Dart ↦ d.snd = v) =
        (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).image SimpleGraph.Dart.symm := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hd ↦ ⟨d.symm, hd, by simp⟩, fun ⟨d', hd', hdd⟩ ↦ hdd ▸ hd'⟩
    rw [heq, Finset.card_image_of_injective _ SimpleGraph.Dart.symm_involutive.injective]
    exact hfst_card v
  have hu_ds : u ∈ doublyStochasticFeasible G := by
    rw [mem_doublyStochasticFeasible_iff]
    refine ⟨fun _ ↦ by positivity, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [u, hfst_card i, hk_real.ne']
    · simp [u, hsnd_card j, hk_real.ne']
  refine ⟨hu_ds, fun _ ↦ rfl, fun {x} hx_pos hx_stoch ↦ ?_⟩
  rw [mem_stochasticFeasible_iff] at hx_stoch
  have hfiber : ∀ v : V, (k : ℝ) * Real.log (k : ℝ) ≤
      -∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), Real.log (x d) := fun v ↦ by
    have hne : (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).Nonempty :=
      Finset.card_pos.mp ((hfst_card v).symm ▸ hk)
    have hres := (neg_sum_log_ge_of_sum_finset_eq_one hne (fun d _ ↦ hx_pos d) (hx_stoch.2 v)).1
    rwa [hfst_card v] at hres
  have hsplit : ∀ f : G.Dart → ℝ, ∑ d : G.Dart, f d =
      ∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), f d := fun f ↦
    (Finset.sum_fiberwise Finset.univ (fun d : G.Dart ↦ d.fst) f).symm
  have hu_val : oneSidedLogBarrier u = ∑ _v : V, (k : ℝ) * Real.log (k : ℝ) := by
    rw [oneSidedLogBarrier_apply, hsplit, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [u, hfst_card v]
  have hx_val : oneSidedLogBarrier x =
      ∑ v : V, -∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), Real.log (x d) := by
    rw [oneSidedLogBarrier_apply, hsplit, ← Finset.sum_neg_distrib]
  refine ⟨?_, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  · rw [hu_val, hx_val]
    exact Finset.sum_le_sum fun v _ ↦ hfiber v
  · rw [hu_val, hx_val] at heq
    have hdiff : ∀ v ∈ (Finset.univ : Finset V),
        (-∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), Real.log (x d)) -
          (k : ℝ) * Real.log (k : ℝ) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sub_nonneg.mpr (hfiber v)).mp ?_
      rw [Finset.sum_sub_distrib, heq, sub_self]
    ext d
    have hne : (Finset.univ.filter (fun d' : G.Dart ↦ d'.fst = d.fst)).Nonempty :=
      Finset.card_pos.mp ((hfst_card d.fst).symm ▸ hk)
    have hd_eq : -∑ d' ∈ Finset.univ.filter (fun d' : G.Dart ↦ d'.fst = d.fst), Real.log (x d') =
        (k : ℝ) * Real.log (k : ℝ) :=
      sub_eq_zero.mp (hdiff d.fst (Finset.mem_univ d.fst))
    rw [← hfst_card d.fst] at hd_eq
    have hunif := (neg_sum_log_ge_of_sum_finset_eq_one hne
      (fun d' _ ↦ hx_pos d') (hx_stoch.2 d.fst)).2.mp hd_eq
    have hd_mem : d ∈ Finset.univ.filter (fun d' : G.Dart ↦ d'.fst = d.fst) := by simp
    simpa [u, hfst_card d.fst] using hunif d hd_mem

/-- If `A * Z = 0`, `(Rᵀ * R) *ᵥ p_z = -(Zᵀ *ᵥ g)`, and `p = Z *ᵥ p_z`, then `p` is a feasible
sufficient descent direction (`A *ᵥ p = 0`, `g ⬝ᵥ p = -‖R *ᵥ p_z‖^2 ≤ 0`, and `g ⬝ᵥ p < 0`
whenever `Zᵀ *ᵥ g ≠ 0`). -/
theorem sufficient_descent_of_posDef_cholesky {m n r : Type*}
    [Fintype n] [Fintype r]
    {A : Matrix m n ℝ} {Z : Matrix n r ℝ} {R : Matrix r r ℝ}
    {g p : n → ℝ} {p_z : r → ℝ}
    (hAZ : A * Z = 0)
    (hR : (Rᵀ * R) *ᵥ p_z = -(Zᵀ *ᵥ g))
    (hp : p = Z *ᵥ p_z) :
    A *ᵥ p = 0 ∧
      g ⬝ᵥ p = -((R *ᵥ p_z) ⬝ᵥ (R *ᵥ p_z)) ∧
      g ⬝ᵥ p ≤ 0 ∧
      (Zᵀ *ᵥ g ≠ 0 → g ⬝ᵥ p < 0) := by
  have hAp : A *ᵥ p = 0 := by
    rw [hp, Matrix.mulVec_mulVec, hAZ, Matrix.zero_mulVec]
  have hgp : g ⬝ᵥ p = -((R *ᵥ p_z) ⬝ᵥ (R *ᵥ p_z)) := by
    calc
      g ⬝ᵥ p = g ⬝ᵥ (Z *ᵥ p_z) := by rw [hp]
      _ = (Zᵀ *ᵥ g) ⬝ᵥ p_z := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = -(((Rᵀ * R) *ᵥ p_z) ⬝ᵥ p_z) := by
        have hZg : Zᵀ *ᵥ g = -((Rᵀ * R) *ᵥ p_z) := by rw [hR, neg_neg]
        rw [hZg, neg_dotProduct]
      _ = -((Rᵀ *ᵥ (R *ᵥ p_z)) ⬝ᵥ p_z) := by rw [Matrix.mulVec_mulVec]
      _ = -((R *ᵥ p_z) ⬝ᵥ (R *ᵥ p_z)) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hdot_nn : 0 ≤ (R *ᵥ p_z) ⬝ᵥ (R *ᵥ p_z) := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg ((R *ᵥ p_z) i)
  have hgp_le : g ⬝ᵥ p ≤ 0 := by
    rw [hgp]
    linarith
  refine ⟨hAp, hgp, hgp_le, fun hZg ↦ ?_⟩
  rw [hgp, neg_lt_zero]
  refine lt_of_le_of_ne hdot_nn fun hzero ↦ hZg ?_
  have hsq_zero : ∀ i ∈ (Finset.univ : Finset r), (R *ᵥ p_z) i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ((R *ᵥ p_z) i)).mp
      (by simpa [dotProduct, sq] using hzero.symm)
  have hRpz : R *ᵥ p_z = 0 := funext fun i ↦ sq_eq_zero_iff.mp (hsq_zero i (Finset.mem_univ i))
  have hR2 : (Rᵀ * R) *ᵥ p_z = 0 := by
    rw [← Matrix.mulVec_mulVec, hRpz, Matrix.mulVec_zero]
  rw [hR] at hR2
  exact neg_eq_zero.mp hR2

/-- When `R` is nonsingular (`R.det ≠ 0`), `Rᵀ * R` is positive definite and the Cholesky
descent system `(Rᵀ * R) *ᵥ p_z = -(Zᵀ *ᵥ g)` admits a feasible sufficient descent solution. -/
theorem exists_sufficient_descent_of_cholesky_invertible {m n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {Z : Matrix n r ℝ} {R : Matrix r r ℝ} (g : n → ℝ)
    (hAZ : A * Z = 0) (hRdet : R.det ≠ 0) :
    (Rᵀ * R).PosDef ∧
      ∃ p_z : r → ℝ, ∃ p : n → ℝ,
        (Rᵀ * R) *ᵥ p_z = -(Zᵀ *ᵥ g) ∧ p = Z *ᵥ p_z ∧
        A *ᵥ p = 0 ∧ g ⬝ᵥ p ≤ 0 ∧ (Zᵀ *ᵥ g ≠ 0 → g ⬝ᵥ p < 0) := by
  have hunitR : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr (Ne.isUnit hRdet)
  have hinjR : Function.Injective R.mulVec := Matrix.mulVec_injective_of_isUnit hunitR
  have hposdef : (Rᵀ * R).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      simp [Matrix.IsSymm]
    · have hRx_ne : R *ᵥ x ≠ 0 := fun h ↦ hx (hinjR (h.trans (Matrix.mulVec_zero R).symm))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hRx_ne
      have hquad : star x ⬝ᵥ ((Rᵀ * R) *ᵥ x) = ∑ j : r, (R *ᵥ x) j ^ 2 := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp [dotProduct, sq]
      rw [hquad]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩
  have hunitM_det : IsUnit (Rᵀ * R).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact (mul_ne_zero hRdet hRdet).isUnit
  let p_z : r → ℝ := (Rᵀ * R)⁻¹ *ᵥ (-(Zᵀ *ᵥ g))
  have hp_z : (Rᵀ * R) *ᵥ p_z = -(Zᵀ *ᵥ g) := by
    dsimp only [p_z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitM_det, Matrix.one_mulVec]
  obtain ⟨hAp, _, hle, hlt⟩ := sufficient_descent_of_posDef_cholesky hAZ hp_z rfl
  exact ⟨hposdef, p_z, Z *ᵥ p_z, hp_z, rfl, hAp, hle, hlt⟩

/-- Any reduced-Hessian negative-curvature vector `d_z` with
`d_z ⬝ᵥ ((Zᵀ * H * Z + δ • 1) *ᵥ d_z) ≤ 0` lifts via `d = Z *ᵥ d_z` to a feasible direction
`A *ᵥ d = 0` with Rayleigh bound `d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d_z ⬝ᵥ d_z)`, and normalizing the sign
gives `d' ⬝ᵥ g ≤ 0`. -/
theorem negative_curvature_direction_bound {m n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {Z : Matrix n r ℝ} {H : Matrix n n ℝ} {g : n → ℝ}
    {δ : ℝ} {d_z : r → ℝ}
    (hAZ : A * Z = 0)
    (hcurv : d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix r r ℝ)) *ᵥ d_z) ≤ 0) :
    let d : n → ℝ := Z *ᵥ d_z
    let d' : n → ℝ := if 0 < d ⬝ᵥ g then -d else d
    A *ᵥ d = 0 ∧ d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d_z ⬝ᵥ d_z) ∧
      A *ᵥ d' = 0 ∧ d' ⬝ᵥ g ≤ 0 ∧ d' ⬝ᵥ (H *ᵥ d') = d ⬝ᵥ (H *ᵥ d) := by
  intro d d'
  have hAd : A *ᵥ d = 0 := by
    simp [d, Matrix.mulVec_mulVec, hAZ]
  have hquad : d_z ⬝ᵥ ((Zᵀ * H * Z) *ᵥ d_z) = d ⬝ᵥ (H *ᵥ d) := by
    calc
      d_z ⬝ᵥ ((Zᵀ * H * Z) *ᵥ d_z) = d_z ⬝ᵥ (Zᵀ *ᵥ (H *ᵥ d)) := by
        simp [d, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Z *ᵥ d_z) ⬝ᵥ (H *ᵥ d) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = d ⬝ᵥ (H *ᵥ d) := rfl
  have hbound : d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d_z ⬝ᵥ d_z) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hquad] at hcurv
    linarith
  refine ⟨hAd, hbound, ?_, ?_, ?_⟩
  · dsimp only [d']
    split_ifs
    · simp [Matrix.mulVec_neg, hAd]
    · exact hAd
  · dsimp only [d']
    split_ifs with hpos
    · simp [neg_dotProduct]
      linarith
    · exact not_lt.mp hpos
  · dsimp only [d']
    split_ifs
    · simp [Matrix.mulVec_neg]
    · rfl

/-- When the null-space basis `Z` is orthonormal (`Zᵀ * Z = 1`), the literal ambient Rayleigh
bound `d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)` holds
(`dipa_algorithm_revised_final.tex:495, 505`). -/
theorem negative_curvature_direction_bound_of_orthonormal {m n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {Z : Matrix n r ℝ} {H : Matrix n n ℝ} {g : n → ℝ}
    {δ : ℝ} {d_z : r → ℝ}
    (hAZ : A * Z = 0)
    (hZ : Zᵀ * Z = 1)
    (hcurv : d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix r r ℝ)) *ᵥ d_z) ≤ 0) :
    let d : n → ℝ := Z *ᵥ d_z
    let d' : n → ℝ := if 0 < d ⬝ᵥ g then -d else d
    A *ᵥ d = 0 ∧ d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d) ∧
      A *ᵥ d' = 0 ∧ d' ⬝ᵥ g ≤ 0 ∧ d' ⬝ᵥ (H *ᵥ d') ≤ -δ * (d' ⬝ᵥ d') := by
  intro d d'
  obtain ⟨hAd, hbound, hAd', hg, heq⟩ := negative_curvature_direction_bound (g := g) hAZ hcurv
  have hdd : d ⬝ᵥ d = d_z ⬝ᵥ d_z := by
    calc
      d ⬝ᵥ d = d_z ⬝ᵥ (Zᵀ *ᵥ d) := by
        symm
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = d_z ⬝ᵥ ((Zᵀ * Z) *ᵥ d_z) := by rw [← Matrix.mulVec_mulVec]
      _ = d_z ⬝ᵥ d_z := by rw [hZ, Matrix.one_mulVec]
  have hd'd' : d' ⬝ᵥ d' = d ⬝ᵥ d := by
    dsimp only [d']
    split_ifs <;> simp
  exact ⟨hAd, by rwa [hdd], hAd', hg, by rw [heq, hd'd', hdd]; exact hbound⟩

/-- Generalized-Cholesky (`Zᵀ * Z`-metric) form of
`dipa_algorithm_revised_final.tex:495, 502-506`: if
`d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (Zᵀ * Z)) *ᵥ d_z) ≤ 0`, then `d = Z *ᵥ d_z` satisfies
`d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)` for any null-space matrix `Z` and any `δ : ℝ`. -/
theorem negative_curvature_direction_bound_metric {m n r : Type*}
    [Fintype n] [Fintype r]
    {A : Matrix m n ℝ} {Z : Matrix n r ℝ} {H : Matrix n n ℝ} {g : n → ℝ}
    {δ : ℝ} {d_z : r → ℝ}
    (hAZ : A * Z = 0)
    (hcurv : d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (Zᵀ * Z)) *ᵥ d_z) ≤ 0) :
    let d : n → ℝ := Z *ᵥ d_z
    let d' : n → ℝ := if 0 < d ⬝ᵥ g then -d else d
    A *ᵥ d = 0 ∧ d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d) ∧
      A *ᵥ d' = 0 ∧ d' ⬝ᵥ g ≤ 0 ∧ d' ⬝ᵥ (H *ᵥ d') ≤ -δ * (d' ⬝ᵥ d') := by
  intro d d'
  have hAd : A *ᵥ d = 0 := by simp [d, Matrix.mulVec_mulVec, hAZ]
  have hquad : d_z ⬝ᵥ ((Zᵀ * H * Z) *ᵥ d_z) = d ⬝ᵥ (H *ᵥ d) := by
    calc
      d_z ⬝ᵥ ((Zᵀ * H * Z) *ᵥ d_z) = d_z ⬝ᵥ (Zᵀ *ᵥ (H *ᵥ d)) := by
        simp [d, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Z *ᵥ d_z) ⬝ᵥ (H *ᵥ d) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = d ⬝ᵥ (H *ᵥ d) := rfl
  have hdd : d_z ⬝ᵥ ((Zᵀ * Z) *ᵥ d_z) = d ⬝ᵥ d := by
    calc
      d_z ⬝ᵥ ((Zᵀ * Z) *ᵥ d_z) = d_z ⬝ᵥ (Zᵀ *ᵥ d) := by rw [Matrix.mulVec_mulVec]
      _ = d ⬝ᵥ d := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hbound : d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hquad, hdd] at hcurv
    linarith
  refine ⟨hAd, hbound, ?_, ?_, ?_⟩
  · dsimp only [d']
    split_ifs
    · simp [Matrix.mulVec_neg, hAd]
    · exact hAd
  · dsimp only [d']
    split_ifs with hpos
    · simp [neg_dotProduct]; linarith
    · exact not_lt.mp hpos
  · dsimp only [d']
    split_ifs <;> simpa [Matrix.mulVec_neg, neg_mul] using hbound

/-- Rayleigh-scaled ambient form of `dipa_algorithm_revised_final.tex:495, 502-506`: when
`0 ≤ δ` and `v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) ≤ C * (v ⬝ᵥ v)` (`0 < C`),
`d_z ⬝ᵥ ((Zᵀ * H * Z + δ • 1) *ᵥ d_z) ≤ 0` implies `d ⬝ᵥ (H *ᵥ d) ≤ (-δ / C) * (d ⬝ᵥ d)`
for `d = Z *ᵥ d_z`. -/
theorem negative_curvature_direction_bound_of_rayleigh_le {m n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {Z : Matrix n r ℝ} {H : Matrix n n ℝ} {g : n → ℝ}
    {δ C : ℝ} {d_z : r → ℝ}
    (hAZ : A * Z = 0)
    (hδ : 0 ≤ δ) (hC : 0 < C)
    (hGram : ∀ v : r → ℝ, v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) ≤ C * (v ⬝ᵥ v))
    (hcurv : d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix r r ℝ)) *ᵥ d_z) ≤ 0) :
    let d : n → ℝ := Z *ᵥ d_z
    let d' : n → ℝ := if 0 < d ⬝ᵥ g then -d else d
    A *ᵥ d = 0 ∧ d ⬝ᵥ (H *ᵥ d) ≤ (-δ / C) * (d ⬝ᵥ d) ∧
      A *ᵥ d' = 0 ∧ d' ⬝ᵥ g ≤ 0 ∧ d' ⬝ᵥ (H *ᵥ d') ≤ (-δ / C) * (d' ⬝ᵥ d') := by
  intro d d'
  obtain ⟨hAd, hbound, hAd', hg, heq⟩ := negative_curvature_direction_bound (g := g) hAZ hcurv
  have hdd_le : d ⬝ᵥ d ≤ C * (d_z ⬝ᵥ d_z) := by
    calc
      d ⬝ᵥ d = d_z ⬝ᵥ (Zᵀ *ᵥ d) := by
        symm
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = d_z ⬝ᵥ ((Zᵀ * Z) *ᵥ d_z) := by rw [← Matrix.mulVec_mulVec]
      _ ≤ C * (d_z ⬝ᵥ d_z) := hGram d_z
  have hdiv_le : (d ⬝ᵥ d) / C ≤ d_z ⬝ᵥ d_z := (div_le_iff₀' hC).mpr hdd_le
  have hscaled : d ⬝ᵥ (H *ᵥ d) ≤ (-δ / C) * (d ⬝ᵥ d) := by
    calc
      d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d_z ⬝ᵥ d_z) := hbound
      _ ≤ -δ * ((d ⬝ᵥ d) / C) := mul_le_mul_of_nonpos_left hdiv_le (neg_nonpos.mpr hδ)
      _ = (-δ / C) * (d ⬝ᵥ d) := by ring
  have hd'd' : d' ⬝ᵥ d' = d ⬝ᵥ d := by
    dsimp only [d']
    split_ifs <;> simp
  exact ⟨hAd, hscaled, hAd', hg, by rw [heq, hd'd']; exact hscaled⟩

/-- Counterexample showing that for a non-orthonormal null-space basis `Z`, the literal
bound `d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)` of `dipa_algorithm_revised_final.tex:495, 505` can fail
even when `A * Z = 0`, `0 < δ`, and `d_z ⬝ᵥ ((Zᵀ * H * Z + δ • 1) *ᵥ d_z) ≤ 0`. -/
theorem counterexample_negative_curvature_direction_bound :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let Z : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • 1
    let δ : ℝ := 3 / 4
    let d_z : Fin 1 → ℝ := ![1]
    let d : Fin 2 → ℝ := Z *ᵥ d_z
    A * Z = 0 ∧ 0 < δ ∧
      d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ d_z) ≤ 0 ∧
      ¬ (d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)) := by
  intro A Z H δ d_z d
  have hAZ : A * Z = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hcurv : d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ d_z) ≤ 0 := by
    have hval : d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ d_z) = -1 / 4 := by
      simp [Z, H, δ, d_z, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hval]
    norm_num
  have hfail : ¬ (d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)) := by
    have hdH : d ⬝ᵥ (H *ᵥ d) = -1 := by
      simp [d, Z, H, d_z, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hdd : d ⬝ᵥ d = 2 := by
      simp [d, Z, d_z, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hdH, hdd]
    norm_num [δ]
  exact ⟨hAZ, by norm_num [δ], hcurv, hfail⟩

end ImplicitBoundsAndBarriers

end Papers.arxiv_1503_01815
