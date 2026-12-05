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

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.TriangularGroup
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Determinant-Based Hamiltonian Cycle Optimization

This module defines the shared mathematical objects from Haythorpe and Murray
(`arXiv:1503.01815v2`): properties $S_c$ and $S_r$ (Definitions 1 and 2 of Section 3), the two LU
factorization conventions (unit lower triangular $L$, and lower times unit upper triangular $U$ via
transpose), the graph-supported matrix $P(x)$ indexed by `SimpleGraph.Dart`, the stochastic and
doubly stochastic feasible polytopes (`eqn-det`, `eq-DS1`–`eq-DS3`), and the determinant
objectives.

## Main declarations

* `Papers.«arxiv-1503.01815».IsPropertySc` — Definition 1
  (`dipa_algorithm_revised_final.tex:268-281`): nonnegative diagonal, Z-matrix off-diagonals, and
  zero column sums (`∑ i, A i j = 0`).
* `Papers.«arxiv-1503.01815».IsPropertySr` — Definition 2
  (`dipa_algorithm_revised_final.tex:343-355`): nonnegative diagonal, Z-matrix off-diagonals, and
  zero row sums (`∑ j, A i j = 0`).
* `Papers.«arxiv-1503.01815».IsWeakPropertySc` — relaxed $S_c$ invariant preserved by unpatched
  Gaussian elimination at zero pivots (nonnegative column sums).
* `Papers.«arxiv-1503.01815».IsUnitLowerUpperFactor`,
  `Papers.«arxiv-1503.01815».IsLowerUnitUpperFactor` — LU factorization predicates matching
  Theorem 1 and Corollary 3 (`dipa_algorithm_revised_final.tex:283-284, 357-359`).
* `Papers.«arxiv-1503.01815».dartMatrix`, `Papers.«arxiv-1503.01815».stochasticFeasible`,
  `Papers.«arxiv-1503.01815».doublyStochasticFeasible`,
  `Papers.«arxiv-1503.01815».rankOneShiftDetObj`, `Papers.«arxiv-1503.01815».leadingMinorObj` —
  graph transition matrix $P(x)$, $\mathcal{S}$ and $\mathcal{DS}$ constraints, and smooth
  determinant objectives (`dipa_algorithm_revised_final.tex:200-232`).

## Source correspondence

* Section 1 (`dipa_algorithm_revised_final.tex:197-240`, `eqn-det`, `eq-DS1`–`eq-DS3`)
* Section 3 (`dipa_algorithm_revised_final.tex:268-281, 343-359`)
-/

public section

namespace Papers.arxiv_1503_01815

open Matrix SimpleGraph Finset

section MatrixProperties

variable {ι : Type*} [Fintype ι]

/-- Definition 1 (`dipa_algorithm_revised_final.tex:268-281`): a square real matrix `A` has
property `S_c` if `A i i ≥ 0` for all `i`, `A i j ≤ 0` for all `i ≠ j` (`A.IsZMatrix`), and every
column sums to zero (`Aᵀ *ᵥ 1 = 0`, equivalently `∀ j, ∑ i, A i j = 0`). -/
def IsPropertySc (A : Matrix ι ι ℝ) : Prop :=
  (∀ i : ι, 0 ≤ A i i) ∧ A.IsZMatrix ∧ ∀ j : ι, ∑ i : ι, A i j = 0

/-- Characterization of `IsPropertySc`. -/
theorem isPropertySc_iff {A : Matrix ι ι ℝ} :
    IsPropertySc A ↔ (∀ i : ι, 0 ≤ A i i) ∧ A.IsZMatrix ∧ ∀ j : ι, ∑ i : ι, A i j = 0 := by
  rfl

/-- Diagonal entries of a property-`S_c` matrix are nonnegative. -/
theorem IsPropertySc.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsPropertySc A) (i : ι) : 0 ≤ A i i :=
  (isPropertySc_iff.mp hA).1 i

/-- Off-diagonal entries of a property-`S_c` matrix are nonpositive. -/
theorem IsPropertySc.offDiag_nonpos {A : Matrix ι ι ℝ} (hA : IsPropertySc A)
    {i j : ι} (hij : i ≠ j) : A i j ≤ 0 :=
  (isPropertySc_iff.mp hA).2.1.offDiag_nonpos hij

/-- Every column of a property-`S_c` matrix sums to zero. -/
theorem IsPropertySc.sum_col {A : Matrix ι ι ℝ} (hA : IsPropertySc A) (j : ι) :
    ∑ i : ι, A i j = 0 :=
  (isPropertySc_iff.mp hA).2.2 j

/-- Column-sum condition in `1 ᵥ* A = 0` form for `IsPropertySc`. -/
theorem IsPropertySc.one_vecMul {A : Matrix ι ι ℝ} (hA : IsPropertySc A) : 1 ᵥ* A = 0 := by
  ext j
  simp [Matrix.vecMul, dotProduct, hA.sum_col j]

/-- Transpose-vector condition `Aᵀ *ᵥ 1 = 0` for `IsPropertySc`. -/
theorem IsPropertySc.transpose_mulVec_one {A : Matrix ι ι ℝ} (hA : IsPropertySc A) :
    Aᵀ *ᵥ 1 = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, hA.sum_col i]

/-- Definition 2 (`dipa_algorithm_revised_final.tex:343-355`): a square real matrix `A` has
property `S_r` if `A i i ≥ 0` for all `i`, `A i j ≤ 0` for all `i ≠ j`, and every row sums to zero
(`A *ᵥ 1 = 0`). -/
def IsPropertySr (A : Matrix ι ι ℝ) : Prop :=
  (∀ i : ι, 0 ≤ A i i) ∧ A.IsZMatrix ∧ ∀ i : ι, ∑ j : ι, A i j = 0

/-- Characterization of `IsPropertySr`. -/
theorem isPropertySr_iff {A : Matrix ι ι ℝ} :
    IsPropertySr A ↔ (∀ i : ι, 0 ≤ A i i) ∧ A.IsZMatrix ∧ ∀ i : ι, ∑ j : ι, A i j = 0 := by
  rfl

/-- `A` has property `S_r` if and only if `Aᵀ` has property `S_c`. -/
theorem isPropertySr_iff_transpose_isPropertySc {A : Matrix ι ι ℝ} :
    IsPropertySr A ↔ IsPropertySc Aᵀ := by
  simp [isPropertySr_iff, isPropertySc_iff, Matrix.isZMatrix_transpose_iff]

/-- `Aᵀ` has property `S_r` if and only if `A` has property `S_c`. -/
theorem isPropertySc_iff_transpose_isPropertySr {A : Matrix ι ι ℝ} :
    IsPropertySc A ↔ IsPropertySr Aᵀ := by
  rw [isPropertySr_iff_transpose_isPropertySc, Matrix.transpose_transpose]

/-- Diagonal entries of a property-`S_r` matrix are nonnegative. -/
theorem IsPropertySr.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsPropertySr A) (i : ι) : 0 ≤ A i i :=
  (isPropertySr_iff.mp hA).1 i

/-- Off-diagonal entries of a property-`S_r` matrix are nonpositive. -/
theorem IsPropertySr.offDiag_nonpos {A : Matrix ι ι ℝ} (hA : IsPropertySr A)
    {i j : ι} (hij : i ≠ j) : A i j ≤ 0 :=
  (isPropertySr_iff.mp hA).2.1.offDiag_nonpos hij

/-- Every row of a property-`S_r` matrix sums to zero. -/
theorem IsPropertySr.sum_row {A : Matrix ι ι ℝ} (hA : IsPropertySr A) (i : ι) :
    ∑ j : ι, A i j = 0 :=
  (isPropertySr_iff.mp hA).2.2 i

/-- Row-sum condition in `A *ᵥ 1 = 0` form for `IsPropertySr`. -/
theorem IsPropertySr.mulVec_one {A : Matrix ι ι ℝ} (hA : IsPropertySr A) : A *ᵥ 1 = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, hA.sum_row i]

/-- Weak property `S_c` (`0 ≤ A i i`, `A.IsZMatrix`, and `0 ≤ ∑ i, A i j`), preserved under
standard unpatched Gaussian elimination even when a zero pivot is skipped. -/
def IsWeakPropertySc (A : Matrix ι ι ℝ) : Prop :=
  (∀ i : ι, 0 ≤ A i i) ∧ A.IsZMatrix ∧ ∀ j : ι, 0 ≤ ∑ i : ι, A i j

/-- Characterization of `IsWeakPropertySc`. -/
theorem isWeakPropertySc_iff {A : Matrix ι ι ℝ} :
    IsWeakPropertySc A ↔ (∀ i : ι, 0 ≤ A i i) ∧ A.IsZMatrix ∧ ∀ j : ι, 0 ≤ ∑ i : ι, A i j := by
  rfl

/-- Every `S_c` matrix satisfies `IsWeakPropertySc`. -/
theorem IsPropertySc.isWeakPropertySc {A : Matrix ι ι ℝ} (hA : IsPropertySc A) :
    IsWeakPropertySc A :=
  isWeakPropertySc_iff.mpr ⟨hA.diag_nonneg, (isPropertySc_iff.mp hA).2.1,
    fun j ↦ le_of_eq (hA.sum_col j).symm⟩

section StochasticConnection

variable [DecidableEq ι]

/-- If `P` is column stochastic, then `1 - P` has property `S_c`. -/
theorem one_sub_isPropertySc_of_mem_colStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ ι) : IsPropertySc (1 - P) := by
  rw [isPropertySc_iff]
  refine ⟨fun i ↦ ?_, Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.sub_apply, Matrix.one_apply_eq]
    linarith [Matrix.le_one_of_mem_colStochastic (i := i) (j := i) hP]
  · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, neg_nonpos]
    exact Matrix.nonneg_of_mem_colStochastic hP
  · simp [Finset.sum_sub_distrib, Matrix.one_apply, Matrix.sum_col_of_mem_colStochastic hP]

/-- If `P` is row stochastic, then `1 - P` has property `S_r`. -/
theorem one_sub_isPropertySr_of_mem_rowStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) : IsPropertySr (1 - P) := by
  rw [isPropertySr_iff_transpose_isPropertySc, Matrix.transpose_sub, Matrix.transpose_one]
  exact one_sub_isPropertySc_of_mem_colStochastic
    (Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP)

/-- If `P` is doubly stochastic, then `1 - P` has both property `S_c` and property `S_r`. -/
theorem one_sub_isPropertySc_and_isPropertySr_of_mem_doublyStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ doublyStochastic ℝ ι) : IsPropertySc (1 - P) ∧ IsPropertySr (1 - P) := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic] at hP
  exact ⟨one_sub_isPropertySc_of_mem_colStochastic hP.2,
    one_sub_isPropertySr_of_mem_rowStochastic hP.1⟩

end StochasticConnection

end MatrixProperties

section LUFactorizationDefs

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Standard LU factorization with unit lower triangular `L` and upper triangular `U`. -/
def IsUnitLowerUpperFactor (A L U : Matrix ι ι ℝ) : Prop :=
  L.IsLowerUnitriangular ∧ U.IsUpperTriangular ∧ A = L * U

/-- Characterization of `IsUnitLowerUpperFactor`. -/
theorem isUnitLowerUpperFactor_iff {A L U : Matrix ι ι ℝ} :
    IsUnitLowerUpperFactor A L U ↔ L.IsLowerUnitriangular ∧ U.IsUpperTriangular ∧ A = L * U := by
  rfl

/-- Transpose-LU factorization with lower triangular `L` and unit upper triangular `U`,
corresponding to Corollary 3 (`dipa_algorithm_revised_final.tex:357-359`). -/
def IsLowerUnitUpperFactor (A L U : Matrix ι ι ℝ) : Prop :=
  L.IsLowerTriangular ∧ U.IsUpperUnitriangular ∧ A = L * U

/-- Characterization of `IsLowerUnitUpperFactor`. -/
theorem isLowerUnitUpperFactor_iff {A L U : Matrix ι ι ℝ} :
    IsLowerUnitUpperFactor A L U ↔ L.IsLowerTriangular ∧ U.IsUpperUnitriangular ∧ A = L * U := by
  rfl

/-- Transposition swaps the two LU conventions `IsLowerUnitUpperFactor` and
`IsUnitLowerUpperFactor`. -/
theorem isLowerUnitUpperFactor_iff_transpose {A L U : Matrix ι ι ℝ} :
    IsLowerUnitUpperFactor A L U ↔ IsUnitLowerUpperFactor Aᵀ Uᵀ Lᵀ := by
  simp only [isLowerUnitUpperFactor_iff, isUnitLowerUpperFactor_iff,
    Matrix.isUpperTriangular_transpose_iff]
  rw [← Matrix.isUpperUnitriangular_transpose_iff (M := Uᵀ), Matrix.transpose_transpose]
  constructor
  · rintro ⟨hL, hU, hA⟩
    exact ⟨hU, hL, by rw [hA, Matrix.transpose_mul]⟩
  · rintro ⟨hU, hL, hA⟩
    refine ⟨hL, hU, ?_⟩
    rw [← Matrix.transpose_transpose A, hA, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]

end LUFactorizationDefs

section GraphProblemDefs

/-- The directed-arc transition matrix `P(x)` associated to a vector `x : G.Dart → ℝ` on a simple
undirected graph `G` (`dipa_algorithm_revised_final.tex:200`), with `(i, j)`-entry `x d` if
`G.Adj i j` (for `d = ⟨(i, j), h⟩`) and `0` otherwise. -/
noncomputable def dartMatrix {V : Type*} (G : SimpleGraph V) (x : G.Dart → ℝ) : Matrix V V ℝ :=
  let := Classical.decRel G.Adj
  Matrix.of fun i j ↦ if h : G.Adj i j then x ⟨(i, j), h⟩ else 0

/-- Entrywise evaluation of `dartMatrix` on an adjacent pair. -/
@[simp]
theorem dartMatrix_apply_of_adj {V : Type*} {G : SimpleGraph V} (x : G.Dart → ℝ)
    {i j : V} (h : G.Adj i j) : dartMatrix G x i j = x ⟨(i, j), h⟩ := by
  unfold dartMatrix
  simp [h]

/-- Entrywise evaluation of `dartMatrix` on a non-adjacent pair. -/
@[simp]
theorem dartMatrix_apply_of_not_adj {V : Type*} {G : SimpleGraph V} (x : G.Dart → ℝ)
    {i j : V} (h : ¬G.Adj i j) : dartMatrix G x i j = 0 := by
  unfold dartMatrix
  simp [h]

/-- Diagonal entries of `dartMatrix` vanish because `G` is loopless. -/
theorem dartMatrix_diag {V : Type*} (G : SimpleGraph V) (x : G.Dart → ℝ) (i : V) :
    dartMatrix G x i i = 0 :=
  dartMatrix_apply_of_not_adj x (G.loopless.irrefl i)

/-- Transposing `dartMatrix G x` swaps every dart `d` with its reverse twin `d.symm`. -/
@[simp]
theorem dartMatrix_transpose {V : Type*} (G : SimpleGraph V) (x : G.Dart → ℝ) :
    (dartMatrix G x)ᵀ = dartMatrix G (fun d ↦ x d.symm) := by
  ext i j
  by_cases h : G.Adj i j
  · simp [Matrix.transpose_apply, h, h.symm]
  · simp [Matrix.transpose_apply, h, mt (fun h' : G.Adj j i ↦ h'.symm) h]

private lemma dartMatrix_eq_sum_filter_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.Dart → ℝ) (i j : V) :
    dartMatrix G x i j =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i), if d.snd = j then x d else 0 := by
  by_cases h : G.Adj i j
  · rw [dartMatrix_apply_of_adj x h, Finset.sum_eq_single ⟨(i, j), h⟩]
    · simp
    · intro d _ hd
      have hne : d.fst ≠ i ∨ d.snd ≠ j := by
        by_contra hcon
        push Not at hcon
        exact hd (SimpleGraph.Dart.ext _ _ (Prod.ext hcon.1 hcon.2))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      aesop
    · intro hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact absurd trivial hnot
  · rw [dartMatrix_apply_of_not_adj x h]
    symm
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ite_eq_right_iff.mpr fun hdsnd ↦ ?_
    exact (h (hd ▸ hdsnd ▸ d.adj)).elim

private lemma dartMatrix_eq_sum_filter_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.Dart → ℝ) (i j : V) :
    dartMatrix G x i j =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd = j), if d.fst = i then x d else 0 := by
  by_cases h : G.Adj i j
  · rw [dartMatrix_apply_of_adj x h, Finset.sum_eq_single ⟨(i, j), h⟩]
    · simp
    · intro d _ hd
      have hne : d.fst ≠ i ∨ d.snd ≠ j := by
        by_contra hcon
        push Not at hcon
        exact hd (SimpleGraph.Dart.ext _ _ (Prod.ext hcon.1 hcon.2))
      aesop
    · intro hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact absurd trivial hnot
  · rw [dartMatrix_apply_of_not_adj x h]
    symm
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ite_eq_right_iff.mpr fun hdfst ↦ ?_
    exact (h (hdfst ▸ hd ▸ d.adj)).elim

private lemma sum_row_dartMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : G.Dart → ℝ) (i : V) :
    ∑ j : V, dartMatrix G x i j = ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i), x d := by
  simp_rw [dartMatrix_eq_sum_filter_fst]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

private lemma sum_col_dartMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : G.Dart → ℝ) (j : V) :
    ∑ i : V, dartMatrix G x i j = ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd = j), x d := by
  simp_rw [dartMatrix_eq_sum_filter_snd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

/-- Stochastic feasibility set (`eqn-det`, `dipa_algorithm_revised_final.tex:206`): `x ≥ 0` and
`dartMatrix G x ∈ Matrix.rowStochastic ℝ V`. -/
def stochasticFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Set (G.Dart → ℝ) :=
  {x | (∀ d : G.Dart, 0 ≤ x d) ∧ dartMatrix G x ∈ Matrix.rowStochastic ℝ V}

/-- Membership characterization for `stochasticFeasible` via `Matrix.rowStochastic`. -/
theorem mem_stochasticFeasible_iff_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : G.Dart → ℝ} :
    x ∈ stochasticFeasible G ↔
      (∀ d : G.Dart, 0 ≤ x d) ∧ dartMatrix G x ∈ Matrix.rowStochastic ℝ V := by
  rfl

/-- Membership characterization for `stochasticFeasible` in terms of outgoing dart sums. -/
theorem mem_stochasticFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : G.Dart → ℝ} :
    x ∈ stochasticFeasible G ↔
      (∀ d : G.Dart, 0 ≤ x d) ∧
        ∀ i : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i), x d = 1 := by
  rw [mem_stochasticFeasible_iff_rowStochastic, Matrix.mem_rowStochastic_iff_sum]
  refine and_congr_right fun hx ↦ ?_
  have hnn : ∀ i j : V, 0 ≤ dartMatrix G x i j := fun i j ↦ by
    by_cases hij : G.Adj i j
    · simp [hij, hx]
    · simp [hij]
  simp only [hnn, implies_true, true_and]
  exact forall_congr' fun i ↦ by rw [sum_row_dartMatrix G x i]

/-- Doubly stochastic feasibility set (`eq-DS1`–`eq-DS3`,
`dipa_algorithm_revised_final.tex:227-229`): `x ≥ 0` and
`dartMatrix G x ∈ doublyStochastic ℝ V`. -/
def doublyStochasticFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Set (G.Dart → ℝ) :=
  {x | (∀ d : G.Dart, 0 ≤ x d) ∧ dartMatrix G x ∈ doublyStochastic ℝ V}

/-- Membership characterization for `doublyStochasticFeasible` via `doublyStochastic`. -/
theorem mem_doublyStochasticFeasible_iff_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : G.Dart → ℝ} :
    x ∈ doublyStochasticFeasible G ↔
      (∀ d : G.Dart, 0 ≤ x d) ∧ dartMatrix G x ∈ doublyStochastic ℝ V := by
  rfl

/-- Membership characterization for `doublyStochasticFeasible` matching (`eq-DS1`)–(`eq-DS3`). -/
theorem mem_doublyStochasticFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : G.Dart → ℝ} :
    x ∈ doublyStochasticFeasible G ↔
      (∀ d : G.Dart, 0 ≤ x d) ∧
        (∀ i : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i), x d = 1) ∧
          ∀ j : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd = j), x d = 1 := by
  rw [mem_doublyStochasticFeasible_iff_doublyStochastic,
    mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  refine and_congr_right fun hx ↦ ?_
  have hnn : ∀ i j : V, 0 ≤ dartMatrix G x i j := fun i j ↦ by
    by_cases hij : G.Adj i j
    · simp [hij, hx]
    · simp [hij]
  simp only [hnn, implies_true, true_and]
  exact and_congr (forall_congr' fun i ↦ by rw [sum_row_dartMatrix G x i])
    (forall_congr' fun j ↦ by rw [sum_col_dartMatrix G x j])

/-- Reversing every dart preserves `doublyStochasticFeasible`. -/
theorem symm_mem_doublyStochasticFeasible_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : G.Dart → ℝ} :
    (fun d : G.Dart ↦ x d.symm) ∈ doublyStochasticFeasible G ↔ x ∈ doublyStochasticFeasible G := by
  simp only [mem_doublyStochasticFeasible_iff_doublyStochastic, ← dartMatrix_transpose,
    transpose_mem_doublyStochastic_iff]
  refine and_congr_left fun _ ↦ ?_
  exact ⟨fun h d ↦ by simpa using h d.symm, fun h d ↦ h d.symm⟩

/-- The rank-one-shifted determinant objective `f(P) = -det(I - P + (1 / n) e e^T)`
from (`eqn-det`, `dipa_algorithm_revised_final.tex:205`). -/
noncomputable def rankOneShiftDetObj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -((1 - P + (1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)).det)

/-- Negating `rankOneShiftDetObj P` recovers the determinant of the rank-one-shifted matrix. -/
theorem neg_rankOneShiftDetObj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    -rankOneShiftDetObj P =
      (1 - P + (1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)).det := by
  simp [rankOneShiftDetObj]

/-- The leading principal minor objective `f(P) = -det(M)`
(`dipa_algorithm_revised_final.tex:211, 231`), where `M` is the leading `(n - 1) × (n - 1)`
principal submatrix of `I - P`. -/
noncomputable def leadingMinorObj {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  -(((1 - P).submatrix Fin.castSucc Fin.castSucc).det)

/-- Negating `leadingMinorObj P` recovers the leading `m × m` principal minor of `1 - P`. -/
theorem neg_leadingMinorObj {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    -leadingMinorObj P = ((1 - P).submatrix Fin.castSucc Fin.castSucc).det := by
  simp [leadingMinorObj]

/-- `leadingMinorObj P` equals minus the `principalMinor` of `1 - P` on `{Fin.last m}ᶜ`. -/
theorem leadingMinorObj_eq_neg_principalMinor {m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    leadingMinorObj P = -((1 - P).principalMinor ({Fin.last m}ᶜ)) := by
  apply neg_inj.mp
  rw [neg_leadingMinorObj, neg_neg, Matrix.principalMinor_def]
  let e : Fin m ≃ ({Fin.last m}ᶜ : Finset (Fin (m + 1))) :=
    { toFun := fun i ↦ ⟨i.castSucc, Finset.mem_compl.mpr (by simp)⟩
      invFun := fun i ↦ i.1.castPred (by simpa using Finset.mem_compl.mp i.2)
      left_inv := fun i ↦ Fin.castPred_castSucc
      right_inv := fun i ↦ Subtype.ext (Fin.castSucc_castPred i.1 _) }
  rw [← Matrix.det_submatrix_equiv_self e ((1 - P).submatrix Subtype.val Subtype.val),
    Matrix.submatrix_submatrix]
  rfl

end GraphProblemDefs

end Papers.arxiv_1503_01815
