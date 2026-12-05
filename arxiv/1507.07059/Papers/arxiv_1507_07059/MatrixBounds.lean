module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1507_07059.MatrixDefs

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Two-Sided Pairwise Spectral Radius Bounds and Sufficiency Criteria

This module establishes the quadratic-root and positive-eigenvector infrastructure, the two-sided
pairwise spectral bounds (`\label{eq25}` of `\label{T2}`), and the sufficiency of conditions (i)
and (ii) in Section 2 of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp upper and lower bounds for
the spectral radius of a nonnegative irreducible matrix and its applications*
(`arXiv:1507.07059v1`).

## Main declarations

- **Quadratic-root and eigenvector infrastructure**:
  `Papers.arxiv_1507_07059.le_diagShiftPairBound_iff`,
  `Papers.arxiv_1507_07059.diagShiftPairBound_le_iff`,
  `Papers.arxiv_1507_07059.diagShiftPairBound_eq_of_mul_eq`,
  `Papers.arxiv_1507_07059.outNbrs`,
  `Papers.arxiv_1507_07059.conj_diag_mulVec_apply`,
  `Papers.arxiv_1507_07059.exists_pos_eigenvector_conj`,
  `Papers.arxiv_1507_07059.row_sum_le_mul_div_iff`,
  `Papers.arxiv_1507_07059.mul_div_le_row_sum_iff`.
- **Two-sided pairwise bounds (`\label{T2}`, `\label{eq25}`)**:
  `Papers.arxiv_1507_07059.realSpectralRadius_le_max_diagShiftPairBound`,
  `Papers.arxiv_1507_07059.min_diagShiftPairBound_le_realSpectralRadius`,
  `Papers.arxiv_1507_07059.diagShiftPairBound_mem_Icc`,
  `Papers.arxiv_1507_07059.diagShiftPairBound_self`.
- **Sufficiency of constant and bipartite balance conditions**:
  `Papers.arxiv_1507_07059.exists_realSpectralRadius_eq_of_const_shift`,
  `Papers.arxiv_1507_07059.exists_realSpectralRadius_eq_of_hasBipartiteDiagBalance`.

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Section 2):
  - `\label{T2}` (`\label{eq25}`):
    `Papers.arxiv_1507_07059.min_diagShiftPairBound_le_realSpectralRadius`,
    `Papers.arxiv_1507_07059.realSpectralRadius_le_max_diagShiftPairBound`.

## Formalization notes

None for the inequalities and sufficiency statements in this module; see
`README.md#formalization-notes` for the necessity remarks in `\label{T2}` and `\label{cor26}`.
-/

public section

namespace Papers.arxiv_1507_07059

open Matrix
open scoped Matrix

section SharedInfra

private lemma diagShift_quad_root_le_iff {a b c x : ℝ} (hc : 0 ≤ c) (hxa : a ≤ x) (hxb : b ≤ x) :
    x ≤ (a + b + Real.sqrt ((a - b) ^ 2 + 4 * c)) / 2 ↔ (x - a) * (x - b) ≤ c := by
  have hdisc : 0 ≤ (a - b) ^ 2 + 4 * c := by positivity
  have h2x : 0 ≤ 2 * x - (a + b) := by linarith
  have hsq : (2 * x - (a + b)) ^ 2 - ((a - b) ^ 2 + 4 * c) = 4 * ((x - a) * (x - b) - c) := by
    ring
  constructor
  · intro h
    have h1 : 2 * x - (a + b) ≤ Real.sqrt ((a - b) ^ 2 + 4 * c) := by linarith
    have h2 : (2 * x - (a + b)) ^ 2 ≤ (Real.sqrt ((a - b) ^ 2 + 4 * c)) ^ 2 :=
      pow_le_pow_left₀ h2x h1 2
    rw [Real.sq_sqrt hdisc] at h2
    linarith
  · intro h
    have h2 : (2 * x - (a + b)) ^ 2 ≤ (a - b) ^ 2 + 4 * c := by linarith
    have h1 : 2 * x - (a + b) ≤ Real.sqrt ((a - b) ^ 2 + 4 * c) := by
      rw [← Real.sqrt_sq h2x]
      exact Real.sqrt_le_sqrt h2
    linarith

private lemma diagShift_le_quad_root_iff {a b c x : ℝ} (hc : 0 ≤ c) (hxa : a ≤ x) (hxb : b ≤ x) :
    (a + b + Real.sqrt ((a - b) ^ 2 + 4 * c)) / 2 ≤ x ↔ c ≤ (x - a) * (x - b) := by
  have hdisc : 0 ≤ (a - b) ^ 2 + 4 * c := by positivity
  have h2x : 0 ≤ 2 * x - (a + b) := by linarith
  have hsq : (2 * x - (a + b)) ^ 2 - ((a - b) ^ 2 + 4 * c) = 4 * ((x - a) * (x - b) - c) := by
    ring
  constructor
  · intro h
    have h1 : Real.sqrt ((a - b) ^ 2 + 4 * c) ≤ 2 * x - (a + b) := by linarith
    have h2 : (Real.sqrt ((a - b) ^ 2 + 4 * c)) ^ 2 ≤ (2 * x - (a + b)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt hdisc] at h2
    linarith
  · intro h
    have h2 : (a - b) ^ 2 + 4 * c ≤ (2 * x - (a + b)) ^ 2 := by linarith
    have h1 : Real.sqrt ((a - b) ^ 2 + 4 * c) ≤ 2 * x - (a + b) := by
      rw [← Real.sqrt_sq h2x]
      exact Real.sqrt_le_sqrt h2
    linarith

/-- Upper-bound equivalence for `diagShiftPairBound`: for an irreducible matrix `A` and
`t i, t j ≤ x`, `x ≤ f(i, j)` iff `(x - t i) * (x - t j) ≤ (s_i / r_i) * (s_j / r_j)`. -/
theorem le_diagShiftPairBound_iff {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) {t : V → ℝ} {i j : V} {x : ℝ}
    (hti : t i ≤ x) (htj : t j ≤ x) :
    x ≤ diagShiftPairBound A t i j ↔
      (x - t i) * (x - t j) ≤
        (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) := by
  have hri := rowSum_pos_of_isIrreducible hA i
  have hrj := rowSum_pos_of_isIrreducible hA j
  have hsi := secondRowSum_pos_of_isIrreducible hA i
  have hsj := secondRowSum_pos_of_isIrreducible hA j
  have hc : 0 ≤ (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) := by positivity
  rw [diagShiftPairBound_def]
  have hrw : 4 * (secondRowSum A i * secondRowSum A j) / (A.rowSum i * A.rowSum j) =
      4 * ((secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j)) := by ring
  rw [hrw]
  exact diagShift_quad_root_le_iff hc hti htj

/-- Lower-bound equivalence for `diagShiftPairBound`: for an irreducible matrix `A` and
`t i, t j ≤ x`, `f(i, j) ≤ x` iff `(s_i / r_i) * (s_j / r_j) ≤ (x - t i) * (x - t j)`. -/
theorem diagShiftPairBound_le_iff {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) {t : V → ℝ} {i j : V} {x : ℝ}
    (hti : t i ≤ x) (htj : t j ≤ x) :
    diagShiftPairBound A t i j ≤ x ↔
      (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) ≤
        (x - t i) * (x - t j) := by
  have hri := rowSum_pos_of_isIrreducible hA i
  have hrj := rowSum_pos_of_isIrreducible hA j
  have hsi := secondRowSum_pos_of_isIrreducible hA i
  have hsj := secondRowSum_pos_of_isIrreducible hA j
  have hc : 0 ≤ (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) := by positivity
  rw [diagShiftPairBound_def]
  have hrw : 4 * (secondRowSum A i * secondRowSum A j) / (A.rowSum i * A.rowSum j) =
      4 * ((secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j)) := by ring
  rw [hrw]
  exact diagShift_le_quad_root_iff hc hti htj

/-- Equality criterion for `diagShiftPairBound` when
`(x - t i) * (x - t j) = (s_i / r_i) * (s_j / r_j)` and `t i, t j ≤ x`. -/
theorem diagShiftPairBound_eq_of_mul_eq {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) {t : V → ℝ} {i j : V} {x : ℝ}
    (hti : t i ≤ x) (htj : t j ≤ x)
    (hmul : (x - t i) * (x - t j) =
      (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j)) :
    diagShiftPairBound A t i j = x :=
  le_antisymm ((diagShiftPairBound_le_iff hA hti htj).mpr hmul.ge)
    ((le_diagShiftPairBound_iff hA hti htj).mpr hmul.le)

section OutNbrs

variable {V : Type*} [Fintype V]

/-- Out-neighborhood finset `{k | A i k ≠ 0}` of a vertex `i` in `A`. -/
noncomputable def outNbrs (A : Matrix V V ℝ) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun k : V ↦ A i k ≠ 0

/-- Definitional unfolding of `outNbrs`. -/
lemma outNbrs_def (A : Matrix V V ℝ) (i : V)
    [DecidablePred fun k : V ↦ A i k ≠ 0] :
    outNbrs A i = Finset.univ.filter fun k : V ↦ A i k ≠ 0 := by
  classical
  unfold outNbrs
  congr 1

/-- Membership characterization of `outNbrs`. -/
@[simp, grind =]
theorem mem_outNbrs {A : Matrix V V ℝ} {i k : V} : k ∈ outNbrs A i ↔ A i k ≠ 0 := by
  classical simp [outNbrs]

/-- In an irreducible matrix on a nonempty finite type, every vertex has a nonempty
out-neighborhood. -/
theorem outNbrs_nonempty_of_isIrreducible {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    (i : V) : (outNbrs A i).Nonempty := by
  obtain ⟨j, hij⟩ := exists_pos_out_of_isIrreducible hA i
  exact ⟨j, mem_outNbrs.mpr hij.ne'⟩

end OutNbrs

variable {V : Type*} [Fintype V]

/-- Row-wise evaluation of the similarity-transformed matrix `R⁻¹ (A + diag t) R` on a vector `x`.
-/
theorem conj_diag_mulVec_apply [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    (hdiag : ∀ i, A i i = 0) (t : V → ℝ) (x : V → ℝ) (i : V) :
    ((diagonal (fun k ↦ (A.rowSum k)⁻¹) * (A + diagonal t) * diagonal A.rowSum) *ᵥ x) i =
      t i * x i + (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i := by
  have hri : A.rowSum i ≠ 0 := (rowSum_pos_of_isIrreducible hA i).ne'
  simp only [mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, Matrix.add_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hsum :
      ∑ k : V, (A.rowSum i)⁻¹ * (A i k + if i = k then t i else 0) * A.rowSum k * x k =
        (∑ k : V, (A.rowSum i)⁻¹ * (A i k * A.rowSum k * x k)) +
          ∑ k : V, if i = k then t i * x k else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : i = k
    · subst h
      simp only [↓reduceIte, hdiag i, zero_add, zero_mul, mul_zero]
      field_simp [hri]
    · simp only [h, ↓reduceIte, add_zero]
      ring
  rw [hsum, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, div_eq_inv_mul, add_comm]

/-- Existence of a positive eigenvector `x` of `R⁻¹ (A + diag t) R` for eigenvalue
`ρ = (A + diag t).realSpectralRadius`, yielding the coordinate equations
`(ρ - t i) * x i = (∑ k, A i k * r_k * x k) / r_i` and `t i < ρ`. -/
theorem exists_pos_eigenvector_conj [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) {t : V → ℝ} (ht : ∀ i, 0 ≤ t i) :
    ∃ x : V → ℝ, (∀ i, 0 < x i) ∧
      (∀ i, t i < (A + diagonal t).realSpectralRadius) ∧
      (∀ i, ((A + diagonal t).realSpectralRadius - t i) * x i =
        (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i) := by
  set B := A + diagonal t
  have hB_irr : B.IsIrreducible := isIrreducible_add_diagonal_nonneg hA ht
  have hr_pos : ∀ i, 0 < A.rowSum i := rowSum_pos_of_isIrreducible hA
  set C := diagonal (fun k ↦ (A.rowSum k)⁻¹) * B * diagonal A.rowSum
  have hC_irr : C.IsIrreducible := isIrreducible_conj_diagonal hB_irr hr_pos
  obtain ⟨ρ, _, x, hx_pos, hCx⟩ := hC_irr.exists_mulVec_eq_smul
  have hρ_eq : B.realSpectralRadius = ρ := by
    rw [← realSpectralRadius_conj_diagonal hr_pos]
    exact realSpectralRadius_eq_of_mulVec_eq_smul hC_irr.nonneg hx_pos hCx
  have heq : ∀ i, (B.realSpectralRadius - t i) * x i =
      (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i := fun i ↦ by
    have hi := congrFun hCx i
    rw [conj_diag_mulVec_apply hA hdiag t x i, Pi.smul_apply, smul_eq_mul, ← hρ_eq] at hi
    linarith
  have ht_lt : ∀ i, t i < B.realSpectralRadius := fun i ↦ by
    obtain ⟨j, hij⟩ := exists_pos_out_of_isIrreducible hA i
    have hsum_pos : 0 < ∑ k : V, A i k * A.rowSum k * x k :=
      Finset.sum_pos'
        (fun k _ ↦ mul_nonneg (mul_nonneg (hA.nonneg i k) (hr_pos k).le) (hx_pos k).le)
        ⟨j, Finset.mem_univ j, mul_pos (mul_pos hij (hr_pos j)) (hx_pos j)⟩
    have hprod_pos : 0 < (B.realSpectralRadius - t i) * x i := by
      rw [heq i]
      exact div_pos hsum_pos (hr_pos i)
    have hsub_pos : 0 < B.realSpectralRadius - t i :=
      pos_of_mul_pos_left hprod_pos (hx_pos i).le
    linarith
  exact ⟨x, hx_pos, ht_lt, heq⟩

/-- Upper sum bound on row `i` with equality characterization. -/
theorem row_sum_le_mul_div_iff {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    {x : V → ℝ} {i : V} {M : ℝ} (hM : ∀ k, A i k ≠ 0 → x k ≤ M) :
    (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i ≤ M * (secondRowSum A i / A.rowSum i) ∧
      ((∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i = M * (secondRowSum A i / A.rowSum i) ↔
        ∀ k, A i k ≠ 0 → x k = M) := by
  have hri : 0 < A.rowSum i := rowSum_pos_of_isIrreducible hA i
  have hterm : ∀ k ∈ Finset.univ, A i k * A.rowSum k * x k ≤ M * (A i k * A.rowSum k) := by
    intro k _
    by_cases h0 : A i k = 0
    · simp [h0]
    · have hpos : 0 < A i k * A.rowSum k :=
        mul_pos ((hA.nonneg i k).lt_of_ne' h0) (rowSum_pos_of_isIrreducible hA k)
      nlinarith [hM k h0]
  have hsum_le : ∑ k : V, A i k * A.rowSum k * x k ≤ M * secondRowSum A i := by
    rw [secondRowSum_def, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hri.le
  · rw [← mul_div_assoc, div_left_inj₀ hri.ne', secondRowSum_def,
      Finset.mul_sum, Finset.sum_eq_sum_iff_of_le hterm]
    constructor
    · intro heq k hk
      have hpos : 0 < A i k * A.rowSum k :=
        mul_pos ((hA.nonneg i k).lt_of_ne' hk) (rowSum_pos_of_isIrreducible hA k)
      have := heq k (Finset.mem_univ k)
      nlinarith
    · intro heq k _
      by_cases h0 : A i k = 0
      · simp [h0]
      · rw [heq k h0]; ring

/-- Lower sum bound on row `i` with equality characterization. -/
theorem mul_div_le_row_sum_iff {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    {x : V → ℝ} {i : V} {m : ℝ} (hm : ∀ k, A i k ≠ 0 → m ≤ x k) :
    m * (secondRowSum A i / A.rowSum i) ≤ (∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i ∧
      ((∑ k : V, A i k * A.rowSum k * x k) / A.rowSum i = m * (secondRowSum A i / A.rowSum i) ↔
        ∀ k, A i k ≠ 0 → x k = m) := by
  have hri : 0 < A.rowSum i := rowSum_pos_of_isIrreducible hA i
  have hterm : ∀ k ∈ Finset.univ, m * (A i k * A.rowSum k) ≤ A i k * A.rowSum k * x k := by
    intro k _
    by_cases h0 : A i k = 0
    · simp [h0]
    · have hpos : 0 < A i k * A.rowSum k :=
        mul_pos ((hA.nonneg i k).lt_of_ne' h0) (rowSum_pos_of_isIrreducible hA k)
      nlinarith [hm k h0]
  have hsum_le : m * secondRowSum A i ≤ ∑ k : V, A i k * A.rowSum k * x k := by
    rw [secondRowSum_def, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hri.le
  · rw [← mul_div_assoc, div_left_inj₀ hri.ne', secondRowSum_def,
      Finset.mul_sum, eq_comm, Finset.sum_eq_sum_iff_of_le hterm]
    constructor
    · intro heq k hk
      have hpos : 0 < A i k * A.rowSum k :=
        mul_pos ((hA.nonneg i k).lt_of_ne' hk) (rowSum_pos_of_isIrreducible hA k)
      have := heq k (Finset.mem_univ k)
      nlinarith
    · intro heq k _
      by_cases h0 : A i k = 0
      · simp [h0]
      · rw [heq k h0]; ring

end SharedInfra

/-! ### Two-sided pairwise bounds -/

section PairBounds

variable {V : Type*} [Fintype V]

/-- Pairwise spectral bound upper inequality: for any nonnegative irreducible matrix `A` with zero
diagonal and diagonal shift `t ≥ 0`,
`ρ(A + diag t) ≤ max { f(i, j) | A i j ≠ 0 }`. -/
theorem realSpectralRadius_le_max_diagShiftPairBound [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0)
    {t : V → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (A + diagonal t).realSpectralRadius ≤
      (nonzeroEntryPairs A).sup' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
        fun p ↦ diagShiftPairBound A t p.1 p.2 := by
  set B := A + diagonal t
  obtain ⟨x, hx_pos, ht_lt, heq⟩ := exists_pos_eigenvector_conj hA hdiag ht
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨q, hq_mem, hq_max⟩ :=
    Finset.exists_max_image (outNbrs A p) x (outNbrs_nonempty_of_isIrreducible hA p)
  have hapq : A p q ≠ 0 := mem_outNbrs.mp hq_mem
  have hxp_pos : 0 < x p := hx_pos p
  have hxq_pos : 0 < x q := hx_pos q
  have hrp_pos : 0 < A.rowSum p := rowSum_pos_of_isIrreducible hA p
  have hrq_pos : 0 < A.rowSum q := rowSum_pos_of_isIrreducible hA q
  have hsp_pos : 0 < secondRowSum A p := secondRowSum_pos_of_isIrreducible hA p
  have hsq_pos : 0 < secondRowSum A q := secondRowSum_pos_of_isIrreducible hA q
  have h1 : (B.realSpectralRadius - t p) * x p ≤ x q * (secondRowSum A p / A.rowSum p) := by
    rw [heq p]
    exact (row_sum_le_mul_div_iff hA (fun k hk ↦ hq_max k (mem_outNbrs.mpr hk))).1
  have h2 : (B.realSpectralRadius - t q) * x q ≤ x p * (secondRowSum A q / A.rowSum q) := by
    rw [heq q]
    exact (row_sum_le_mul_div_iff hA (fun k _ ↦ hp_max k (Finset.mem_univ k))).1
  have hmul : (B.realSpectralRadius - t p) * (B.realSpectralRadius - t q) ≤
      (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) := by
    have h1' : B.realSpectralRadius - t p ≤ (x q / x p) * (secondRowSum A p / A.rowSum p) := by
      have := (le_div_iff₀ hxp_pos).mpr h1
      convert this using 1; ring
    have h2' : B.realSpectralRadius - t q ≤ (x p / x q) * (secondRowSum A q / A.rowSum q) := by
      have := (le_div_iff₀ hxq_pos).mpr h2
      convert this using 1; ring
    have hrhs1_nn : 0 ≤ (x q / x p) * (secondRowSum A p / A.rowSum p) := by positivity
    have hprod := mul_le_mul h1' h2' (sub_pos.mpr (ht_lt q)).le hrhs1_nn
    have hcancel :
        (x q / x p) * (secondRowSum A p / A.rowSum p) *
          ((x p / x q) * (secondRowSum A q / A.rowSum q)) =
          (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) := by
      field_simp [hxp_pos.ne', hxq_pos.ne', hrp_pos.ne', hrq_pos.ne']
    linarith
  have hle_pq : B.realSpectralRadius ≤ diagShiftPairBound A t p q :=
    (le_diagShiftPairBound_iff hA (ht_lt p).le (ht_lt q).le).mpr hmul
  have hmem : (p, q) ∈ nonzeroEntryPairs A := mem_nonzeroEntryPairs.mpr hapq
  exact hle_pq.trans (Finset.le_sup' (f := fun e : V × V ↦ diagShiftPairBound A t e.1 e.2) hmem)

/-- Pairwise spectral bound lower inequality: for any nonnegative irreducible matrix `A` with zero
diagonal and diagonal shift `t ≥ 0`,
`min { f(i, j) | A i j ≠ 0 } ≤ ρ(A + diag t)`. -/
theorem min_diagShiftPairBound_le_realSpectralRadius [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0)
    {t : V → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (nonzeroEntryPairs A).inf' (nonzeroEntryPairs_nonempty_of_isIrreducible hA)
      (fun p ↦ diagShiftPairBound A t p.1 p.2) ≤ (A + diagonal t).realSpectralRadius := by
  set B := A + diagonal t
  obtain ⟨x, hx_pos, ht_lt, heq⟩ := exists_pos_eigenvector_conj hA hdiag ht
  obtain ⟨p, _, hp_min⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨q, hq_mem, hq_min⟩ :=
    Finset.exists_min_image (outNbrs A p) x (outNbrs_nonempty_of_isIrreducible hA p)
  have hapq : A p q ≠ 0 := mem_outNbrs.mp hq_mem
  have hxp_pos : 0 < x p := hx_pos p
  have hxq_pos : 0 < x q := hx_pos q
  have hrp_pos : 0 < A.rowSum p := rowSum_pos_of_isIrreducible hA p
  have hrq_pos : 0 < A.rowSum q := rowSum_pos_of_isIrreducible hA q
  have hsp_pos : 0 < secondRowSum A p := secondRowSum_pos_of_isIrreducible hA p
  have hsq_pos : 0 < secondRowSum A q := secondRowSum_pos_of_isIrreducible hA q
  have h1 : x q * (secondRowSum A p / A.rowSum p) ≤ (B.realSpectralRadius - t p) * x p := by
    rw [heq p]
    exact (mul_div_le_row_sum_iff hA (fun k hk ↦ hq_min k (mem_outNbrs.mpr hk))).1
  have h2 : x p * (secondRowSum A q / A.rowSum q) ≤ (B.realSpectralRadius - t q) * x q := by
    rw [heq q]
    exact (mul_div_le_row_sum_iff hA (fun k _ ↦ hp_min k (Finset.mem_univ k))).1
  have hmul : (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) ≤
      (B.realSpectralRadius - t p) * (B.realSpectralRadius - t q) := by
    have h1' : (x q / x p) * (secondRowSum A p / A.rowSum p) ≤ B.realSpectralRadius - t p := by
      have := (div_le_iff₀ hxp_pos).mpr h1
      convert this using 1; ring
    have h2' : (x p / x q) * (secondRowSum A q / A.rowSum q) ≤ B.realSpectralRadius - t q := by
      have := (div_le_iff₀ hxq_pos).mpr h2
      convert this using 1; ring
    have hlhs2_nn : 0 ≤ (x p / x q) * (secondRowSum A q / A.rowSum q) := by positivity
    have hprod := mul_le_mul h1' h2' hlhs2_nn (sub_pos.mpr (ht_lt p)).le
    have hcancel :
        (x q / x p) * (secondRowSum A p / A.rowSum p) *
          ((x p / x q) * (secondRowSum A q / A.rowSum q)) =
          (secondRowSum A p / A.rowSum p) * (secondRowSum A q / A.rowSum q) := by
      field_simp [hxp_pos.ne', hxq_pos.ne', hrp_pos.ne', hrq_pos.ne']
    linarith
  have hge_pq : diagShiftPairBound A t p q ≤ B.realSpectralRadius :=
    (diagShiftPairBound_le_iff hA (ht_lt p).le (ht_lt q).le).mpr hmul
  have hmem : (p, q) ∈ nonzeroEntryPairs A := mem_nonzeroEntryPairs.mpr hapq
  exact (Finset.inf'_le (f := fun e : V × V ↦ diagShiftPairBound A t e.1 e.2) hmem).trans hge_pq

/-- Pointwise comparison `f(i, j) ∈ [min (t i + s_i/r_i, t j + s_j/r_j), max (...)]`. -/
theorem diagShiftPairBound_mem_Icc {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (t : V → ℝ) (i j : V) :
    min (t i + secondRowSum A i / A.rowSum i) (t j + secondRowSum A j / A.rowSum j) ≤
        diagShiftPairBound A t i j ∧
      diagShiftPairBound A t i j ≤
        max (t i + secondRowSum A i / A.rowSum i) (t j + secondRowSum A j / A.rowSum j) := by
  have hri := rowSum_pos_of_isIrreducible hA i
  have hrj := rowSum_pos_of_isIrreducible hA j
  have hsi := secondRowSum_pos_of_isIrreducible hA i
  have hsj := secondRowSum_pos_of_isIrreducible hA j
  have hxi : 0 < secondRowSum A i / A.rowSum i := div_pos hsi hri
  have hxj : 0 < secondRowSum A j / A.rowSum j := div_pos hsj hrj
  set yi := t i + secondRowSum A i / A.rowSum i
  set yj := t j + secondRowSum A j / A.rowSum j
  constructor
  · set m := min yi yj
    by_cases hm : max (t i) (t j) ≤ m
    · have hti : t i ≤ m := (le_max_left _ _).trans hm
      have htj : t j ≤ m := (le_max_right _ _).trans hm
      have hle_i : m - t i ≤ secondRowSum A i / A.rowSum i := by linarith [min_le_left yi yj]
      have hle_j : m - t j ≤ secondRowSum A j / A.rowSum j := by linarith [min_le_right yi yj]
      have hmul : (m - t i) * (m - t j) ≤
          (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) :=
        mul_le_mul hle_i hle_j (sub_nonneg.mpr htj) hxi.le
      exact (le_diagShiftPairBound_iff hA hti htj).mpr hmul
    · push Not at hm
      rw [diagShiftPairBound_def]
      have hsqrt_ge : |t i - t j| ≤
          Real.sqrt ((t i - t j) ^ 2 +
            4 * (secondRowSum A i * secondRowSum A j) / (A.rowSum i * A.rowSum j)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * (secondRowSum A i * secondRowSum A j) /
          (A.rowSum i * A.rowSum j) by positivity])
      have hmax_eq : max (t i) (t j) = (t i + t j + |t i - t j|) / 2 := by
        rcases le_total (t i) (t j) with h | h
        · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      linarith
  · set M := max yi yj
    have hti : t i ≤ M := by linarith [le_max_left yi yj]
    have htj : t j ≤ M := by linarith [le_max_right yi yj]
    have hge_i : secondRowSum A i / A.rowSum i ≤ M - t i := by linarith [le_max_left yi yj]
    have hge_j : secondRowSum A j / A.rowSum j ≤ M - t j := by linarith [le_max_right yi yj]
    have hmul : (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) ≤
        (M - t i) * (M - t j) :=
      mul_le_mul hge_i hge_j hxj.le (sub_nonneg.mpr hti)
    exact (diagShiftPairBound_le_iff hA hti htj).mpr hmul

/-- Diagonal evaluation `f(i, i) = t i + s_i / r_i`. -/
theorem diagShiftPairBound_self {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    (t : V → ℝ) (i : V) :
    diagShiftPairBound A t i i = t i + secondRowSum A i / A.rowSum i := by
  have hri := rowSum_pos_of_isIrreducible hA i
  have hsi := secondRowSum_pos_of_isIrreducible hA i
  rw [diagShiftPairBound_def]
  have hsq : (t i - t i) ^ 2 +
      4 * (secondRowSum A i * secondRowSum A i) / (A.rowSum i * A.rowSum i) =
      (2 * (secondRowSum A i / A.rowSum i)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  ring

end PairBounds

/-! ### Sufficiency of constant and bipartite balance conditions -/

section Sufficiency

variable {V : Type*} [Fintype V]

/-- Sufficiency of condition (i): if `t i + s_i / r_i` is constant across all vertices, then
`ρ(A + diag t)` and `diagShiftPairBound A t i j` all equal that constant. -/
theorem exists_realSpectralRadius_eq_of_const_shift
    [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    {t : V → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hconst : ∀ i j : V, t i + secondRowSum A i / A.rowSum i =
      t j + secondRowSum A j / A.rowSum j) :
    ∃ m : ℝ, (A + diagonal t).realSpectralRadius = m ∧
      ∀ i j : V, diagShiftPairBound A t i j = m := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  set m := t i₀ + secondRowSum A i₀ / A.rowSum i₀
  have hm : ∀ i, t i + secondRowSum A i / A.rowSum i = m := fun i ↦ hconst i i₀
  have hB_eig : (A + diagonal t) *ᵥ A.rowSum = m • A.rowSum := by
    ext i
    have hri := rowSum_pos_of_isIrreducible hA i
    have hmi := hm i
    simp only [mulVec, dotProduct, Matrix.add_apply, diagonal_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← secondRowSum_def]
    have : t i * A.rowSum i + secondRowSum A i = m * A.rowSum i := by
      have := congrArg (· * A.rowSum i) hmi
      field_simp [hri.ne'] at this
      linarith
    linarith
  have hrho : (A + diagonal t).realSpectralRadius = m :=
    realSpectralRadius_eq_of_mulVec_eq_smul (isIrreducible_add_diagonal_nonneg hA ht).nonneg
      (rowSum_pos_of_isIrreducible hA) hB_eig
  refine ⟨m, hrho, fun i j ↦ ?_⟩
  have hri := rowSum_pos_of_isIrreducible hA i
  have hrj := rowSum_pos_of_isIrreducible hA j
  have hsi := secondRowSum_pos_of_isIrreducible hA i
  have hsj := secondRowSum_pos_of_isIrreducible hA j
  have hmi : m - t i = secondRowSum A i / A.rowSum i := by linarith [hm i]
  have hmj : m - t j = secondRowSum A j / A.rowSum j := by linarith [hm j]
  have hti : t i ≤ m := by linarith [div_pos hsi hri]
  have htj : t j ≤ m := by linarith [div_pos hsj hrj]
  exact diagShiftPairBound_eq_of_mul_eq hA hti htj (by rw [hmi, hmj])

/-- Sufficiency of condition (ii): if `HasBipartiteDiagBalance A t U W l` holds, then
`ρ(A + diag t)` and `diagShiftPairBound A t i j` for every pair with `A i j ≠ 0` equal the
common constant `m`. -/
theorem exists_realSpectralRadius_eq_of_hasBipartiteDiagBalance
    [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    {t : V → ℝ} (ht : ∀ i, 0 ≤ t i)
    {U W : Set V} {l : ℝ} (hbal : HasBipartiteDiagBalance A t U W l) :
    ∃ m : ℝ, (A + diagonal t).realSpectralRadius = m ∧
      ∀ i j : V, A i j ≠ 0 → diagShiftPairBound A t i j = m := by
  classical
  rcases hbal with ⟨⟨_, _, hdisj, hunion, hsup⟩, hl, m, hU, hW⟩
  let v : V → ℝ := fun i ↦ if i ∈ U then A.rowSum i else l * A.rowSum i
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    dsimp only [v]
    split_ifs
    · exact rowSum_pos_of_isIrreducible hA i
    · exact mul_pos hl (rowSum_pos_of_isIrreducible hA i)
  have hmem_W_of_not_U : ∀ i, i ∉ U → i ∈ W := fun i hi ↦ by
    have : i ∈ U ∪ W := hunion.symm ▸ Set.mem_univ i
    exact this.resolve_left hi
  have hnot_U_of_W : ∀ i, i ∈ W → i ∉ U := fun i hi hU' ↦
    Set.disjoint_left.mp hdisj hU' hi
  have hB_eig : (A + diagonal t) *ᵥ v = m • v := by
    ext i
    simp only [mulVec, dotProduct, Matrix.add_apply, diagonal_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hri := rowSum_pos_of_isIrreducible hA i
    by_cases hiU : i ∈ U
    · have hsum : ∑ j : V, A i j * v j = l * secondRowSum A i := by
        rw [secondRowSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : A i j = 0
        · simp [hij]
        · have hjW : j ∈ W := by
            rcases hsup i j hij with ⟨_, hjW⟩ | ⟨hiW, _⟩
            · exact hjW
            · exact absurd hiU (hnot_U_of_W i hiW)
          simp only [v, hnot_U_of_W j hjW, ↓reduceIte]
          ring
      rw [hsum]
      simp only [v, hiU, ↓reduceIte]
      have hmi := congrArg (· * A.rowSum i) (hU i hiU)
      field_simp [hri.ne'] at hmi
      linarith
    · have hiW : i ∈ W := hmem_W_of_not_U i hiU
      have hsum : ∑ j : V, A i j * v j = secondRowSum A i := by
        rw [secondRowSum_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : A i j = 0
        · simp [hij]
        · have hjU : j ∈ U := by
            rcases hsup i j hij with ⟨hiU', _⟩ | ⟨_, hjU⟩
            · exact absurd hiU' hiU
            · exact hjU
          simp only [v, hjU, ↓reduceIte]
      rw [hsum]
      simp only [v, hiU, ↓reduceIte]
      have hmi := congrArg (· * (l * A.rowSum i)) (hW i hiW)
      field_simp [hl.ne', hri.ne'] at hmi
      linarith
  have hrho : (A + diagonal t).realSpectralRadius = m :=
    realSpectralRadius_eq_of_mulVec_eq_smul (isIrreducible_add_diagonal_nonneg hA ht).nonneg
      hv_pos hB_eig
  refine ⟨m, hrho, fun i j hij ↦ ?_⟩
  have hri := rowSum_pos_of_isIrreducible hA i
  have hrj := rowSum_pos_of_isIrreducible hA j
  have hsi := secondRowSum_pos_of_isIrreducible hA i
  have hsj := secondRowSum_pos_of_isIrreducible hA j
  have hmul_and_le :
      (m - t i) * (m - t j) =
          (secondRowSum A i / A.rowSum i) * (secondRowSum A j / A.rowSum j) ∧
        t i ≤ m ∧ t j ≤ m := by
    rcases hsup i j hij with ⟨hiU, hjW⟩ | ⟨hiW, hjU⟩
    · have hmi : m - t i = l * secondRowSum A i / A.rowSum i := by linarith [hU i hiU]
      have hmj : m - t j = secondRowSum A j / (l * A.rowSum j) := by linarith [hW j hjW]
      refine ⟨?_, by linarith [show 0 < l * secondRowSum A i / A.rowSum i by positivity],
        by linarith [show 0 < secondRowSum A j / (l * A.rowSum j) by positivity]⟩
      rw [hmi, hmj]
      field_simp [hl.ne', hri.ne', hrj.ne']
    · have hmi : m - t i = secondRowSum A i / (l * A.rowSum i) := by linarith [hW i hiW]
      have hmj : m - t j = l * secondRowSum A j / A.rowSum j := by linarith [hU j hjU]
      refine ⟨?_, by linarith [show 0 < secondRowSum A i / (l * A.rowSum i) by positivity],
        by linarith [show 0 < l * secondRowSum A j / A.rowSum j by positivity]⟩
      rw [hmi, hmj]
      field_simp [hl.ne', hri.ne', hrj.ne']
  exact diagShiftPairBound_eq_of_mul_eq hA hmul_and_le.2.1 hmul_and_le.2.2 hmul_and_le.1

end Sufficiency

end Papers.arxiv_1507_07059
