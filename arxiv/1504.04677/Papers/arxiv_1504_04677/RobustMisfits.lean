/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SmoothMin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Robust Misfit Penalties, Smoothness, and Influence Functions for Full-Waveform Inversion

Formalization of misfit penalties, Assumption 1 differentiability, Figure 1 densities/penalties/
influence curves, and *Formulation Examples — Robust Penalties* from Becker, Horesh, Aravkin, and
Zhuk, *General Optimization Framework for Robust and Regularized 3D Full Waveform Inversion*
(`arXiv:1504.04677v1`, `OptimizationFormulations_ext.tex`).
All public declarations live in `namespace Papers.arxiv_1504_04677`.

## Main declarations

- **Least-squares**: `frobeniusInnerCLM`, `frobeniusInnerCLM_eq_inner`, `lsScalarPenalty`,
  `halfSqPenalty`, `lsMisfit`, `lsMisfit_eq_frobenius_norm_sq`, `strictConvexOn_lsScalarPenalty`,
  `strictConvexOn_halfSqPenalty`, `hasFDerivAt_lsMisfit`, `differentiable_lsMisfit`.
- **Huber & hybrid $\ell_1/\ell_2$**: `huberInfluence`, `huberMisfit`, `convexOn_huberLoss`,
  `hasDerivAt_huberLoss`, `abs_huberInfluence_sub_le`, `differentiable_huberMisfit`,
  `hybridPenalty`, `hybridInfluence`, `hybridMisfit`, `contDiff_hybridPenalty`,
  `hasDerivAt_hybridPenalty`, `abs_hybridInfluence_lt`, `strictConvexOn_hybridPenalty`,
  `tendsto_hybridPenalty_div_abs`, `differentiable_hybridMisfit`.
- **Student's $t$, densities & $\ell_1$**: `studentPenalty`, `studentInfluence`,
  `studentPlotPenalty`, `studentPlotInfluence`, `studentMisfit`, `contDiff_studentPenalty`,
  `tendsto_studentPenalty_div_abs`, `not_convexOn_studentPenalty`, `abs_studentInfluence_le`,
  `strictMonoOn_studentInfluence`, `strictAntiOn_studentInfluence`,
  `tendsto_studentInfluence_cocompact`, `differentiable_studentMisfit`,
  `not_convexOn_studentMisfit`, `gaussianDensity`, `integral_gaussianDensity`, `laplaceDensity`,
  `integral_laplaceDensity`, `cauchyDensity`, `integral_cauchyDensity`,
  `not_differentiableAt_abs_zero`, `l1Misfit`, `not_differentiableAt_l1Misfit`.

## Source correspondence

`OptimizationFormulations_ext.tex` (`arXiv:1504.04677v1`): *Classic Waveform Inversion* and
*Generalized Formulations* (`74–81, 95`), Assumption 1 (`116–120`: `differentiable_*` vs
`not_differentiableAt_*`), Figure 1 (`173–258`), and *Robust Penalties* (`263–273`).
-/

public section

open Filter MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_1504_04677

/-! ### Residual matrix calculus helpers -/
section MatrixHelpers

/-- Continuous linear functional on `Matrix m n ℝ` given by $H \mapsto \sum_{i,j} G_{ij} H_{ij}$.
-/
@[expose]
def frobeniusInnerCLM {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ where
  toFun H := ∑ i, ∑ j, G i j * H i j
  map_add' _ _ := by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c H := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  cont := continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_id.matrix_elem i j)
/-- Definitional unfolding of `frobeniusInnerCLM`. -/
theorem frobeniusInnerCLM_def {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    (frobeniusInnerCLM G : Matrix m n ℝ → ℝ) = fun H ↦ ∑ i, ∑ j, G i j * H i j := rfl
@[simp, grind =] theorem frobeniusInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G H : Matrix m n ℝ) : frobeniusInnerCLM G H = ∑ i, ∑ j, G i j * H i j := rfl
open scoped InnerProductSpace Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `frobeniusInnerCLM G H` equals `⟪G, H⟫_ℝ`. -/
theorem frobeniusInnerCLM_eq_inner {m n : Type*} [Fintype m] [Fintype n] (G H : Matrix m n ℝ) :
    frobeniusInnerCLM G H = ⟪G, H⟫_ℝ := by
  simpa [frobeniusInnerCLM_apply] using (Matrix.frobenius_real_inner_eq_sum_mul G H).symm

open scoped Matrix.Norms.Elementwise in
private lemma hasFDerivAt_matrixResidualSum {m n : Type*} [Fintype m] [Fintype n]
    {φ φ' : ℝ → ℝ} (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (Dhat D : Matrix m n ℝ) :
    HasFDerivAt (fun M : Matrix m n ℝ ↦ ∑ i, ∑ j, φ (M i j - D i j))
      (frobeniusInnerCLM (Matrix.of fun i j ↦ φ' (Dhat i j - D i j))) Dhat := by
  let p : m → n → Matrix m n ℝ →L[ℝ] ℝ := fun i j ↦
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_id.matrix_elem i j }
  have hsum : HasFDerivAt (fun M : Matrix m n ℝ ↦ ∑ i : m, ∑ j : n, φ (M i j - D i j))
      (∑ i : m, ∑ j : n, φ' (Dhat i j - D i j) • p i j) Dhat :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      ((hφ (Dhat i j - D i j)).comp_hasFDerivAt Dhat
        ((p i j).hasFDerivAt.sub_const (D i j))).congr_fderiv rfl
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    frobeniusInnerCLM_apply, Matrix.of_apply]; rfl

private lemma convexOn_matrixResidualSum {m n : Type*} [Fintype m] [Fintype n]
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (D : Matrix m n ℝ) :
    ConvexOn ℝ Set.univ (fun M : Matrix m n ℝ ↦ ∑ i, ∑ j, φ (M i j - D i j)) := by
  refine ⟨convex_univ, fun M₁ _ M₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [show (a • M₁ + b • M₂) i j - D i j = a * (M₁ i j - D i j) + b * (M₂ i j - D i j) by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination (D i j) * hab]
  exact hφ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma sum_single_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i₀ : m) (j₀ : n) (f : ℝ → ℝ) (D : Matrix m n ℝ) (t : ℝ) :
    ∑ i : m, ∑ j : n, f ((D + t • Matrix.of (fun i j ↦ if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0))
      i j - D i j) = f t + ∑ i : m, ∑ j : n, if i = i₀ ∧ j = j₀ then 0 else f 0 := by
  set E : Matrix m n ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  rw [← Fintype.sum_prod_type' (fun i j ↦ f ((D + t • E) i j - D i j)),
    ← Fintype.sum_prod_type' (fun i j ↦ if i = i₀ ∧ j = j₀ then 0 else f 0),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i₀, j₀)),
    ← Finset.add_sum_erase Finset.univ (fun p : m × n ↦ if p.1 = i₀ ∧ p.2 = j₀ then 0 else f 0)
      (Finset.mem_univ (i₀, j₀))]
  simp only [E, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, and_self,
    ↓reduceIte, mul_one, add_sub_cancel_left, zero_add]
  congr 1; exact Finset.sum_congr rfl fun p hp ↦ by
    simp [show ¬(p.1 = i₀ ∧ p.2 = j₀) from fun ⟨h1, h2⟩ ↦
      (Finset.mem_erase.1 hp).1 (Prod.ext h1 h2)]

end MatrixHelpers

/-! ### 1. Least-squares misfit penalty -/
section LeastSquares

/-- Scalar least-squares misfit penalty $\rho_{\mathrm{LS}}(t) := t^2$. -/
@[expose]
def lsScalarPenalty (t : ℝ) : ℝ := t ^ 2
/-- Definitional unfolding of `lsScalarPenalty`. -/
theorem lsScalarPenalty_def (t : ℝ) : lsScalarPenalty t = t ^ 2 := rfl
@[simp, grind =] theorem lsScalarPenalty_zero :
    lsScalarPenalty 0 = 0 := by simp [lsScalarPenalty_def]
@[simp, grind =] theorem lsScalarPenalty_neg (t : ℝ) :
    lsScalarPenalty (-t) = lsScalarPenalty t := by simp [lsScalarPenalty_def]
/-- Nonnegativity of `lsScalarPenalty`. -/
theorem lsScalarPenalty_nonneg (t : ℝ) : 0 ≤ lsScalarPenalty t :=
  by rw [lsScalarPenalty_def]; exact sq_nonneg t
/-- Smoothness (`C^∞`) of `lsScalarPenalty`. -/
theorem contDiff_lsScalarPenalty : ContDiff ℝ ⊤ lsScalarPenalty :=
  by rw [show lsScalarPenalty = fun t : ℝ ↦ t ^ 2 from rfl]; exact contDiff_id.pow 2
/-- Exact derivative of `lsScalarPenalty`: $\frac{d}{dt}(t^2) = 2t$. -/
theorem hasDerivAt_lsScalarPenalty (t : ℝ) : HasDerivAt lsScalarPenalty (2 * t) t :=
  by rw [show lsScalarPenalty = fun x : ℝ ↦ x ^ 2 from rfl]; simpa using hasDerivAt_pow 2 t
/-- Derivative formula for `lsScalarPenalty`. -/
theorem deriv_lsScalarPenalty (t : ℝ) : deriv lsScalarPenalty t = 2 * t :=
  (hasDerivAt_lsScalarPenalty t).deriv
/-- Global strict convexity of `lsScalarPenalty` on $\mathbb{R}$. -/
theorem strictConvexOn_lsScalarPenalty : StrictConvexOn ℝ Set.univ lsScalarPenalty := by
  refine StrictMono.strictConvexOn_univ_of_deriv contDiff_lsScalarPenalty.continuous ?_
  rw [show deriv lsScalarPenalty = fun t : ℝ ↦ 2 * t from funext deriv_lsScalarPenalty]
  exact fun _ _ h ↦ by linarith

/-- Normalized quadratic negative log-likelihood $\frac{1}{2} t^2$ plotted in Figure 1. -/
@[expose]
noncomputable def halfSqPenalty (t : ℝ) : ℝ := (1 / 2 : ℝ) * t ^ 2
/-- Definitional unfolding of `halfSqPenalty`. -/
theorem halfSqPenalty_def (t : ℝ) : halfSqPenalty t = (1 / 2 : ℝ) * t ^ 2 := rfl
@[simp, grind =] theorem halfSqPenalty_zero : halfSqPenalty 0 = 0 := by simp [halfSqPenalty_def]
@[simp, grind =] theorem halfSqPenalty_neg (t : ℝ) :
    halfSqPenalty (-t) = halfSqPenalty t := by simp [halfSqPenalty_def]
/-- Nonnegativity of `halfSqPenalty`. -/
theorem halfSqPenalty_nonneg (t : ℝ) : 0 ≤ halfSqPenalty t := by rw [halfSqPenalty_def]; positivity
/-- Smoothness (`C^∞`) of `halfSqPenalty`. -/
theorem contDiff_halfSqPenalty : ContDiff ℝ ⊤ halfSqPenalty := by
  rw [show halfSqPenalty = fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 from rfl]
  exact contDiff_const.mul (contDiff_id.pow 2)
/-- Exact derivative of `halfSqPenalty`: $\frac{d}{dt}(\frac{1}{2}t^2) = t$. -/
theorem hasDerivAt_halfSqPenalty (t : ℝ) : HasDerivAt halfSqPenalty t t := by
  rw [show halfSqPenalty = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 from rfl]
  convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
/-- Derivative formula for `halfSqPenalty`. -/
theorem deriv_halfSqPenalty (t : ℝ) : deriv halfSqPenalty t = t :=
  (hasDerivAt_halfSqPenalty t).deriv
/-- Global strict convexity of `halfSqPenalty` on $\mathbb{R}$. -/
theorem strictConvexOn_halfSqPenalty : StrictConvexOn ℝ Set.univ halfSqPenalty :=
  StrictMono.strictConvexOn_univ_of_deriv contDiff_halfSqPenalty.continuous
    (by rw [show deriv halfSqPenalty = id from funext deriv_halfSqPenalty]; exact strictMono_id)

section LeastSquaresMatrix
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Frobenius least-squares matrix misfit $\sum_{i, j} (\hat{D}_{ij} - D_{ij})^2$. -/
@[expose]
def lsMisfit (Dhat D : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, lsScalarPenalty (Dhat i j - D i j)
/-- Definitional unfolding of `lsMisfit`. -/
theorem lsMisfit_def (Dhat D : Matrix m n ℝ) :
    lsMisfit Dhat D = ∑ i, ∑ j, lsScalarPenalty (Dhat i j - D i j) := rfl
@[simp, grind =] theorem lsMisfit_self (D : Matrix m n ℝ) :
    lsMisfit D D = 0 := by simp [lsMisfit_def]
/-- Symmetry of `lsMisfit` in its two matrix arguments. -/
theorem lsMisfit_comm (Dhat D : Matrix m n ℝ) : lsMisfit Dhat D = lsMisfit D Dhat := by
  simp only [lsMisfit_def, ← neg_sub (Dhat _ _) (D _ _), lsScalarPenalty_neg]
/-- Nonnegativity of `lsMisfit`. -/
theorem lsMisfit_nonneg (Dhat D : Matrix m n ℝ) : 0 ≤ lsMisfit Dhat D :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ lsScalarPenalty_nonneg _
open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm-squared identity $\rho_{\mathrm{LS}}(\hat{D}, D) = \|\hat{D} - D\|_F^2$. -/
theorem lsMisfit_eq_frobenius_norm_sq (Dhat D : Matrix m n ℝ) :
    lsMisfit Dhat D = ‖Dhat - D‖ ^ 2 := by
  rw [lsMisfit_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [lsScalarPenalty_def, Matrix.sub_apply, sq]
/-- Global convexity of `Dhat ↦ lsMisfit Dhat D` on `Matrix m n ℝ`. -/
theorem convexOn_lsMisfit (D : Matrix m n ℝ) :
    ConvexOn ℝ Set.univ (fun Dhat : Matrix m n ℝ ↦ lsMisfit Dhat D) :=
  convexOn_matrixResidualSum strictConvexOn_lsScalarPenalty.convexOn D
/-- Exact Fréchet derivative of `Dhat ↦ lsMisfit Dhat D`: $\langle 2(\hat{D} - D), H \rangle_F$. -/
theorem hasFDerivAt_lsMisfit (Dhat D : Matrix m n ℝ) :
    HasFDerivAt (fun M : Matrix m n ℝ ↦ lsMisfit M D)
      (frobeniusInnerCLM ((2 : ℝ) • (Dhat - D))) Dhat := by
  rw [show frobeniusInnerCLM ((2 : ℝ) • (Dhat - D)) =
      frobeniusInnerCLM (Matrix.of fun i j ↦ 2 * (Dhat i j - D i j)) by congr 1]
  exact hasFDerivAt_matrixResidualSum hasDerivAt_lsScalarPenalty Dhat D
/-- Assumption 1 holds for `lsMisfit`: it is everywhere differentiable. -/
theorem differentiable_lsMisfit (D : Matrix m n ℝ) :
    Differentiable ℝ (fun Dhat : Matrix m n ℝ ↦ lsMisfit Dhat D) :=
  fun Dhat ↦ (hasFDerivAt_lsMisfit Dhat D).differentiableAt
end LeastSquaresMatrix
end LeastSquares

/-! ### 2. Huber misfit penalty -/
section Huber

/-- Influence function of the Huber penalty: $\psi_\delta(t) = \max(-1, \min(1, t/\delta))$. -/
@[expose]
noncomputable def huberInfluence (δ t : ℝ) : ℝ := Convex.smoothAbsDeriv δ t
/-- Definitional unfolding of `huberInfluence`. -/
theorem huberInfluence_def (δ t : ℝ) : huberInfluence δ t = Convex.smoothAbsDeriv δ t := rfl
@[simp, grind =] theorem huberInfluence_zero (δ : ℝ) : huberInfluence δ 0 = 0 := by
  rw [huberInfluence_def, Convex.smoothAbsDeriv_def, zero_div, min_eq_right (by norm_num),
    max_eq_right (by norm_num)]
@[simp, grind =] theorem huberInfluence_neg (δ t : ℝ) :
    huberInfluence δ (-t) = -huberInfluence δ t := by
  rw [huberInfluence_def, Convex.smoothAbsDeriv_neg, ← huberInfluence_def]
@[simp, grind =] theorem huberInfluence_of_abs_le {δ t : ℝ} (hδ : 0 < δ) (h : |t| ≤ δ) :
    huberInfluence δ t = t / δ := Convex.smoothAbsDeriv_of_abs_le hδ h
@[simp, grind =] theorem huberInfluence_of_le {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) :
    huberInfluence δ t = 1 := Convex.smoothAbsDeriv_of_le hδ h
@[simp, grind =] theorem huberInfluence_of_le_neg {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ -δ) :
    huberInfluence δ t = -1 := Convex.smoothAbsDeriv_of_le_neg hδ h
/-- Bounded non-redescending influence: $|\psi_\delta(t)| \le 1$ everywhere on $\mathbb{R}$. -/
theorem abs_huberInfluence_le_one (δ t : ℝ) : |huberInfluence δ t| ≤ 1 :=
  Convex.abs_smoothAbsDeriv_le_one δ t
/-- Monotonicity of `huberInfluence δ` for $\delta > 0$. -/
theorem monotone_huberInfluence {δ : ℝ} (hδ : 0 < δ) : Monotone (huberInfluence δ) :=
  Convex.monotone_smoothAbsDeriv hδ
private lemma abs_clamp_sub_clamp_le (a b : ℝ) :
    |max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b)| ≤ |a - b| := by
  have hle (x y : ℝ) : max (-1 : ℝ) (min 1 x) - max (-1 : ℝ) (min 1 y) ≤ |x - y| := by
    have h1 : min 1 x ≤ min 1 y + |x - y| := by
      rcases le_total 1 y with hy | hy
      · rw [min_eq_left hy]; exact (min_le_left 1 x).trans (le_add_of_nonneg_right (abs_nonneg _))
      · rw [min_eq_right hy]; linarith [min_le_right 1 x, le_abs_self (x - y)]
    have h2 : max (-1 : ℝ) (min 1 x) ≤ max (-1 : ℝ) (min 1 y) + |x - y| :=
      max_le ((le_max_left (-1 : ℝ) (min 1 y)).trans (le_add_of_nonneg_right (abs_nonneg _)))
        (h1.trans (by linarith [le_max_right (-1 : ℝ) (min 1 y)]))
    linarith
  rw [abs_le]
  exact ⟨by linarith [hle b a, abs_sub_comm a b], hle a b⟩
/-- $(1/\delta)$-Lipschitz continuity of `huberInfluence δ` ($\delta > 0$). -/
theorem abs_huberInfluence_sub_le {δ : ℝ} (hδ : 0 < δ) (t₁ t₂ : ℝ) :
    |huberInfluence δ t₁ - huberInfluence δ t₂| ≤ |t₁ - t₂| / δ := by
  simp only [huberInfluence_def, Convex.smoothAbsDeriv_def]
  calc |max (-1 : ℝ) (min 1 (t₁ / δ)) - max (-1 : ℝ) (min 1 (t₂ / δ))|
      ≤ |t₁ / δ - t₂ / δ| := abs_clamp_sub_clamp_le (t₁ / δ) (t₂ / δ)
    _ = |t₁ - t₂| / δ := by rw [← sub_div, abs_div, abs_of_pos hδ]
/-- Quadratic behavior of `VariationalAnalysis.huberLoss` on $|t| \le \delta$. -/
theorem huberLoss_quadratic_regime {δ t : ℝ} (h : |t| ≤ δ) :
    VariationalAnalysis.huberLoss δ t = t ^ 2 / (2 * δ) := VariationalAnalysis.huberLoss_of_abs_le h
/-- Linear behavior of `VariationalAnalysis.huberLoss` on $\delta < |t|$. -/
theorem huberLoss_linear_regime {δ t : ℝ} (h : δ < |t|) :
    VariationalAnalysis.huberLoss δ t = |t| - δ / 2 := VariationalAnalysis.huberLoss_of_lt_abs h
/-- Nonnegativity of `VariationalAnalysis.huberLoss δ` for $\delta > 0$. -/
theorem huberLoss_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ VariationalAnalysis.huberLoss δ t := by
  by_cases h : |t| ≤ δ
  · rw [VariationalAnalysis.huberLoss_of_abs_le h]; positivity
  · rw [VariationalAnalysis.huberLoss_of_lt_abs (lt_of_not_ge h)]; linarith [lt_of_not_ge h]
/-- Exact derivative of `VariationalAnalysis.huberLoss δ` for $\delta > 0$. -/
theorem hasDerivAt_huberLoss {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (VariationalAnalysis.huberLoss δ) (Convex.smoothAbsDeriv δ t) t := by
  have hfn : (fun s : ℝ ↦ Convex.smoothAbs δ s - δ / 2) = VariationalAnalysis.huberLoss δ :=
    funext fun s ↦ by rw [Convex.smoothAbs_eq_huberLoss_add]; ring
  rw [← hfn]; exact (Convex.hasDerivAt_smoothAbs hδ t).sub_const (δ / 2)
/-- Derivative formula `deriv (VariationalAnalysis.huberLoss δ) t = huberInfluence δ t`. -/
theorem deriv_huberLoss {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (VariationalAnalysis.huberLoss δ) t = huberInfluence δ t :=
  (hasDerivAt_huberLoss hδ t).deriv
/-- Global convexity of `VariationalAnalysis.huberLoss δ` on $\mathbb{R}$ for $\delta > 0$. -/
theorem convexOn_huberLoss {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (VariationalAnalysis.huberLoss δ) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun t ↦ (hasDerivAt_huberLoss hδ t).differentiableAt) ?_
  rw [show deriv (VariationalAnalysis.huberLoss δ) = huberInfluence δ from
    funext (deriv_huberLoss hδ)]
  exact monotone_huberInfluence hδ

section HuberMatrix
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Huber matrix misfit $\sum_{i, j} h_\delta(\hat{D}_{ij} - D_{ij})$. -/
@[expose]
noncomputable def huberMisfit (δ : ℝ) (Dhat D : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, VariationalAnalysis.huberLoss δ (Dhat i j - D i j)
/-- Definitional unfolding of `huberMisfit`. -/
theorem huberMisfit_def (δ : ℝ) (Dhat D : Matrix m n ℝ) :
    huberMisfit δ Dhat D = ∑ i, ∑ j, VariationalAnalysis.huberLoss δ (Dhat i j - D i j) := rfl
@[simp, grind =] theorem huberMisfit_self {δ : ℝ} (hδ : 0 ≤ δ) (D : Matrix m n ℝ) :
    huberMisfit δ D D = 0 := by rw [huberMisfit_def]; simp [VariationalAnalysis.huberLoss_of_abs_le
      (show |(0 : ℝ)| ≤ δ by simpa using hδ)]
/-- Symmetry of `huberMisfit` in its two matrix arguments. -/
theorem huberMisfit_comm (δ : ℝ) (Dhat D : Matrix m n ℝ) :
    huberMisfit δ Dhat D = huberMisfit δ D Dhat := by
  simp only [huberMisfit_def, ← neg_sub (Dhat _ _) (D _ _), VariationalAnalysis.huberLoss_neg]
/-- Nonnegativity of `huberMisfit` for $\delta > 0$. -/
theorem huberMisfit_nonneg {δ : ℝ} (hδ : 0 < δ) (Dhat D : Matrix m n ℝ) :
    0 ≤ huberMisfit δ Dhat D :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ huberLoss_nonneg hδ _
/-- Global convexity of `Dhat ↦ huberMisfit δ Dhat D` for $\delta > 0$. -/
theorem convexOn_huberMisfit {δ : ℝ} (hδ : 0 < δ) (D : Matrix m n ℝ) :
    ConvexOn ℝ Set.univ (fun Dhat : Matrix m n ℝ ↦ huberMisfit δ Dhat D) :=
  convexOn_matrixResidualSum (convexOn_huberLoss hδ) D
/-- Exact Fréchet derivative of `Dhat ↦ huberMisfit δ Dhat D` for $\delta > 0$. -/
theorem hasFDerivAt_huberMisfit {δ : ℝ} (hδ : 0 < δ) (Dhat D : Matrix m n ℝ) :
    HasFDerivAt (fun M : Matrix m n ℝ ↦ huberMisfit δ M D)
      (frobeniusInnerCLM (Matrix.of fun i j ↦ huberInfluence δ (Dhat i j - D i j))) Dhat :=
  hasFDerivAt_matrixResidualSum (hasDerivAt_huberLoss hδ) Dhat D
/-- Assumption 1 holds for `huberMisfit` ($\delta > 0$). -/
theorem differentiable_huberMisfit {δ : ℝ} (hδ : 0 < δ) (D : Matrix m n ℝ) :
    Differentiable ℝ (fun Dhat : Matrix m n ℝ ↦ huberMisfit δ Dhat D) :=
  fun Dhat ↦ (hasFDerivAt_huberMisfit hδ Dhat D).differentiableAt

end HuberMatrix
end Huber

/-! ### 3. Hybrid $\ell_1/\ell_2$ misfit penalty (Bube–Langan) -/
section Hybrid

/-- Scalar Bube–Langan hybrid penalty $\delta^2 (\sqrt{1 + (t/\delta)^2} - 1)$. -/
@[expose]
noncomputable def hybridPenalty (δ t : ℝ) : ℝ := δ ^ 2 * (Real.sqrt (1 + (t / δ) ^ 2) - 1)
/-- Definitional unfolding of `hybridPenalty`. -/
theorem hybridPenalty_def (δ t : ℝ) :
    hybridPenalty δ t = δ ^ 2 * (Real.sqrt (1 + (t / δ) ^ 2) - 1) := rfl
@[simp, grind =] theorem hybridPenalty_zero (δ : ℝ) :
    hybridPenalty δ 0 = 0 := by simp [hybridPenalty_def]
@[simp, grind =] theorem hybridPenalty_neg (δ t : ℝ) :
    hybridPenalty δ (-t) = hybridPenalty δ t := by simp [hybridPenalty_def, neg_div]
/-- Nonnegativity of `hybridPenalty`. -/
theorem hybridPenalty_nonneg (δ t : ℝ) : 0 ≤ hybridPenalty δ t := by
  rw [hybridPenalty_def]
  exact mul_nonneg (sq_nonneg δ)
    (sub_nonneg.2 (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))))
/-- Influence function of the Bube–Langan hybrid penalty $t / \sqrt{1 + (t/\delta)^2}$. -/
@[expose]
noncomputable def hybridInfluence (δ t : ℝ) : ℝ := t / Real.sqrt (1 + (t / δ) ^ 2)
/-- Definitional unfolding of `hybridInfluence`. -/
theorem hybridInfluence_def (δ t : ℝ) : hybridInfluence δ t = t / Real.sqrt (1 + (t / δ) ^ 2) := rfl
@[simp, grind =] theorem hybridInfluence_zero (δ : ℝ) :
    hybridInfluence δ 0 = 0 := by simp [hybridInfluence_def]
@[simp, grind =] theorem hybridInfluence_neg (δ t : ℝ) :
    hybridInfluence δ (-t) = -hybridInfluence δ t := by simp [hybridInfluence_def, neg_div]
/-- Alternate factorization $\delta (t / \delta) / \sqrt{1 + (t/\delta)^2}$ ($\delta \ne 0$). -/
theorem hybridInfluence_eq_mul_div (δ t : ℝ) (hδ : δ ≠ 0) :
    hybridInfluence δ t = δ * (t / δ) / Real.sqrt (1 + (t / δ) ^ 2) :=
  by rw [hybridInfluence_def, mul_div_cancel₀ _ hδ]
/-- Smoothness (`C^∞`) of `hybridPenalty δ` for any $\delta$. -/
theorem contDiff_hybridPenalty (δ : ℝ) : ContDiff ℝ ⊤ (hybridPenalty δ) :=
  by rw [show hybridPenalty δ = fun t : ℝ ↦ δ ^ 2 * (Real.sqrt (1 + (t / δ) ^ 2) - 1) from rfl]
     exact contDiff_const.mul (((contDiff_const.add ((contDiff_id.div_const δ).pow 2)).sqrt
       (fun t ↦ by positivity)).sub contDiff_const)
/-- Exact derivative of `hybridPenalty δ` for $\delta > 0$. -/
theorem hasDerivAt_hybridPenalty {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (hybridPenalty δ) (hybridInfluence δ t) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ (s / δ) ^ 2) (2 * (t / δ) * (1 / δ)) t := by
    simpa [Pi.pow_def] using ((hasDerivAt_id t).div_const δ).pow 2
  have hpos : 0 < 1 + (t / δ) ^ 2 := by positivity
  refine (((((hpow.const_add 1).sqrt hpos.ne').sub_const 1).const_mul (δ ^ 2)).congr_deriv ?_)
  rw [hybridInfluence_def]; field_simp [hδ.ne', (Real.sqrt_pos.2 hpos).ne']
/-- Derivative formula `deriv (hybridPenalty δ) t = hybridInfluence δ t` for $\delta > 0$. -/
theorem deriv_hybridPenalty {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (hybridPenalty δ) t = hybridInfluence δ t := (hasDerivAt_hybridPenalty hδ t).deriv
/-- Strict derivative bound $|\psi_{\mathrm{hyb}, \delta}(t)| < \delta$ for $\delta > 0$. -/
theorem abs_hybridInfluence_lt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |hybridInfluence δ t| < δ := by
  refine (sq_lt_sq₀ (abs_nonneg _) hδ.le).1 ?_
  have hrad : 0 < 1 + (t / δ) ^ 2 := by positivity
  rw [hybridInfluence_def, sq_abs, div_pow, Real.sq_sqrt hrad.le, div_lt_iff₀ hrad]
  nlinarith [sq_nonneg δ, show δ ^ 2 * (t / δ) ^ 2 = t ^ 2 by field_simp [hδ.ne']]
/-- Strict monotonicity of `hybridInfluence δ` for $\delta > 0$. -/
theorem strictMono_hybridInfluence {δ : ℝ} (hδ : 0 < δ) : StrictMono (hybridInfluence δ) := by
  have hsq (x : ℝ) : (x / Real.sqrt (1 + (x / δ) ^ 2)) ^ 2 = x ^ 2 / (1 + (x / δ) ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hpos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : hybridInfluence δ a < hybridInfluence δ b := by
    have hb : 0 < b := ha.trans_lt hab
    rw [hybridInfluence_def, hybridInfluence_def]
    refine (sq_lt_sq₀ (div_nonneg ha (Real.sqrt_nonneg _))
      (div_pos hb (Real.sqrt_pos.2 (by positivity))).le).1 ?_
    rw [hsq a, hsq b, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hab_sq : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab
    linarith [show a ^ 2 * (b / δ) ^ 2 = b ^ 2 * (a / δ) ^ 2 by field_simp [hδ.ne']]
  intro a b hab; rcases le_or_gt 0 a with ha | ha
  · exact hpos ha hab
  · rcases le_or_gt 0 b with hb | hb
    · exact (div_neg_of_neg_of_pos ha (Real.sqrt_pos.2 (by positivity))).trans_le
        (div_nonneg hb (Real.sqrt_nonneg _))
    · have hneg := hpos (neg_nonneg.2 hb.le) (neg_lt_neg hab)
      rw [hybridInfluence_neg, hybridInfluence_neg] at hneg; linarith
/-- Global strict convexity of `hybridPenalty δ` ($\delta > 0$). -/
theorem strictConvexOn_hybridPenalty {δ : ℝ} (hδ : 0 < δ) :
    StrictConvexOn ℝ Set.univ (hybridPenalty δ) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (contDiff_hybridPenalty δ).continuous ?_
  rw [show deriv (hybridPenalty δ) = hybridInfluence δ from funext (deriv_hybridPenalty hδ)]
  exact strictMono_hybridInfluence hδ
/-- Linear asymptotic rate $\lim_{|t|\to\infty} \rho_{\mathrm{hyb}, \delta}(t)/|t| = \delta$. -/
theorem tendsto_hybridPenalty_div_abs {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ hybridPenalty δ t / |t|) (Filter.cocompact ℝ) (𝓝 δ) := by
  have hnorm : Tendsto (fun t : ℝ ↦ |t|) (Filter.cocompact ℝ) Filter.atTop :=
    tendsto_norm_cocompact_atTop (E := ℝ)
  have hinv := tendsto_const_nhds.div_atTop hnorm (a := δ)
  have hlim : Tendsto (fun t : ℝ ↦ δ * (Real.sqrt ((δ / |t|) ^ 2 + 1) - δ / |t|))
      (Filter.cocompact ℝ) (𝓝 δ) := by
    simpa using (tendsto_const_nhds (x := δ)).mul
      ((((hinv.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))).sqrt).sub hinv)
  refine hlim.congr' ?_; filter_upwards [hnorm.eventually_ge_atTop 1] with t ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have hsq : Real.sqrt (1 + (t / δ) ^ 2) = (|t| / δ) * Real.sqrt ((δ / |t|) ^ 2 + 1) := by
    rw [← Real.sqrt_sq (div_nonneg ht_pos.le hδ.le), ← Real.sqrt_mul (sq_nonneg (|t| / δ))]
    congr 1; simp only [div_pow, sq_abs]; field_simp [hδ.ne', ht_pos.ne', abs_pos.1 ht_pos]
  rw [hybridPenalty_def, hsq]; field_simp [hδ.ne', ht_pos.ne']

section HybridMatrix
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Hybrid $\ell_1/\ell_2$ matrix misfit $\rho_{\mathrm{hyb}, \delta}(\hat{D}, D)$. -/
@[expose]
noncomputable def hybridMisfit (δ : ℝ) (Dhat D : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, hybridPenalty δ (Dhat i j - D i j)
/-- Definitional unfolding of `hybridMisfit`. -/
theorem hybridMisfit_def (δ : ℝ) (Dhat D : Matrix m n ℝ) :
    hybridMisfit δ Dhat D = ∑ i, ∑ j, hybridPenalty δ (Dhat i j - D i j) := rfl
@[simp, grind =] theorem hybridMisfit_self (δ : ℝ) (D : Matrix m n ℝ) :
    hybridMisfit δ D D = 0 := by simp [hybridMisfit_def]
/-- Symmetry of `hybridMisfit` in its two matrix arguments. -/
theorem hybridMisfit_comm (δ : ℝ) (Dhat D : Matrix m n ℝ) :
    hybridMisfit δ Dhat D = hybridMisfit δ D Dhat := by
  simp only [hybridMisfit_def, ← neg_sub (Dhat _ _) (D _ _), hybridPenalty_neg]
/-- Nonnegativity of `hybridMisfit`. -/
theorem hybridMisfit_nonneg (δ : ℝ) (Dhat D : Matrix m n ℝ) : 0 ≤ hybridMisfit δ Dhat D :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hybridPenalty_nonneg _ _
/-- Global convexity of `Dhat ↦ hybridMisfit δ Dhat D` for $\delta > 0$. -/
theorem convexOn_hybridMisfit {δ : ℝ} (hδ : 0 < δ) (D : Matrix m n ℝ) :
    ConvexOn ℝ Set.univ (fun Dhat : Matrix m n ℝ ↦ hybridMisfit δ Dhat D) :=
  convexOn_matrixResidualSum (strictConvexOn_hybridPenalty hδ).convexOn D
/-- Exact Fréchet derivative of `Dhat ↦ hybridMisfit δ Dhat D` for $\delta > 0$. -/
theorem hasFDerivAt_hybridMisfit {δ : ℝ} (hδ : 0 < δ) (Dhat D : Matrix m n ℝ) :
    HasFDerivAt (fun M : Matrix m n ℝ ↦ hybridMisfit δ M D)
      (frobeniusInnerCLM (Matrix.of fun i j ↦ hybridInfluence δ (Dhat i j - D i j))) Dhat :=
  hasFDerivAt_matrixResidualSum (hasDerivAt_hybridPenalty hδ) Dhat D
/-- Assumption 1 holds for `hybridMisfit` ($\delta > 0$). -/
theorem differentiable_hybridMisfit {δ : ℝ} (hδ : 0 < δ) (D : Matrix m n ℝ) :
    Differentiable ℝ (fun Dhat : Matrix m n ℝ ↦ hybridMisfit δ Dhat D) :=
  fun Dhat ↦ (hasFDerivAt_hybridMisfit hδ Dhat D).differentiableAt
end HybridMatrix
end Hybrid

/-! ### 4. Student's $t$ misfit penalty, non-convexity, sublinearity, and redescending influence -/
section StudentT

/-- Scalar Student's $t$ misfit penalty $\rho_{\mathrm{St}, \nu}(t) := \log(\nu + t^2)$. -/
@[expose]
noncomputable def studentPenalty (nu t : ℝ) : ℝ := Real.log (nu + t ^ 2)
/-- Definitional unfolding of `studentPenalty`. -/
theorem studentPenalty_def (nu t : ℝ) : studentPenalty nu t = Real.log (nu + t ^ 2) := rfl
@[simp, grind =] theorem studentPenalty_zero (nu : ℝ) :
    studentPenalty nu 0 = Real.log nu := by simp [studentPenalty_def]
@[simp, grind =] theorem studentPenalty_neg (nu t : ℝ) :
    studentPenalty nu (-t) = studentPenalty nu t := by simp [studentPenalty_def]
/-- Influence function of Student's $t$ penalty: $2t / (\nu + t^2)$. -/
@[expose]
noncomputable def studentInfluence (nu t : ℝ) : ℝ := (2 * t) / (nu + t ^ 2)
/-- Definitional unfolding of `studentInfluence`. -/
theorem studentInfluence_def (nu t : ℝ) : studentInfluence nu t = (2 * t) / (nu + t ^ 2) := rfl
@[simp, grind =] theorem studentInfluence_zero (nu : ℝ) :
    studentInfluence nu 0 = 0 := by simp [studentInfluence_def]
@[simp, grind =] theorem studentInfluence_neg (nu t : ℝ) :
    studentInfluence nu (-t) = -studentInfluence nu t := by simp [studentInfluence_def, neg_div]
/-- Smoothness (`C^∞`) of `studentPenalty nu` for $\nu > 0$. -/
theorem contDiff_studentPenalty {nu : ℝ} (hnu : 0 < nu) : ContDiff ℝ ⊤ (studentPenalty nu) := by
  rw [show studentPenalty nu = fun t : ℝ ↦ Real.log (nu + t ^ 2) from rfl]
  exact (contDiff_const.add (contDiff_id.pow 2)).log (fun t ↦ by positivity)
/-- Exact derivative of `studentPenalty nu` for $\nu > 0$. -/
theorem hasDerivAt_studentPenalty {nu : ℝ} (hnu : 0 < nu) (t : ℝ) :
    HasDerivAt (studentPenalty nu) (studentInfluence nu t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ nu + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add nu
  refine (hinner.log (by positivity)).congr_deriv ?_; rw [studentInfluence_def, div_eq_mul_inv]
/-- Derivative formula `deriv (studentPenalty nu) t = studentInfluence nu t` for $\nu > 0$. -/
theorem deriv_studentPenalty {nu : ℝ} (hnu : 0 < nu) (t : ℝ) :
    deriv (studentPenalty nu) t = studentInfluence nu t := (hasDerivAt_studentPenalty hnu t).deriv
/-- Sublinear growth $\lim_{|t| \to \infty} \log(\nu + t^2) / |t| = 0$ for $\nu > 0$. -/
theorem tendsto_studentPenalty_div_abs {nu : ℝ} (hnu : 0 < nu) :
    Tendsto (fun t : ℝ ↦ studentPenalty nu t / |t|) (Filter.cocompact ℝ) (𝓝 0) := by
  have hnorm : Tendsto (fun t : ℝ ↦ |t|) (Filter.cocompact ℝ) Filter.atTop :=
    tendsto_norm_cocompact_atTop (E := ℝ)
  have hupper : Tendsto (fun t : ℝ ↦ Real.log (nu + 1) / |t| + 2 * (Real.log |t| / |t|))
      (Filter.cocompact ℝ) (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hnorm).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnorm).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_ <;>
    filter_upwards [hnorm.eventually_ge_atTop 1] with t ht <;>
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht <;>
    have hsq1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
  · exact div_nonneg (Real.log_nonneg (by linarith)) ht_pos.le
  · have hlog_le : studentPenalty nu t ≤ Real.log (nu + 1) + 2 * Real.log |t| := by
      rw [studentPenalty_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
        ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by rw [sq_abs]; nlinarith)
    calc studentPenalty nu t / |t| ≤ (Real.log (nu + 1) + 2 * Real.log |t|) / |t| :=
          div_le_div_of_nonneg_right hlog_le ht_pos.le
      _ = Real.log (nu + 1) / |t| + 2 * (Real.log |t| / |t|) := by ring
/-- Global non-convexity of `studentPenalty nu` for every $\nu > 0$. -/
theorem not_convexOn_studentPenalty {nu : ℝ} (hnu : 0 < nu) :
    ¬ ConvexOn ℝ Set.univ (studentPenalty nu) := fun hconv ↦ by
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 * Real.sqrt nu))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, show (1 / 2 : ℝ) * (4 * Real.sqrt nu) =
    2 * Real.sqrt nu by ring, studentPenalty_def, zero_pow two_ne_zero, add_zero,
    show (2 * Real.sqrt nu) ^ 2 = 4 * nu by rw [mul_pow, Real.sq_sqrt hnu.le]; ring,
    show (4 * Real.sqrt nu) ^ 2 = 16 * nu by rw [mul_pow, Real.sq_sqrt hnu.le]; ring] at h
  have hlt : Real.log (17 * nu ^ 2) < Real.log (25 * nu ^ 2) :=
    Real.log_lt_log (by positivity) (by nlinarith)
  rw [show 17 * nu ^ 2 = nu * (nu + 16 * nu) by ring, show 25 * nu ^ 2 = (nu + 4 * nu) ^ 2 by
    ring, Real.log_mul hnu.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at hlt
  linarith
/-- Peak magnitude bound $|\psi_{\mathrm{St}, \nu}(t)| \le 1/\sqrt{\nu}$ for $\nu > 0$. -/
theorem abs_studentInfluence_le {nu : ℝ} (hnu : 0 < nu) (t : ℝ) :
    |studentInfluence nu t| ≤ 1 / Real.sqrt nu := by
  have hden : 0 < nu + t ^ 2 := by positivity
  rw [studentInfluence_def, abs_div, abs_of_pos hden, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_div_iff₀ hden (Real.sqrt_pos.2 hnu)]
  have hsq : 0 ≤ (Real.sqrt nu - |t|) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hnu.le, sq_abs] at hsq; linarith
private lemma studentInfluence_sub {nu a b : ℝ} (hnu : 0 < nu) :
    studentInfluence nu b - studentInfluence nu a =
      2 * (b - a) * (nu - a * b) / ((nu + b ^ 2) * (nu + a ^ 2)) := by
  rw [studentInfluence_def, studentInfluence_def]
  field_simp [(by positivity : nu + a ^ 2 ≠ 0), (by positivity : nu + b ^ 2 ≠ 0)]; ring
/-- Ascending branch: `studentInfluence nu` is strictly increasing on $[0, \sqrt{\nu}]$
($\nu > 0$). -/
theorem strictMonoOn_studentInfluence {nu : ℝ} (hnu : 0 < nu) :
    StrictMonoOn (studentInfluence nu) (Set.Icc 0 (Real.sqrt nu)) := fun a ha b hb hab ↦ by
  have hprod : a * b < nu := (by nlinarith [ha.1] : a * b < b ^ 2).trans_le
    (by have := pow_le_pow_left₀ (ha.1.trans_lt hab).le hb.2 2; rwa [Real.sq_sqrt hnu.le] at this)
  linarith [show 0 < studentInfluence nu b - studentInfluence nu a by
    rw [studentInfluence_sub hnu]; exact div_pos
      (mul_pos (mul_pos (by norm_num) (sub_pos.2 hab)) (sub_pos.2 hprod)) (by positivity)]
/-- Redescending branch: `studentInfluence nu` is strictly decreasing on $[\sqrt{\nu}, \infty)$
($\nu > 0$). -/
theorem strictAntiOn_studentInfluence {nu : ℝ} (hnu : 0 < nu) :
    StrictAntiOn (studentInfluence nu) (Set.Ici (Real.sqrt nu)) := fun a ha b _ hab ↦ by
  have ha_pos : 0 < a := (Real.sqrt_pos.2 hnu).trans_le ha
  have hprod : nu < a * b := (by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg nu) ha 2; rwa [Real.sq_sqrt hnu.le] at this :
      nu ≤ a ^ 2).trans_lt (by nlinarith)
  linarith [show studentInfluence nu b - studentInfluence nu a < 0 by
    rw [studentInfluence_sub hnu]; exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.2 hab)) (sub_neg.2 hprod))
      (by positivity)]
/-- Asymptotic tail vanishing $\lim_{|t| \to \infty} \psi_{\mathrm{St}, \nu}(t) = 0$ ($\nu > 0$).
-/
theorem tendsto_studentInfluence_cocompact {nu : ℝ} (hnu : 0 < nu) :
    Tendsto (studentInfluence nu) (Filter.cocompact ℝ) (𝓝 0) := by
  have hnorm : Tendsto (fun t : ℝ ↦ |t|) (Filter.cocompact ℝ) Filter.atTop :=
    tendsto_norm_cocompact_atTop (E := ℝ)
  refine (tendsto_zero_iff_abs_tendsto_zero (studentInfluence nu)).2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hnorm) (Eventually.of_forall fun _ ↦
        abs_nonneg _) ?_)
  filter_upwards [hnorm.eventually_ge_atTop 1] with t ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have hden : 0 < nu + t ^ 2 := by positivity
  rw [Function.comp_apply, studentInfluence_def, abs_div, abs_of_pos hden, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_div_iff₀ hden ht_pos, ← sq_abs t]
  nlinarith [sq_nonneg |t|]

/-- Figure 1 Student's $t$ penalty curve $\frac{1}{2} \log(1 + t^2)$. -/
@[expose]
noncomputable def studentPlotPenalty (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + t ^ 2)
/-- Definitional unfolding of `studentPlotPenalty`. -/
theorem studentPlotPenalty_def (t : ℝ) :
    studentPlotPenalty t = (1 / 2 : ℝ) * Real.log (1 + t ^ 2) := rfl
@[simp, grind =] theorem studentPlotPenalty_zero : studentPlotPenalty 0 = 0 := by
  simp [studentPlotPenalty_def]
@[simp, grind =] theorem studentPlotPenalty_neg (t : ℝ) :
    studentPlotPenalty (-t) = studentPlotPenalty t := by simp [studentPlotPenalty_def]
/-- Figure 1 Student's $t$ influence curve $t / (1 + t^2)$. -/
@[expose]
noncomputable def studentPlotInfluence (t : ℝ) : ℝ := t / (1 + t ^ 2)
/-- Definitional unfolding of `studentPlotInfluence`. -/
theorem studentPlotInfluence_def (t : ℝ) : studentPlotInfluence t = t / (1 + t ^ 2) := rfl
@[simp, grind =] theorem studentPlotInfluence_zero : studentPlotInfluence 0 = 0 := by
  simp [studentPlotInfluence_def]
@[simp, grind =] theorem studentPlotInfluence_neg (t : ℝ) :
    studentPlotInfluence (-t) = -studentPlotInfluence t := by
  simp [studentPlotInfluence_def, neg_div]
/-- Exact derivative of `studentPlotPenalty`. -/
theorem hasDerivAt_studentPlotPenalty (t : ℝ) :
    HasDerivAt studentPlotPenalty (studentPlotInfluence t) t :=
  ((hasDerivAt_studentPenalty zero_lt_one t).const_mul (1 / 2 : ℝ)).congr_deriv
    (by rw [studentInfluence_def, studentPlotInfluence_def]; ring)
/-- Derivative formula for `studentPlotPenalty`. -/
theorem deriv_studentPlotPenalty (t : ℝ) :
    deriv studentPlotPenalty t = studentPlotInfluence t := (hasDerivAt_studentPlotPenalty t).deriv
/-- Non-convexity of `studentPlotPenalty` on $\mathbb{R}$. -/
theorem not_convexOn_studentPlotPenalty : ¬ ConvexOn ℝ Set.univ studentPlotPenalty := fun hc ↦
  not_convexOn_studentPenalty zero_lt_one ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h := hc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul, studentPlotPenalty_def, ← studentPenalty_def] at h ⊢; linarith⟩
/-- Peak magnitude bound on the Figure 1 influence curve: $|t / (1 + t^2)| \le 1/2$. -/
theorem abs_studentPlotInfluence_le (t : ℝ) : |studentPlotInfluence t| ≤ 1 / 2 := by
  have h := abs_studentInfluence_le zero_lt_one t
  rw [Real.sqrt_one, div_one, studentInfluence_def, show 2 * t / (1 + t ^ 2) =
    2 * (t / (1 + t ^ 2)) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [studentPlotInfluence_def]; linarith
/-- Ascending branch $[0, 1]$ of the Figure 1 influence curve $t / (1 + t^2)$. -/
theorem strictMonoOn_studentPlotInfluence : StrictMonoOn studentPlotInfluence (Set.Icc 0 1) := by
  have hm := strictMonoOn_studentInfluence zero_lt_one; rw [Real.sqrt_one] at hm
  intro a ha b hb hab; have h := hm ha hb hab
  rw [studentInfluence_def, studentInfluence_def, mul_div_assoc, mul_div_assoc] at h
  rw [studentPlotInfluence_def, studentPlotInfluence_def]; linarith
/-- Redescending branch $[1, \infty)$ of the Figure 1 influence curve $t / (1 + t^2)$. -/
theorem strictAntiOn_studentPlotInfluence : StrictAntiOn studentPlotInfluence (Set.Ici 1) := by
  have ha_anti := strictAntiOn_studentInfluence zero_lt_one; rw [Real.sqrt_one] at ha_anti
  intro a ha b hb hab; have h := ha_anti ha hb hab
  rw [studentInfluence_def, studentInfluence_def, mul_div_assoc, mul_div_assoc] at h
  rw [studentPlotInfluence_def, studentPlotInfluence_def]; linarith
/-- Asymptotic tail vanishing of the Figure 1 influence curve $t / (1 + t^2)$. -/
theorem tendsto_studentPlotInfluence_cocompact :
    Tendsto studentPlotInfluence (Filter.cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_studentInfluence_cocompact zero_lt_one).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  exact h.congr fun t ↦ by rw [studentInfluence_def, studentPlotInfluence_def]; ring

section StudentTMatrix
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Student's $t$ matrix misfit $\sum_{i, j} \log(\nu + (\hat{D}_{ij} - D_{ij})^2)$. -/
@[expose]
noncomputable def studentMisfit (nu : ℝ) (Dhat D : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, studentPenalty nu (Dhat i j - D i j)
/-- Definitional unfolding of `studentMisfit`. -/
theorem studentMisfit_def (nu : ℝ) (Dhat D : Matrix m n ℝ) :
    studentMisfit nu Dhat D = ∑ i, ∑ j, studentPenalty nu (Dhat i j - D i j) := rfl
@[simp, grind =] theorem studentMisfit_self (nu : ℝ) (D : Matrix m n ℝ) :
    studentMisfit nu D D = (Fintype.card m * Fintype.card n : ℝ) * Real.log nu := by
  simp [studentMisfit_def, Finset.sum_const, nsmul_eq_mul]; ring
/-- Symmetry of `studentMisfit` in its two matrix arguments. -/
theorem studentMisfit_comm (nu : ℝ) (Dhat D : Matrix m n ℝ) :
    studentMisfit nu Dhat D = studentMisfit nu D Dhat := by
  simp only [studentMisfit_def, ← neg_sub (Dhat _ _) (D _ _), studentPenalty_neg]
/-- Exact Fréchet derivative of `Dhat ↦ studentMisfit nu Dhat D` for $\nu > 0$. -/
theorem hasFDerivAt_studentMisfit {nu : ℝ} (hnu : 0 < nu) (Dhat D : Matrix m n ℝ) :
    HasFDerivAt (fun M : Matrix m n ℝ ↦ studentMisfit nu M D)
      (frobeniusInnerCLM (Matrix.of fun i j ↦ studentInfluence nu (Dhat i j - D i j))) Dhat :=
  hasFDerivAt_matrixResidualSum (hasDerivAt_studentPenalty hnu) Dhat D
/-- Assumption 1 holds for `studentMisfit` ($\nu > 0$). -/
theorem differentiable_studentMisfit {nu : ℝ} (hnu : 0 < nu) (D : Matrix m n ℝ) :
    Differentiable ℝ (fun Dhat : Matrix m n ℝ ↦ studentMisfit nu Dhat D) :=
  fun Dhat ↦ (hasFDerivAt_studentMisfit hnu Dhat D).differentiableAt
/-- On any nonempty matrix space, `Dhat ↦ studentMisfit nu Dhat D` is non-convex ($\nu > 0$). -/
theorem not_convexOn_studentMisfit [Nonempty m] [Nonempty n] {nu : ℝ} (hnu : 0 < nu)
    (D : Matrix m n ℝ) :
    ¬ ConvexOn ℝ Set.univ (fun Dhat : Matrix m n ℝ ↦ studentMisfit nu Dhat D) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨j₀⟩ := ‹Nonempty n›
  let E : Matrix m n ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  intro hconv; refine not_convexOn_studentPenalty hnu ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hconv.2 (Set.mem_univ (D + x • E)) (Set.mem_univ (D + y • E)) ha hb hab
  have hcomb : a • (D + x • E) + b • (D + y • E) = D + (a * x + b * y) • E := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (D i j) * hab
  set c : ℝ := ∑ i : m, ∑ j : n, if i = i₀ ∧ j = j₀ then 0 else Real.log nu
  have heval (t : ℝ) : studentMisfit nu (D + t • E) D = studentPenalty nu t + c := by
    rw [studentMisfit_def]; simpa [E, studentPenalty_zero] using
      sum_single_entry i₀ j₀ (studentPenalty nu) D t
  dsimp only at h; rw [hcomb, heval, heval, heval] at h; simp only [smul_eq_mul, mul_add] at h ⊢
  linarith [show a * c + b * c = c by linear_combination c * hab]

end StudentTMatrix
end StudentT

/-! ### 5. Probability densities and non-smoothness contrast (Figure 1 and Assumption 1) -/
section DensitiesAndNonSmoothness

/-- Standard Gaussian density $\frac{1}{\sqrt{2\pi}} \exp(-x^2 / 2)$ (Figure 1, left panel). -/
@[expose]
noncomputable def gaussianDensity (x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (2 * Real.pi)
/-- Definitional unfolding of `gaussianDensity`. -/
theorem gaussianDensity_def (x : ℝ) :
    gaussianDensity x = Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (2 * Real.pi) := rfl
@[simp, grind =] theorem gaussianDensity_neg (x : ℝ) :
    gaussianDensity (-x) = gaussianDensity x := by simp [gaussianDensity_def]
/-- Positivity of `gaussianDensity` everywhere on $\mathbb{R}$. -/
theorem gaussianDensity_pos (x : ℝ) :
    0 < gaussianDensity x := by rw [gaussianDensity_def]; positivity
/-- Normalization of `gaussianDensity` ($\int_{\mathbb{R}} p_{\mathrm{G}} = 1$). -/
theorem integral_gaussianDensity : ∫ x : ℝ, gaussianDensity x = 1 := by
  rw [show (fun x : ℝ ↦ gaussianDensity x) = fun x ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
    (Real.sqrt (2 * Real.pi))⁻¹ from funext fun x ↦ by rw [gaussianDensity_def, div_eq_mul_inv],
    integral_mul_const, integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi
      by ring]
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
/-- Negative log-likelihood of `gaussianDensity` equals `halfSqPenalty` plus a constant. -/
theorem neg_log_gaussianDensity (x : ℝ) : -Real.log (gaussianDensity x) =
    halfSqPenalty x + Real.log (Real.sqrt (2 * Real.pi)) := by
  rw [gaussianDensity_def, Real.log_div (Real.exp_ne_zero _) (Real.sqrt_pos.2
    (by positivity)).ne', Real.log_exp, halfSqPenalty_def]; ring
/-- Normalized Laplace density $p_{\mathrm{L}, b}(x) := \frac{b}{2} \exp(-b |x|)$. -/
@[expose]
noncomputable def laplaceDensity (b x : ℝ) : ℝ := (b / 2) * Real.exp (-b * |x|)
/-- Definitional unfolding of `laplaceDensity`. -/
theorem laplaceDensity_def (b x : ℝ) : laplaceDensity b x = (b / 2) * Real.exp (-b * |x|) := rfl
@[simp, grind =] theorem laplaceDensity_zero (b : ℝ) :
    laplaceDensity b 0 = b / 2 := by simp [laplaceDensity_def]
@[simp, grind =] theorem laplaceDensity_neg (b x : ℝ) :
    laplaceDensity b (-x) = laplaceDensity b x := by simp [laplaceDensity_def]
/-- Positivity of `laplaceDensity b` everywhere on $\mathbb{R}$ ($b > 0$). -/
theorem laplaceDensity_pos {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 < laplaceDensity b x := by rw [laplaceDensity_def]; positivity
private lemma integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ Real.exp (-b * |x|)) :=
  by rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
     exact integrableOn_union.2 ⟨(integrableOn_exp_mul_Iic hb 0).congr_fun (fun x hx ↦ by
       rw [abs_of_nonpos (Set.mem_Iic.1 hx), mul_neg, neg_mul, neg_neg]) measurableSet_Iic,
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) 0).congr_fun (fun x hx ↦ by
       rw [abs_of_pos (Set.mem_Ioi.1 hx)]) measurableSet_Ioi⟩
/-- Integrability of `laplaceDensity b` on $\mathbb{R}$ for $b > 0$. -/
theorem integrable_laplaceDensity {b : ℝ} (hb : 0 < b) : Integrable (laplaceDensity b) := by
  convert (integrable_exp_neg_mul_abs hb).const_mul (b / 2) using 1; ext x; rw [laplaceDensity_def]
/-- Normalization of `laplaceDensity b` ($\int_{\mathbb{R}} = 1$, $b > 0$). -/
theorem integral_laplaceDensity {b : ℝ} (hb : 0 < b) : ∫ x : ℝ, laplaceDensity b x = 1 := by
  have hsplit : ∫ x : ℝ, Real.exp (-b * |x|) = (∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * |x|)) +
      (∫ x in Set.Iic (0 : ℝ), Real.exp (-b * |x|)) := by
    rw [← integral_add_compl measurableSet_Ioi (integrable_exp_neg_mul_abs hb), Set.compl_Ioi]
  have hv1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * |x|) = 1 / b := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos (Set.mem_Ioi.1 hx)],
      show (fun x : ℝ ↦ Real.exp (-b * x)) = fun x ↦ Real.exp ((-b) * x) from funext fun x ↦ by
        rw [neg_mul], integral_exp_mul_Ioi (neg_lt_zero.2 hb) 0]; simp [div_neg, neg_div]
  have hv2 : ∫ x in Set.Iic (0 : ℝ), Real.exp (-b * |x|) = 1 / b := by
    rw [setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [abs_of_nonpos (Set.mem_Iic.1 hx), mul_neg, neg_mul, neg_neg],
      integral_exp_mul_Iic hb 0]; simp
  simp_rw [laplaceDensity_def, integral_const_mul]; rw [hsplit, hv1, hv2]; field_simp [hb.ne']; ring
/-- Negative log-likelihood of `laplaceDensity b` ($b > 0$): $b|x| - \log(b/2)$. -/
theorem neg_log_laplaceDensity {b : ℝ} (hb : 0 < b) (x : ℝ) :
    -Real.log (laplaceDensity b x) = b * |x| - Real.log (b / 2) := by
  rw [laplaceDensity_def, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]; ring
/-- Normalized Cauchy / Student's $t$ ($\nu = 1$) density $(\pi (1 + x^2))^{-1}$. -/
@[expose]
noncomputable def cauchyDensity (x : ℝ) : ℝ := (Real.pi * (1 + x ^ 2))⁻¹
/-- Definitional unfolding of `cauchyDensity`. -/
theorem cauchyDensity_def (x : ℝ) : cauchyDensity x = (Real.pi * (1 + x ^ 2))⁻¹ := rfl
@[simp, grind =] theorem cauchyDensity_zero :
    cauchyDensity 0 = Real.pi⁻¹ := by simp [cauchyDensity_def]
@[simp, grind =] theorem cauchyDensity_neg (x : ℝ) :
    cauchyDensity (-x) = cauchyDensity x := by simp [cauchyDensity_def]
/-- Positivity of `cauchyDensity` everywhere on $\mathbb{R}$. -/
theorem cauchyDensity_pos (x : ℝ) : 0 < cauchyDensity x := by rw [cauchyDensity_def]; positivity
/-- Normalization of `cauchyDensity` ($\int_{\mathbb{R}} p_{\mathrm{C}} = 1$). -/
theorem integral_cauchyDensity : ∫ x : ℝ, cauchyDensity x = 1 := by
  rw [show (fun x : ℝ ↦ cauchyDensity x) = fun x ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹ from
    funext fun x ↦ by rw [cauchyDensity_def, mul_inv],
    integral_const_mul, integral_univ_inv_one_add_sq]; exact inv_mul_cancel₀ Real.pi_ne_zero
/-- Negative log-likelihood of `cauchyDensity` equals `studentPenalty 1 x + log π`. -/
theorem neg_log_cauchyDensity (x : ℝ) :
    -Real.log (cauchyDensity x) = studentPenalty 1 x + Real.log Real.pi := by
  rw [cauchyDensity_def, Real.log_inv, neg_neg,
    Real.log_mul Real.pi_pos.ne' (by positivity : 1 + x ^ 2 ≠ 0), studentPenalty_def, add_comm]
/-- Failure of Assumption 1 for $t \mapsto |t|$: it is not differentiable at $0$. -/
theorem not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := fun hd ↦ by
  have h1 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (((hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun t ht ↦ abs_of_nonneg (Set.mem_Ici.1 ht))
      (by simp)).derivWithin (uniqueDiffWithinAt_Ici 0))
  have h2 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun t ht ↦ abs_of_nonpos
      (Set.mem_Iic.1 ht)) (by simp)).derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

section L1Matrix
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Entrywise $\ell_1$ matrix residual penalty $\sum_{i, j} |\hat{D}_{ij} - D_{ij}|$. -/
@[expose]
def l1Misfit (Dhat D : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, |Dhat i j - D i j|
/-- Definitional unfolding of `l1Misfit`. -/
theorem l1Misfit_def (Dhat D : Matrix m n ℝ) : l1Misfit Dhat D = ∑ i, ∑ j, |Dhat i j - D i j| := rfl
@[simp, grind =] theorem l1Misfit_self (D : Matrix m n ℝ) :
    l1Misfit D D = 0 := by simp [l1Misfit_def]

open scoped Matrix.Norms.Elementwise in
/-- Failure of Assumption 1 for `l1Misfit` on any nonempty matrix space at `Dhat = D`. -/
theorem not_differentiableAt_l1Misfit [Nonempty m] [Nonempty n] (D : Matrix m n ℝ) :
    ¬ DifferentiableAt ℝ (fun Dhat : Matrix m n ℝ ↦ l1Misfit Dhat D) D := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨j₀⟩ := ‹Nonempty n›
  let E : Matrix m n ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  intro hd
  have hL : DifferentiableAt ℝ (fun Dhat : Matrix m n ℝ ↦ l1Misfit Dhat D) (D + (0 : ℝ) • E) := by
    simpa only [zero_smul, add_zero] using hd
  have hcomp : HasDerivAt ((fun Dhat : Matrix m n ℝ ↦ l1Misfit Dhat D) ∘ fun t : ℝ ↦ D + t • E)
      (fderiv ℝ (fun Dhat : Matrix m n ℝ ↦ l1Misfit Dhat D) (D + (0 : ℝ) • E) E) 0 :=
    hL.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((((hasDerivAt_id (0 : ℝ)).smul_const E).const_add D).congr_deriv (one_smul ℝ E))
  have heq : ((fun Dhat : Matrix m n ℝ ↦ l1Misfit Dhat D) ∘ fun t : ℝ ↦ D + t • E) =
      fun t : ℝ ↦ |t| := by
    ext t; simp only [Function.comp_apply, l1Misfit_def]; simpa [E] using
      sum_single_entry i₀ j₀ abs D t
  rw [heq] at hcomp; exact not_differentiableAt_abs_zero hcomp.differentiableAt

end L1Matrix
end DensitiesAndNonSmoothness
end Papers.arxiv_1504_04677
