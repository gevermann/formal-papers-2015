module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ting-ting Feng, Gang Wu, and Yimin Wei,
"Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponential", arXiv:1503.04886 (v1),
https://arxiv.org/abs/1503.04886. Original paper copyright (c) 2015 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GohbergSemencul
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Definitions for Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponential

Core definitions, canonical operator-norm APIs, and algebraic/structural unfoldings for the exact
and inexact shift-and-invert Arnoldi approximations to the Toeplitz matrix exponential
`y(t) = exp(-t A) v` (`arXiv:1503.04886v1`, Sections 2–3):

1. **1-norm GSF and effective condition numbers**: `Papers.arxiv_1503_04886.gsfCondNumber`,
   `Papers.arxiv_1503_04886.effCondNumberI`, and `Papers.arxiv_1503_04886.effCondNumberII` on
   square real matrices `Matrix (Fin n) (Fin n) ℝ` using the induced `ℓ¹` matrix norm
   `Matrix.maxColL1Norm` and vector `ℓ¹` norm `Matrix.l1Norm`.
2. **Shift-and-invert operator and projected exponential curve**:
   `Papers.arxiv_1503_04886.shiftInvertMatrix` (`I + γ • A`),
   `Papers.arxiv_1503_04886.arnoldiExpCoeff` (`u_m(t) = exp(-(t/γ) (H_m⁻¹ - I)) (β e₀)`),
   `Papers.arxiv_1503_04886.arnoldiExpApprox` (`y_m(t) = V_m u_m(t)`), and
   `Papers.arxiv_1503_04886.arnoldiExpResidual` (`r_m(t) = -A y_m(t) - y_m'(t)` defined via
   Fréchet/time derivative `deriv`).
3. **Inexact shift-and-invert Arnoldi decomposition, backward perturbation, residuals, and
   stopping tolerances**: `Papers.arxiv_1503_04886.IsInexactShiftInvertArnoldi`,
   `Papers.arxiv_1503_04886.inexactShiftInvertPerturb`,
   `Papers.arxiv_1503_04886.inexactArnoldiComputedResidual`,
   `Papers.arxiv_1503_04886.inexactArnoldiTolerance`,
   `Papers.arxiv_1503_04886.inexactArnoldiToleranceGSF`, and
   `Papers.arxiv_1503_04886.practicalSysTolerance`.

## Main declarations

- `Papers.arxiv_1503_04886.gsfCondNumber`, `Papers.arxiv_1503_04886.effCondNumberI`,
  `Papers.arxiv_1503_04886.effCondNumberII`.
- `Papers.arxiv_1503_04886.shiftInvertMatrix`,
  `Papers.arxiv_1503_04886.isToeplitz_shiftInvertMatrix`.
- `Papers.arxiv_1503_04886.arnoldiExpCoeff`, `Papers.arxiv_1503_04886.arnoldiExpApprox`,
  `Papers.arxiv_1503_04886.arnoldiExpResidual`.
- `Papers.arxiv_1503_04886.IsInexactShiftInvertArnoldi`,
  `Papers.arxiv_1503_04886.inexactShiftInvertPerturb`,
  `Papers.arxiv_1503_04886.inexactArnoldiComputedResidual`.
- `Papers.arxiv_1503_04886.inexactArnoldiTolerance`,
  `Papers.arxiv_1503_04886.inexactArnoldiToleranceGSF`,
  `Papers.arxiv_1503_04886.practicalSysTolerance`.

## Source correspondence

Corresponds to `arXiv:1503.04886v1`:
- Section 2 (Eqs. (2.1)–(2.4) and unnumbered displays):
  `shiftInvertMatrix`, `arnoldiExpCoeff`, `arnoldiExpApprox`, `arnoldiExpResidual`.
- Section 3.1 (Definition 3.1, Eqs. (3.13)–(3.14)):
  `gsfCondNumber`, `effCondNumberI`, `effCondNumberII`.
- Section 3.2 (Eq. (3.24), Lemma 3.1 / Eq. (3.25), Eqs. (3.26)–(3.27), Theorem 3.3 / Eq. (3.32),
  Remark 3.3 / Eq. (3.33), Remark 3.4 / Eq. (3.34)):
  `IsInexactShiftInvertArnoldi`, `inexactShiftInvertPerturb`,
  `inexactArnoldiComputedResidual`, `inexactArnoldiTolerance`,
  `inexactArnoldiToleranceGSF`, `practicalSysTolerance`.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_1503_04886

/-! ### 1. GSF and Effective 1-Norm Condition Numbers -/

section ConditionNumbers

/-- The 1-norm Gohberg--Semencul condition number
`κ₁^{GSF}(T, x, y) = (‖T‖₁ * ‖y‖₁) / (|x 0| / ‖x‖₁)` associated with boundary-system vectors
`x, y : Fin n → ℝ` (`n ≥ 1`). -/
@[expose] noncomputable def gsfCondNumber {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) : ℝ :=
  (maxColL1Norm T * l1Norm y) / (|x 0| / l1Norm x)

/-- Definitional expansion of `gsfCondNumber`. -/
theorem gsfCondNumber_def {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    gsfCondNumber T x y = (maxColL1Norm T * l1Norm y) / (|x 0| / l1Norm x) := rfl

/-- Product-over-pivot form `(‖T‖₁ * ‖y‖₁ * ‖x‖₁) / |x 0|` of `gsfCondNumber`. -/
theorem gsfCondNumber_eq_mul_div {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    gsfCondNumber T x y = (maxColL1Norm T * l1Norm y * l1Norm x) / |x 0| := by
  rw [gsfCondNumber_def, div_div_eq_mul_div]

/-- `gsfCondNumber` is always nonnegative. -/
theorem gsfCondNumber_nonneg {n : ℕ} [NeZero n] (T : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) : 0 ≤ gsfCondNumber T x y := by
  rw [gsfCondNumber_def]
  have hx : 0 ≤ l1Norm x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy : 0 ≤ l1Norm y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact div_nonneg (mul_nonneg (maxColL1Norm_nonneg T) hy) (div_nonneg (abs_nonneg _) hx)

@[simp, grind =] theorem gsfCondNumber_zero_left {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    gsfCondNumber (0 : Matrix (Fin n) (Fin n) ℝ) x y = 0 := by
  simp [gsfCondNumber_def]

/-- Cline--Moler--Stewart--Wilkinson effective 1-norm condition number
`κ_{eff}^I(T, y) = ‖T‖₁ * ‖y‖₁ / ‖e_{n-1}‖₁ = ‖T‖₁ * ‖y‖₁` for `T y = e_{n-1}`. -/
@[expose] noncomputable def effCondNumberI {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    ℝ :=
  maxColL1Norm T * l1Norm y

/-- Definitional expansion of `effCondNumberI`. -/
theorem effCondNumberI_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    effCondNumberI T y = maxColL1Norm T * l1Norm y := rfl

/-- `effCondNumberI` is always nonnegative. -/
theorem effCondNumberI_nonneg {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    0 ≤ effCondNumberI T y :=
  mul_nonneg (maxColL1Norm_nonneg T) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp, grind =] theorem effCondNumberI_zero_left {n : ℕ} (y : Fin n → ℝ) :
    effCondNumberI (0 : Matrix (Fin n) (Fin n) ℝ) y = 0 := by
  simp [effCondNumberI_def]

/-- Li--Rice effective 1-norm condition number `κ_{eff}^{II}(T, y) = ‖T⁻¹‖₁ / ‖y‖₁`
for `T y = e_{n-1}` (since `‖e_{n-1}‖₁ = 1` for `n ≥ 1`). -/
@[expose] noncomputable def effCondNumberII {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    ℝ :=
  maxColL1Norm T⁻¹ / l1Norm y

/-- Definitional expansion of `effCondNumberII`. -/
theorem effCondNumberII_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    effCondNumberII T y = maxColL1Norm T⁻¹ / l1Norm y := rfl

/-- `effCondNumberII` is always nonnegative. -/
theorem effCondNumberII_nonneg {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    0 ≤ effCondNumberII T y :=
  div_nonneg (maxColL1Norm_nonneg T⁻¹) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

end ConditionNumbers

/-! ### 2. Shift-and-Invert Matrix and Arnoldi Exponential Approximation -/

section ShiftInvertExponential

/-- The shift-and-invert matrix `I + γ • A` of a square matrix `A` with shift parameter `γ`. -/
@[expose] def shiftInvertMatrix {I R : Type*} [DecidableEq I] [Semiring R]
    (γ : R) (A : Matrix I I R) : Matrix I I R :=
  1 + γ • A

/-- Definitional expansion of `shiftInvertMatrix`. -/
theorem shiftInvertMatrix_def {I R : Type*} [DecidableEq I] [Semiring R]
    (γ : R) (A : Matrix I I R) :
    shiftInvertMatrix γ A = 1 + γ • A := rfl

@[simp, grind =] theorem shiftInvertMatrix_zero_left {I R : Type*} [DecidableEq I]
    [Semiring R] (A : Matrix I I R) :
    shiftInvertMatrix (0 : R) A = 1 := by
  simp [shiftInvertMatrix_def]

@[simp, grind =] theorem shiftInvertMatrix_zero_right {I R : Type*} [DecidableEq I]
    [Semiring R] (γ : R) :
    shiftInvertMatrix γ (0 : Matrix I I R) = 1 := by
  simp [shiftInvertMatrix_def]

/-- If `A` is Toeplitz, then `shiftInvertMatrix γ A = 1 + γ • A` is Toeplitz. -/
theorem isToeplitz_shiftInvertMatrix {n : ℕ} {R : Type*} [Semiring R]
    (γ : R) {A : Matrix (Fin n) (Fin n) R} (hA : A.IsToeplitz) :
    (shiftInvertMatrix γ A).IsToeplitz := by
  rw [shiftInvertMatrix_def]
  exact isToeplitz_one.add (hA.smul γ)

/-- The compressed `m`-dimensional shift-and-invert Arnoldi exponential coefficient vector
`u_m(t) = exp(-(t / γ) • (H⁻¹ - I)) *ᵥ (β • e₀)` in `EuclideanSpace ℝ (Fin m)` (`m ≥ 1`). -/
@[expose] noncomputable def arnoldiExpCoeff {m : ℕ} [NeZero m] (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (NormedSpace.exp (-(t / γ) • (H⁻¹ - 1)) *ᵥ (β • Pi.single 0 1))

/-- Definitional expansion of `arnoldiExpCoeff`. -/
theorem arnoldiExpCoeff_def {m : ℕ} [NeZero m] (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    arnoldiExpCoeff γ H β t =
      WithLp.toLp 2 (NormedSpace.exp (-(t / γ) • (H⁻¹ - 1)) *ᵥ (β • Pi.single 0 1)) := rfl

@[simp, grind =] theorem arnoldiExpCoeff_ofLp {m : ℕ} [NeZero m] (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    (arnoldiExpCoeff γ H β t).ofLp =
      NormedSpace.exp (-(t / γ) • (H⁻¹ - 1)) *ᵥ (β • Pi.single 0 1) := rfl

@[simp, grind =] theorem arnoldiExpCoeff_at_zero {m : ℕ} [NeZero m] (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β : ℝ) :
    arnoldiExpCoeff γ H β 0 = WithLp.toLp 2 (β • Pi.single 0 1) := by
  simp [arnoldiExpCoeff_def]

@[simp, grind =] theorem arnoldiExpCoeff_zero_beta {m : ℕ} [NeZero m] (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    arnoldiExpCoeff γ H 0 t = 0 := by
  apply WithLp.ofLp_injective 2
  simp [arnoldiExpCoeff_def]

/-- The `m`-step shift-and-invert Arnoldi approximation `y_m(t) = V_m u_m(t)` in
`EuclideanSpace ℝ I` to `y(t) = exp(-t • A) v`. -/
@[expose] noncomputable def arnoldiExpApprox {I : Type*} {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    EuclideanSpace ℝ I :=
  V.toEuclideanLin (arnoldiExpCoeff γ H β t)

/-- Definitional expansion of `arnoldiExpApprox`. -/
theorem arnoldiExpApprox_def {I : Type*} {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    arnoldiExpApprox V γ H β t = V.toEuclideanLin (arnoldiExpCoeff γ H β t) := rfl

@[simp, grind =] theorem arnoldiExpApprox_ofLp {I : Type*}
    {m : ℕ} [NeZero m] (V : Matrix I (Fin m) ℝ) (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (β t : ℝ) :
    (arnoldiExpApprox V γ H β t).ofLp = V *ᵥ (arnoldiExpCoeff γ H β t).ofLp := by
  simp [arnoldiExpApprox_def, toLpLin_apply]

@[simp, grind =] theorem arnoldiExpApprox_zero_beta {I : Type*}
    {m : ℕ} [NeZero m] (V : Matrix I (Fin m) ℝ) (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    arnoldiExpApprox V γ H 0 t = 0 := by
  simp [arnoldiExpApprox_def]

/-- The exact ODE residual `r_m(t) = -A y_m(t) - y_m'(t)` of the shift-and-invert Arnoldi
approximation `y_m(t) = V_m u_m(t)` with respect to `y'(t) = -A y(t)`. -/
@[expose] noncomputable def arnoldiExpResidual {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    [NeZero m] (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) : EuclideanSpace ℝ I :=
  -A.toEuclideanLin (arnoldiExpApprox V γ H β t) - deriv (arnoldiExpApprox V γ H β) t

/-- Definitional expansion of `arnoldiExpResidual`. -/
theorem arnoldiExpResidual_def {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} [NeZero m]
    (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (β t : ℝ) :
    arnoldiExpResidual A V γ H β t =
      -A.toEuclideanLin (arnoldiExpApprox V γ H β t) - deriv (arnoldiExpApprox V γ H β) t := rfl

end ShiftInvertExponential

/-! ### 3. Inexact Shift-and-Invert Arnoldi Relation, Perturbation, and Stopping Criteria -/

section InexactShiftInvertArnoldi

/-- An `m`-step **inexact shift-and-invert Arnoldi decomposition**:
`(I + γ A)⁻¹ V_m + F_m = V_m H̃_m + h̃_{m+1,m} v_{m+1} e_{m-1}ᵀ`, where `V_m` has orthonormal
columns (`V_mᴴ * V_m = 1`), `v_{m+1}` is orthogonal to `V_m` and normalized (`‖v_{m+1}‖ = 0` or
`1`), and `H̃_m` is upper Hessenberg. -/
@[expose] def IsInexactShiftInvertArnoldi {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (γ : ℝ) (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (F : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (hSub : ℝ) (vNext : EuclideanSpace ℝ I) : Prop :=
  Vᴴ * V = 1 ∧ Vᴴ.toEuclideanLin vNext = 0 ∧ (‖vNext‖ = 0 ∨ ‖vNext‖ = 1) ∧
    H.IsUpperHessenberg ∧
    (shiftInvertMatrix γ A)⁻¹ * V + F = V * H + Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then hSub * vNext.ofLp i else 0

/-- Definitional expansion of `IsInexactShiftInvertArnoldi`. -/
theorem isInexactShiftInvertArnoldi_def {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (γ : ℝ) (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (F : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (hSub : ℝ) (vNext : EuclideanSpace ℝ I) :
    IsInexactShiftInvertArnoldi γ A V F H hSub vNext ↔
      Vᴴ * V = 1 ∧ Vᴴ.toEuclideanLin vNext = 0 ∧ (‖vNext‖ = 0 ∨ ‖vNext‖ = 1) ∧
        H.IsUpperHessenberg ∧
        (shiftInvertMatrix γ A)⁻¹ * V + F = V * H + Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then hSub * vNext.ofLp i else 0 := Iff.rfl

/-- Simplification characterization of `IsInexactShiftInvertArnoldi`. -/
@[grind =] theorem isInexactShiftInvertArnoldi_iff {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} {γ : ℝ} {A : Matrix I I ℝ} {V : Matrix I (Fin m) ℝ} {F : Matrix I (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} {hSub : ℝ} {vNext : EuclideanSpace ℝ I} :
    IsInexactShiftInvertArnoldi γ A V F H hSub vNext ↔
      Vᴴ * V = 1 ∧ Vᴴ.toEuclideanLin vNext = 0 ∧ (‖vNext‖ = 0 ∨ ‖vNext‖ = 1) ∧
        H.IsUpperHessenberg ∧
        (shiftInvertMatrix γ A)⁻¹ * V + F = V * H + Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then hSub * vNext.ofLp i else 0 := Iff.rfl

/-- At zero inexactness (`F = 0`), `IsInexactShiftInvertArnoldi` coincides with the exact
`IsArnoldiDecomp` for `(I + γ A)⁻¹`. -/
theorem isInexactShiftInvertArnoldi_zero_iff {I : Type*} [Fintype I]
    [DecidableEq I] {m : ℕ} (γ : ℝ) (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (hSub : ℝ) (vNext : EuclideanSpace ℝ I) :
    IsInexactShiftInvertArnoldi γ A V 0 H hSub vNext ↔
      ((shiftInvertMatrix γ A)⁻¹).IsArnoldiDecomp V H hSub vNext := by
  simp [isInexactShiftInvertArnoldi_def]

/-- Galerkin compression identity `H̃_m = V_mᵀ ((I + γ A)⁻¹ + F_m V_mᵀ) V_m` for an inexact
shift-and-invert Arnoldi decomposition. -/
theorem IsInexactShiftInvertArnoldi.transpose_mul_add_mul {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} {γ : ℝ} {A : Matrix I I ℝ} {V : Matrix I (Fin m) ℝ} {F : Matrix I (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} {hSub : ℝ} {vNext : EuclideanSpace ℝ I}
    (h : IsInexactShiftInvertArnoldi γ A V F H hSub vNext) :
    Vᵀ * ((shiftInvertMatrix γ A)⁻¹ + F * Vᵀ) * V = H := by
  have harn : ((shiftInvertMatrix γ A)⁻¹ + F * Vᵀ).IsArnoldiDecomp V H hSub vNext := by
    rw [isArnoldiDecomp_iff]
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    have hVt : Vᵀ * V = 1 := by simpa [conjTranspose_eq_transpose_of_trivial] using h.1
    rw [Matrix.add_mul, Matrix.mul_assoc F Vᵀ V, hVt, Matrix.mul_one, h.2.2.2.2]
  simpa [conjTranspose_eq_transpose_of_trivial] using harn.conjTranspose_mul_mul

/-- The backward operator perturbation `G = -(1 / γ) • (I + γ A) * F_m * H̃_m⁻¹ * V_mᵀ` associated
with an inexact shift-and-invert Arnoldi decomposition. -/
@[expose] noncomputable def inexactShiftInvertPerturb {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} (γ : ℝ) (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (F : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) : Matrix I I ℝ :=
  -(γ⁻¹ • (shiftInvertMatrix γ A * F * H⁻¹ * Vᵀ))

/-- Definitional expansion of `inexactShiftInvertPerturb`. -/
theorem inexactShiftInvertPerturb_def {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (γ : ℝ) (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (F : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    inexactShiftInvertPerturb γ A V F H =
      -(γ⁻¹ • (shiftInvertMatrix γ A * F * H⁻¹ * Vᵀ)) := rfl

@[simp, grind =] theorem inexactShiftInvertPerturb_zero_error {I : Type*} [Fintype I]
    [DecidableEq I] {m : ℕ} (γ : ℝ) (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    inexactShiftInvertPerturb γ A V 0 H = 0 := by
  simp [inexactShiftInvertPerturb_def]

/-- The computed residual `r^{comp}(t) = -(A + G) V_m u_m(t) - V_m u_m'(t)` of the inexact
shift-and-invert Arnoldi method. -/
@[expose] noncomputable def inexactArnoldiComputedResidual {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (F : Matrix I (Fin m) ℝ)
    (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) : EuclideanSpace ℝ I :=
  -(A + inexactShiftInvertPerturb γ A V F H).toEuclideanLin (arnoldiExpApprox V γ H β t) -
    deriv (arnoldiExpApprox V γ H β) t

/-- Definitional expansion of `inexactArnoldiComputedResidual`. -/
theorem inexactArnoldiComputedResidual_def {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ) (F : Matrix I (Fin m) ℝ)
    (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    inexactArnoldiComputedResidual A V F γ H β t =
      -(A + inexactShiftInvertPerturb γ A V F H).toEuclideanLin (arnoldiExpApprox V γ H β t) -
        deriv (arnoldiExpApprox V γ H β) t := rfl

/-- At zero inexactness (`F = 0`), the computed residual coincides with the exact residual. -/
@[simp, grind =] theorem inexactArnoldiComputedResidual_zero_error {I : Type*} [Fintype I]
    [DecidableEq I] {m : ℕ} [NeZero m] (A : Matrix I I ℝ) (V : Matrix I (Fin m) ℝ)
    (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    inexactArnoldiComputedResidual A V 0 γ H β t = arnoldiExpResidual A V γ H β t := by
  simp [inexactArnoldiComputedResidual_def, arnoldiExpResidual_def]

section StoppingTolerances

open scoped Matrix.Norms.L2Operator

/-- Theoretical Toeplitz-system accuracy threshold
`((|x 0| / ‖x‖₁) / (‖I + γ A‖₂ * ‖y‖₁)) * (|γ| * tolExp / (6 * √m * ‖H̃_m⁻¹‖₂ * ‖u_m(t)‖₂))`
ensuring that the residual discrepancy is controlled by `tolExp`. -/
@[expose] noncomputable def inexactArnoldiTolerance {n m : ℕ} [NeZero n] [NeZero m]
    (γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t tolExp : ℝ) : ℝ :=
  ((|x 0| / l1Norm x) / (‖shiftInvertMatrix γ A‖ * l1Norm y)) *
    ((|γ| * tolExp) / (6 * Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖))

/-- Definitional expansion of `inexactArnoldiTolerance`. -/
theorem inexactArnoldiTolerance_def {n m : ℕ} [NeZero n] [NeZero m]
    (γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t tolExp : ℝ) :
    inexactArnoldiTolerance γ A x y H β t tolExp =
      ((|x 0| / l1Norm x) / (‖shiftInvertMatrix γ A‖ * l1Norm y)) *
        ((|γ| * tolExp) / (6 * Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖)) := rfl

/-- Reformulated GSF-condition-number stopping threshold
`(1 / κ₁^{GSF}(I + γ A)) *`
`(|γ| * ‖I + γ A‖₁ * tolExp / (6 * √m * ‖I + γ A‖₂ * ‖H̃_m⁻¹‖₂ * ‖u_m(t)‖₂))`. -/
@[expose] noncomputable def inexactArnoldiToleranceGSF {n m : ℕ} [NeZero n] [NeZero m]
    (γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t tolExp : ℝ) : ℝ :=
  (1 / gsfCondNumber (shiftInvertMatrix γ A) x y) *
    ((|γ| * maxColL1Norm (shiftInvertMatrix γ A) * tolExp) /
      (6 * Real.sqrt m * ‖shiftInvertMatrix γ A‖ * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖))

/-- Definitional expansion of `inexactArnoldiToleranceGSF`. -/
theorem inexactArnoldiToleranceGSF_def {n m : ℕ} [NeZero n] [NeZero m]
    (γ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t tolExp : ℝ) :
    inexactArnoldiToleranceGSF γ A x y H β t tolExp =
      (1 / gsfCondNumber (shiftInvertMatrix γ A) x y) *
        ((|γ| * maxColL1Norm (shiftInvertMatrix γ A) * tolExp) /
          (6 * Real.sqrt m * ‖shiftInvertMatrix γ A‖ * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖)) := rfl

/-- Practical a priori Toeplitz-solver stopping tolerance
`(|γ| / (6 * √m * max {‖fcol‖₂, ‖frow‖₂})) * tolExp`, where `fcol` and `frow` are the first column
and first row of `I + γ A`. -/
@[expose] noncomputable def practicalSysTolerance {n : ℕ} [NeZero n] (m : ℕ) (γ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (tolExp : ℝ) : ℝ :=
  let T := shiftInvertMatrix γ A
  (|γ| / (6 * Real.sqrt m *
    max ‖WithLp.toLp 2 (fun i ↦ T i 0)‖ ‖WithLp.toLp 2 (fun j ↦ T 0 j)‖)) * tolExp

/-- Definitional expansion of `practicalSysTolerance`. -/
theorem practicalSysTolerance_def {n : ℕ} [NeZero n] (m : ℕ) (γ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (tolExp : ℝ) :
    practicalSysTolerance m γ A tolExp =
      (|γ| / (6 * Real.sqrt m * max
        ‖WithLp.toLp 2 (fun i ↦ shiftInvertMatrix γ A i 0)‖
        ‖WithLp.toLp 2 (fun j ↦ shiftInvertMatrix γ A 0 j)‖)) * tolExp := rfl

end StoppingTolerances

end InexactShiftInvertArnoldi

end Papers.arxiv_1503_04886
