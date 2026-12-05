module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, M. V.
   Melikian, "Phase diagram for one-way traffic flow with local control", arXiv:1512.08185 (v1),
   https://arxiv.org/abs/1512.08185. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_08185.Defs
public import Papers.arxiv_1512_08185.ODE
public import Papers.arxiv_1512_08185.Spectrum
public import Papers.arxiv_1512_08185.BromwichIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Restricted Stability Contour Geometry, Nonvanishing, and Basic Properties

This module constructs the closed piecewise-smooth left-half-plane contour `Γ = Γ₊ ∪ Γ₋ ∪ Γ₀`
used in the underdamped and restricted stability regimes (`0 < α ≤ 2ω`), establishes its
endpoint/conjugate symmetries and characteristic-polynomial lower bounds, defines the piecewise
continuity predicate `GammaCont`, and proves contour linearity, conjugate symmetry, and FTC
annihilation (`gammaIntegral_pow_mul_exp_eq_zero`).

## Main declarations

- `Papers.arxiv_1512_08185.zUpper`, `Papers.arxiv_1512_08185.zLower`,
  `Papers.arxiv_1512_08185.zVert`, `Papers.arxiv_1512_08185.gammaIntegral`: parameterized
  upper arc `Γ₊`, lower arc `Γ₋`, vertical imaginary-axis chord `Γ₀`, and contour integral.
- `Papers.arxiv_1512_08185.gammaKernel`, `Papers.arxiv_1512_08185.gammaLinearTerm`,
  `Papers.arxiv_1512_08185.gammaForcingTerm`: scalar contour kernels and homogeneous/forced
  solution components.
- `Papers.arxiv_1512_08185.zPolePlus`, `Papers.arxiv_1512_08185.zPoleMinus`,
  `Papers.arxiv_1512_08185.gammaTheta`, `Papers.arxiv_1512_08185.GammaCont`: complex poles,
  contour endpoint angle `arcsin(r / ω)`, and piecewise contour-continuity predicate.
- `Papers.arxiv_1512_08185.norm_charPolyC_zUpper_ge`,
  `Papers.arxiv_1512_08185.norm_charPolyC_zLower_ge`,
  `Papers.arxiv_1512_08185.norm_charPolyC_zVert_ge`: nonvanishing and `ω²` lower bounds on `Γ`.
- `Papers.arxiv_1512_08185.gammaKernel_im_eq_zero`,
  `Papers.arxiv_1512_08185.gammaIntegral_pow_mul_exp_eq_zero`: real-valuedness of `gammaKernel`
  and contour annihilation of `z^p e^{t z}`.

## Source correspondence

Corresponds to the construction and properties (1)–(3) of the restricted contour `Γ` in Section 3.4
(proof of Lemma 3, lines 854–920) of `arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

None in this contour-geometry module (the parameter typo `\sqrt{2} ≤ α ≤ 2ω` in Lemma 3 on
line 836 is documented in `RestrictedStability.lean` and `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory intervalIntegral Complex

/-! ### Parameterized Contour Definitions -/

/-- Upper circular arc `Γ₊` of radius `ω` centered at `z₁ = -α/2 + i r`. -/
noncomputable def zUpper (α ω θ : ℝ) : ℂ :=
  ((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ) +
    (ω : ℂ) * Complex.exp (I * (θ : ℂ))

theorem zUpper_def (α ω : ℝ) :
    zUpper α ω = fun θ : ℝ ↦
      ((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ) +
        (ω : ℂ) * Complex.exp (I * (θ : ℂ)) := by
  rfl

@[simp]
theorem zUpper_apply (α ω θ : ℝ) :
    zUpper α ω θ =
      ((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ) +
        (ω : ℂ) * Complex.exp (I * (θ : ℂ)) := by
  rfl

@[fun_prop]
theorem continuous_zUpper (α ω : ℝ) : Continuous (zUpper α ω) := by
  simp only [zUpper_def]
  fun_prop

/-- Lower circular arc `Γ₋` of radius `ω` centered at `z₂ = -α/2 - i r`. -/
noncomputable def zLower (α ω θ : ℝ) : ℂ :=
  ((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ) +
    (ω : ℂ) * Complex.exp (I * (θ : ℂ))

theorem zLower_def (α ω : ℝ) :
    zLower α ω = fun θ : ℝ ↦
      ((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ) +
        (ω : ℂ) * Complex.exp (I * (θ : ℂ)) := by
  rfl

@[simp]
theorem zLower_apply (α ω θ : ℝ) :
    zLower α ω θ =
      ((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ) +
        (ω : ℂ) * Complex.exp (I * (θ : ℂ)) := by
  rfl

@[fun_prop]
theorem continuous_zLower (α ω : ℝ) : Continuous (zLower α ω) := by
  simp only [zLower_def]
  fun_prop

/-- Vertical imaginary-axis chord `Γ₀` parameterized by `y ↦ i y`. -/
noncomputable def zVert (y : ℝ) : ℂ :=
  I * (y : ℂ)

theorem zVert_def : zVert = fun y : ℝ ↦ I * (y : ℂ) := by
  rfl

@[simp]
theorem zVert_apply (y : ℝ) : zVert y = I * (y : ℂ) := by
  rfl

@[fun_prop]
theorem continuous_zVert : Continuous zVert := by
  simp only [zVert_def]
  fun_prop

/-- Counterclockwise contour integral over the piecewise `C¹` closed loop `Γ = Γ₊ ∪ Γ₋ ∪ Γ₀`. -/
noncomputable def gammaIntegral (α ω : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ θ in Real.arcsin (underdampedTau α ω / ω)..
      (Real.pi + Real.arcsin (underdampedTau α ω / ω)),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ)) +
    (∫ θ in (Real.pi - Real.arcsin (underdampedTau α ω / ω))..
        (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω)),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ)) +
    (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * f (zVert y))

theorem gammaIntegral_def (α ω : ℝ) :
    gammaIntegral α ω = fun f ↦
      (∫ θ in Real.arcsin (underdampedTau α ω / ω)..
          (Real.pi + Real.arcsin (underdampedTau α ω / ω)),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ)) +
      (∫ θ in (Real.pi - Real.arcsin (underdampedTau α ω / ω))..
          (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω)),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ)) +
      (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * f (zVert y)) := by
  rfl

@[simp]
theorem gammaIntegral_apply (α ω : ℝ) (f : ℂ → ℂ) :
    gammaIntegral α ω f =
      (∫ θ in Real.arcsin (underdampedTau α ω / ω)..
          (Real.pi + Real.arcsin (underdampedTau α ω / ω)),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ)) +
      (∫ θ in (Real.pi - Real.arcsin (underdampedTau α ω / ω))..
          (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω)),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ)) +
      (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * f (zVert y)) := by
  rfl

/-- Scalar contour kernel along `Γ` with polynomial weight `z^p` and transfer power `φ(z)^m`. -/
noncomputable def gammaKernel (α ω : ℝ) (m p : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi * I)) *
    gammaIntegral α ω (fun z ↦
      z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z)

theorem gammaKernel_def (α ω : ℝ) (m p : ℕ) :
    gammaKernel α ω m p = fun t : ℝ ↦
      (1 / (2 * Real.pi * I)) *
        gammaIntegral α ω (fun z ↦
          z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z) := by
  rfl

@[simp]
theorem gammaKernel_apply (α ω : ℝ) (m p : ℕ) (t : ℝ) :
    gammaKernel α ω m p t =
      (1 / (2 * Real.pi * I)) *
        gammaIntegral α ω (fun z ↦
          z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z) := by
  rfl

/-- Homogeneous initial-condition sum along `Γ` for particle `k` at time `t`. -/
noncomputable def gammaLinearTerm (α ω : ℝ) (qInit vInit : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range k,
    (((α : ℂ) * gammaKernel α ω j 0 t + gammaKernel α ω j 1 t) * (qInit (k - j) : ℂ) +
      gammaKernel α ω j 0 t * (vInit (k - j) : ℂ))

theorem gammaLinearTerm_def (α ω : ℝ) (qInit vInit : ℕ → ℝ) (k : ℕ) :
    gammaLinearTerm α ω qInit vInit k = fun t ↦
      ∑ j ∈ Finset.range k,
        (((α : ℂ) * gammaKernel α ω j 0 t + gammaKernel α ω j 1 t) * (qInit (k - j) : ℂ) +
          gammaKernel α ω j 0 t * (vInit (k - j) : ℂ)) := by
  rfl

@[simp]
theorem gammaLinearTerm_apply (α ω : ℝ) (qInit vInit : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    gammaLinearTerm α ω qInit vInit k t =
      ∑ j ∈ Finset.range k,
        (((α : ℂ) * gammaKernel α ω j 0 t + gammaKernel α ω j 1 t) * (qInit (k - j) : ℂ) +
          gammaKernel α ω j 0 t * (vInit (k - j) : ℂ)) := by
  rfl

/-- Leader-forcing convolution along `Γ` for particle `k` at time `t`. -/
noncomputable def gammaForcingTerm (α ω : ℝ) (q₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (ω ^ 2 : ℂ) * ∫ u in (0 : ℝ)..t, gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ)

theorem gammaForcingTerm_def (α ω : ℝ) (q₀ : ℝ → ℝ) (k : ℕ) :
    gammaForcingTerm α ω q₀ k = fun t ↦
      (ω ^ 2 : ℂ) * ∫ u in (0 : ℝ)..t, gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ) := by
  rfl

@[simp]
theorem gammaForcingTerm_apply (α ω : ℝ) (q₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    gammaForcingTerm α ω q₀ k t =
      (ω ^ 2 : ℂ) * ∫ u in (0 : ℝ)..t, gammaKernel α ω (k - 1) 0 (t - u) * (q₀ u : ℂ) := by
  rfl

/-! ### Parameter Geometry, Endpoints, and Nonvanishing -/

/-- Upper characteristic root `z₁ = -α / 2 + i r`. -/
noncomputable def zPolePlus (α ω : ℝ) : ℂ :=
  ((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ)

theorem zPolePlus_def (α : ℝ) :
    zPolePlus α = fun ω ↦ ((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ) := by
  rfl

@[simp]
theorem zPolePlus_apply (α ω : ℝ) :
    zPolePlus α ω = ((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ) := by
  rfl

/-- Lower characteristic root `z₂ = -α / 2 - i r`. -/
noncomputable def zPoleMinus (α ω : ℝ) : ℂ :=
  ((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ)

theorem zPoleMinus_def (α : ℝ) :
    zPoleMinus α = fun ω ↦ ((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ) := by
  rfl

@[simp]
theorem zPoleMinus_apply (α ω : ℝ) :
    zPoleMinus α ω = ((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ) := by
  rfl

/-- Contour endpoint angle `θ₁ = arcsin(r / ω)`. -/
noncomputable def gammaTheta (α ω : ℝ) : ℝ :=
  Real.arcsin (underdampedTau α ω / ω)

theorem gammaTheta_def (α : ℝ) :
    gammaTheta α = fun ω ↦ Real.arcsin (underdampedTau α ω / ω) := by
  rfl

@[simp]
theorem gammaTheta_apply (α ω : ℝ) :
    gammaTheta α ω = Real.arcsin (underdampedTau α ω / ω) := by
  rfl

/-- Nonnegativity of `underdampedTau α ω` for all `α, ω`. -/
theorem underdampedTau_nonneg (α ω : ℝ) : 0 ≤ underdampedTau α ω := by
  rw [underdampedTau_def]; exact Real.sqrt_nonneg _

/-- Identity `underdampedTau α ω ^ 2 = ω ^ 2 - α ^ 2 / 4` when `0 ≤ α ≤ 2 ω`. -/
theorem underdampedTau_sq_of_le {α ω : ℝ} (hα0 : 0 ≤ α) (hω : 0 ≤ ω) (hα : α ≤ 2 * ω) :
    underdampedTau α ω ^ 2 = ω ^ 2 - α ^ 2 / 4 := by
  rw [underdampedTau_def, Real.sq_sqrt (by nlinarith)]

/-- Strict bound `underdampedTau α ω < ω` when `0 < α ≤ 2 ω`. -/
theorem underdampedTau_lt_omega {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    underdampedTau α ω < ω := by
  have hsq : underdampedTau α ω ^ 2 < ω ^ 2 := by
    rw [underdampedTau_sq_of_le hα0.le hω.le hα]; nlinarith
  nlinarith [underdampedTau_nonneg α ω]

/-- Upper bound `underdampedTau α ω ≤ ω / √2` in the restricted stability band `√2 ω ≤ α ≤ 2ω`.
-/
theorem underdampedTau_le_div_sqrt_two {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α)
    (hα_high : α ≤ 2 * ω) :
    underdampedTau α ω ≤ ω / √2 := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα_low
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hαsq : 2 * ω ^ 2 ≤ α ^ 2 := by
    calc 2 * ω ^ 2 = (√2 * ω) ^ 2 := by rw [mul_pow, hsq2]
      _ ≤ α ^ 2 := by nlinarith [show 0 ≤ √2 * ω by positivity]
  have htau_sq : underdampedTau α ω ^ 2 ≤ (ω / √2) ^ 2 := by
    rw [underdampedTau_sq_of_le hα0 hω.le hα_high, div_pow, hsq2]
    linarith
  nlinarith [underdampedTau_nonneg α ω, show 0 ≤ ω / √2 by positivity]

/-- Nonnegativity `0 ≤ gammaTheta α ω` for `ω > 0`. -/
theorem gammaTheta_nonneg {α ω : ℝ} (hω : 0 < ω) : 0 ≤ gammaTheta α ω :=
  Real.arcsin_nonneg.mpr (div_nonneg (underdampedTau_nonneg α ω) hω.le)

/-- Strict upper bound `gammaTheta α ω < π / 2` for `0 < α ≤ 2ω`. -/
theorem gammaTheta_lt_pi_div_two {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    gammaTheta α ω < Real.pi / 2 :=
  Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hω).mpr (underdampedTau_lt_omega hα0 hω hα))

/-- Upper bound `gammaTheta α ω ≤ π / 4` in the restricted stability band `√2 ω ≤ α ≤ 2ω`. -/
theorem gammaTheta_le_pi_div_four {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α)
    (hα_high : α ≤ 2 * ω) :
    gammaTheta α ω ≤ Real.pi / 4 := by
  have hle : underdampedTau α ω / ω ≤ √2 / 2 := by
    have h1 := underdampedTau_le_div_sqrt_two hω hα_low hα_high
    have h2 : ω / √2 / ω = √2 / 2 := by
      have hs2 : √2 ≠ 0 := by positivity
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hω.ne', hs2]
      nlinarith
    calc underdampedTau α ω / ω ≤ (ω / √2) / ω := div_le_div_of_nonneg_right h1 hω.le
      _ = √2 / 2 := h2
  have hsqrt4 : (√4 : ℝ) = 2 :=
    calc (√4 : ℝ) = √(2 ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hmem : underdampedTau α ω / ω ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg (underdampedTau_nonneg α ω) hω.le],
      le_trans hle (by nlinarith [Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4), hsqrt4])⟩
  have hpi4 : Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact (Real.arcsin_le_iff_le_sin hmem hpi4).mpr (by simpa [Real.sin_pi_div_four] using hle)

/-- Sine of the contour endpoint angle `sin(gammaTheta α ω) = r / ω`. -/
theorem sin_gammaTheta {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    Real.sin (gammaTheta α ω) = underdampedTau α ω / ω := by
  have hnn : 0 ≤ underdampedTau α ω / ω := div_nonneg (underdampedTau_nonneg α ω) hω.le
  have hlt : underdampedTau α ω / ω ≤ 1 :=
    ((div_lt_one hω).mpr (underdampedTau_lt_omega hα0 hω hα)).le
  exact Real.sin_arcsin (by linarith) hlt

/-- Cosine of the contour endpoint angle `cos(gammaTheta α ω) = α / (2 ω)`. -/
theorem cos_gammaTheta {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    Real.cos (gammaTheta α ω) = α / (2 * ω) := by
  rw [gammaTheta_apply, Real.cos_arcsin]
  have hsq : 1 - (underdampedTau α ω / ω) ^ 2 = (α / (2 * ω)) ^ 2 := by
    rw [div_pow, underdampedTau_sq_of_le hα0.le hω.le hα]
    field_simp [hω.ne']
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Endpoint complex identity `ω exp(i γ_θ) = α / 2 + i r`. -/
theorem omega_mul_cexp_gammaTheta {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    (ω : ℂ) * Complex.exp (I * (gammaTheta α ω : ℂ)) =
      ((α / 2 : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ) := by
  rw [mul_comm I, Complex.exp_mul_I]
  have hc : Complex.cos (gammaTheta α ω : ℂ) = ((α / (2 * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, cos_gammaTheta hα0 hω hα]
  have hs : Complex.sin (gammaTheta α ω : ℂ) = ((underdampedTau α ω / ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, sin_gammaTheta hα0 hω hα]
  rw [hc, hs]
  push_cast
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  field_simp [hωc]

/-- Factorization `charPolyC α ω z = (z - zPolePlus α ω) * (z - zPoleMinus α ω)`. -/
theorem charPolyC_eq_mul_poles {α ω : ℝ} (hα0 : 0 ≤ α) (hω : 0 ≤ ω) (hα : α ≤ 2 * ω)
    (z : ℂ) :
    charPolyC α ω z = (z - zPolePlus α ω) * (z - zPoleMinus α ω) := by
  have hτ : (underdampedTau α ω : ℂ) ^ 2 = ((ω ^ 2 - α ^ 2 / 4 : ℝ) : ℂ) := by
    exact_mod_cast underdampedTau_sq_of_le hα0 hω hα
  rw [charPolyC_apply, zPolePlus_apply, zPoleMinus_apply]
  calc z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)
      = (z + (α : ℂ) / 2) ^ 2 + ((ω ^ 2 - α ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
    _ = (z + (α : ℂ) / 2) ^ 2 - (I * (underdampedTau α ω : ℂ)) ^ 2 := by
        rw [← hτ, mul_pow, I_sq]; ring
    _ = (z - (((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ))) *
          (z - (((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ))) := by push_cast; ring

/-- Upper arc `Γ₊` starts at `2 i r = zVert (2 * r)`. -/
theorem zUpper_start {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    zUpper α ω (Real.arcsin (underdampedTau α ω / ω)) = zVert (2 * underdampedTau α ω) := by
  rw [zUpper_apply, zVert_apply, ← gammaTheta_apply, omega_mul_cexp_gammaTheta hα0 hω hα]
  push_cast
  ring

/-- Upper arc `Γ₊` ends at `-α`. -/
theorem zUpper_end {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    zUpper α ω (Real.pi + Real.arcsin (underdampedTau α ω / ω)) = -(α : ℂ) := by
  rw [zUpper_apply, ← gammaTheta_apply]
  have hexp : Complex.exp (I * ((Real.pi + gammaTheta α ω : ℝ) : ℂ)) =
      -Complex.exp (I * (gammaTheta α ω : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm I, Complex.exp_pi_mul_I]
    ring
  rw [hexp, mul_neg, omega_mul_cexp_gammaTheta hα0 hω hα]
  push_cast
  ring

/-- Lower arc `Γ₋` starts at `-α`. -/
theorem zLower_start {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    zLower α ω (Real.pi - Real.arcsin (underdampedTau α ω / ω)) = -(α : ℂ) := by
  have hexp : Complex.exp (I * ((Real.pi - gammaTheta α ω : ℝ) : ℂ)) =
      Complex.cos ((Real.pi - gammaTheta α ω : ℝ) : ℂ) +
        Complex.sin ((Real.pi - gammaTheta α ω : ℝ) : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]
  rw [zLower_apply, ← gammaTheta_apply, hexp]
  have hc : Complex.cos ((Real.pi - gammaTheta α ω : ℝ) : ℂ) = -((α / (2 * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_sub, cos_gammaTheta hα0 hω hα, Complex.ofReal_neg]
  have hs : Complex.sin ((Real.pi - gammaTheta α ω : ℝ) : ℂ) =
      ((underdampedTau α ω / ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_sub, sin_gammaTheta hα0 hω hα]
  rw [hc, hs]
  push_cast
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  field_simp [hωc]
  ring

/-- Lower arc `Γ₋` ends at `-2 i r = zVert (-2 * r)`. -/
theorem zLower_end {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω) :
    zLower α ω (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω)) =
      zVert (-2 * underdampedTau α ω) := by
  have hexp : Complex.exp (I * ((2 * Real.pi - gammaTheta α ω : ℝ) : ℂ)) =
      Complex.cos ((2 * Real.pi - gammaTheta α ω : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi - gammaTheta α ω : ℝ) : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]
  rw [zLower_apply, zVert_apply, ← gammaTheta_apply, hexp]
  have hc : Complex.cos ((2 * Real.pi - gammaTheta α ω : ℝ) : ℂ) = ((α / (2 * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_two_pi_sub, cos_gammaTheta hα0 hω hα]
  have hs : Complex.sin ((2 * Real.pi - gammaTheta α ω : ℝ) : ℂ) =
      -((underdampedTau α ω / ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_two_pi_sub, sin_gammaTheta hα0 hω hα, Complex.ofReal_neg]
  rw [hc, hs]
  push_cast
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  field_simp [hωc]
  ring

/-- Conjugate symmetry relating the upper and lower circular arcs. -/
theorem conj_zUpper (α ω θ : ℝ) :
    starRingEnd ℂ (zUpper α ω θ) = zLower α ω (2 * Real.pi - θ) := by
  rw [zUpper_apply, zLower_apply]
  have hexp : starRingEnd ℂ (Complex.exp (I * (θ : ℂ))) =
      Complex.exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]
    have heq : I * ((2 * Real.pi - θ : ℝ) : ℂ) =
        starRingEnd ℂ (I * (θ : ℂ)) + 2 * (Real.pi : ℂ) * I := by
      push_cast; simp; ring
    rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, hexp]
  ring

/-- Conjugate symmetry relating the lower and upper circular arcs. -/
theorem conj_zLower (α ω θ : ℝ) :
    starRingEnd ℂ (zLower α ω θ) = zUpper α ω (2 * Real.pi - θ) := by
  have h := congrArg (starRingEnd ℂ) (conj_zUpper α ω (2 * Real.pi - θ))
  rw [RingHomCompTriple.comp_apply] at h
  simpa using h.symm

/-- Conjugate symmetry of the vertical chord `zVert`. -/
theorem conj_zVert (y : ℝ) : starRingEnd ℂ (zVert y) = zVert (-y) := by
  simp [zVert_apply]

/-- Every point on the upper arc `Γ₊` lies in the closed left half-plane `Re(z) ≤ 0`. -/
theorem zUpper_re_nonpos {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.arcsin (underdampedTau α ω / ω))
      (Real.pi + Real.arcsin (underdampedTau α ω / ω))) :
    (zUpper α ω θ).re ≤ 0 := by
  have hexp : Complex.exp (I * (θ : ℂ)) = Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]
  have hre : (zUpper α ω θ).re = -(α / 2) + ω * Real.cos θ := by
    rw [zUpper_apply, hexp]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hre]
  have hcos_le : Real.cos θ ≤ α / (2 * ω) := by
    have hθ_nn : 0 ≤ gammaTheta α ω := gammaTheta_nonneg hω
    have hθ_lt : gammaTheta α ω < Real.pi / 2 := gammaTheta_lt_pi_div_two hα0 hω hα
    rcases le_or_gt θ Real.pi with hle | hgt
    · have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hθ_nn hle hθ.1
      rwa [cos_gammaTheta hα0 hω hα] at h1
    · have hsub1 : 0 ≤ θ - Real.pi := by linarith
      have hsub2 : θ - Real.pi ≤ Real.pi / 2 := by
        have := hθ.2; change θ ≤ Real.pi + gammaTheta α ω at this; linarith
      have hc0 : 0 ≤ Real.cos (θ - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hsub2⟩
      have hneg : Real.cos θ ≤ 0 := by
        have : Real.cos θ = -Real.cos (θ - Real.pi) := by
          conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
        linarith
      exact le_trans hneg (by positivity)
  have hmul : ω * Real.cos θ ≤ ω * (α / (2 * ω)) := mul_le_mul_of_nonneg_left hcos_le hω.le
  have hsimp : ω * (α / (2 * ω)) = α / 2 := by field_simp [hω.ne']
  linarith

/-- Every point on the lower arc `Γ₋` lies in the closed left half-plane `Re(z) ≤ 0`. -/
theorem zLower_re_nonpos {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.pi - Real.arcsin (underdampedTau α ω / ω))
      (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω))) :
    (zLower α ω θ).re ≤ 0 := by
  rw [← Complex.conj_re, conj_zLower]
  exact zUpper_re_nonpos hα0 hω hα ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Every point on the vertical chord `Γ₀` has zero real part. -/
theorem zVert_re_eq_zero (y : ℝ) : (zVert y).re = 0 := by
  simp [zVert_apply]

/-- Distance from any point on `Γ₊` to the upper pole `zPolePlus` equals `ω`. -/
theorem zUpper_sub_polePlus_norm {α ω : ℝ} (hω : 0 < ω) (θ : ℝ) :
    ‖zUpper α ω θ - zPolePlus α ω‖ = ω := by
  have hdiff : zUpper α ω θ - zPolePlus α ω = (ω : ℂ) * Complex.exp (I * (θ : ℂ)) := by
    rw [zUpper_apply, zPolePlus_apply]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω,
    show I * (θ : ℂ) = ((θ : ℂ) * I) by ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma sin_ge_neg_sin_gammaTheta {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω)) :
    -(underdampedTau α ω / ω) ≤ Real.sin θ := by
  have hθ_nn : 0 ≤ gammaTheta α ω := gammaTheta_nonneg hω
  have hθ_lt : gammaTheta α ω < Real.pi / 2 := gammaTheta_lt_pi_div_two hα0 hω hα
  rcases le_or_gt θ Real.pi with hle | hgt
  · have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (le_trans hθ_nn hθ.1) hle
    exact le_trans (neg_nonpos.mpr (div_nonneg (underdampedTau_nonneg α ω) hω.le)) hsn
  · have hsub1 : -(Real.pi / 2) ≤ θ - Real.pi := by linarith [Real.pi_pos]
    have hsub2 : θ - Real.pi ≤ gammaTheta α ω := by linarith [hθ.2]
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two hsub1 hθ_lt.le hsub2
    rw [sin_gammaTheta hα0 hω hα] at hsin_le
    have hpeq : Real.sin θ = -Real.sin (θ - Real.pi) := by
      conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    linarith

/-- Squared distance from `zUpper α ω θ` to the lower pole `zPoleMinus`. -/
theorem zUpper_sub_poleMinus_norm_sq {α ω : ℝ} (θ : ℝ) :
    ‖zUpper α ω θ - zPoleMinus α ω‖ ^ 2 =
      ω ^ 2 + 4 * underdampedTau α ω * (ω * Real.sin θ + underdampedTau α ω) := by
  let r := underdampedTau α ω
  have hexp : Complex.exp (I * (θ : ℂ)) = Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]
  have hdiff : zUpper α ω θ - zPoleMinus α ω =
      ((ω * Real.cos θ : ℝ) : ℂ) + ((ω * Real.sin θ + 2 * r : ℝ) : ℂ) * I := by
    rw [zUpper_apply, zPoleMinus_apply, hexp]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hdiff, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hid : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (ω * Real.cos θ) ^ 2 + (ω * Real.sin θ + 2 * r) ^ 2
      = ω ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + 4 * r * (ω * Real.sin θ + r) := by ring
    _ = ω ^ 2 + 4 * r * (ω * Real.sin θ + r) := by rw [hid, mul_one]

/-- Lower bound `ω^2 ≤ ‖charPolyC α ω (zUpper α ω θ)‖` along `Γ₊` for `0 < α ≤ 2ω`. -/
theorem norm_charPolyC_zUpper_ge {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.arcsin (underdampedTau α ω / ω))
      (Real.pi + Real.arcsin (underdampedTau α ω / ω))) :
    ω ^ 2 ≤ ‖charPolyC α ω (zUpper α ω θ)‖ := by
  have hsin := sin_ge_neg_sin_gammaTheta hα0 hω hα hθ
  have hmul : 0 ≤ ω * Real.sin θ + underdampedTau α ω := by
    have := mul_le_mul_of_nonneg_left hsin hω.le
    have hdiv : ω * -(underdampedTau α ω / ω) = -underdampedTau α ω := by
      field_simp [hω.ne']
    linarith
  have h2_sq : ω ^ 2 ≤ ‖zUpper α ω θ - zPoleMinus α ω‖ ^ 2 := by
    rw [zUpper_sub_poleMinus_norm_sq]
    have h4 : 0 ≤ 4 * underdampedTau α ω * (ω * Real.sin θ + underdampedTau α ω) :=
      mul_nonneg (mul_nonneg (by norm_num) (underdampedTau_nonneg α ω)) hmul
    linarith
  have h2 : ω ≤ ‖zUpper α ω θ - zPoleMinus α ω‖ := by
    nlinarith [norm_nonneg (zUpper α ω θ - zPoleMinus α ω)]
  rw [charPolyC_eq_mul_poles hα0.le hω.le hα, norm_mul, zUpper_sub_polePlus_norm hω]
  nlinarith

/-- Lower bound `ω^2 ≤ ‖charPolyC α ω (zLower α ω θ)‖` along `Γ₋` for `0 < α ≤ 2ω`. -/
theorem norm_charPolyC_zLower_ge {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.pi - Real.arcsin (underdampedTau α ω / ω))
      (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω))) :
    ω ^ 2 ≤ ‖charPolyC α ω (zLower α ω θ)‖ := by
  have hconj := conj_zUpper α ω (2 * Real.pi - θ)
  rw [sub_sub_cancel] at hconj
  rw [← hconj, charPolyC_conj, norm_conj]
  exact norm_charPolyC_zUpper_ge hα0 hω hα ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Nonvanishing of `charPolyC α ω` along `Γ₊`. -/
theorem charPolyC_zUpper_ne_zero {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.arcsin (underdampedTau α ω / ω))
      (Real.pi + Real.arcsin (underdampedTau α ω / ω))) :
    charPolyC α ω (zUpper α ω θ) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (sq_pos_of_pos hω) (norm_charPolyC_zUpper_ge hα0 hω hα hθ))

/-- Nonvanishing of `charPolyC α ω` along `Γ₋`. -/
theorem charPolyC_zLower_ne_zero {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.pi - Real.arcsin (underdampedTau α ω / ω))
      (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω))) :
    charPolyC α ω (zLower α ω θ) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (sq_pos_of_pos hω) (norm_charPolyC_zLower_ge hα0 hω hα hθ))

/-- Nonvanishing of `charPolyC α ω` along the imaginary axis `zVert y` for any `α > 0, ω > 0`. -/
theorem charPolyC_zVert_ne_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (y : ℝ) :
    charPolyC α ω (zVert y) ≠ 0 := by
  intro h0
  have hnorm : ‖charPolyC α ω (zVert y)‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  have hval : charPolyC α ω (zVert y) = ((ω ^ 2 - y ^ 2 : ℝ) : ℂ) + ((α * y : ℝ) : ℂ) * I := by
    rw [charPolyC_apply, zVert_apply]
    push_cast
    rw [mul_pow, I_sq]
    ring
  rw [← Complex.normSq_eq_norm_sq, hval, Complex.normSq_add_mul_I] at hnorm
  have hy : α * y = 0 := by nlinarith [sq_nonneg (ω ^ 2 - y ^ 2)]
  have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left hα0.ne'
  rw [hy0] at hnorm
  have hω4 : 0 < ω ^ 4 := pow_pos hω 4
  linarith

/-- Resolvent transfer bound `‖φ(z)‖ ≤ 1` along `Γ₊` for all `0 < α ≤ 2ω`. -/
theorem norm_resolventPhi_zUpper_le_one {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.arcsin (underdampedTau α ω / ω))
      (Real.pi + Real.arcsin (underdampedTau α ω / ω))) :
    ‖resolventPhi α ω (zUpper α ω θ)‖ ≤ 1 := by
  rw [resolventPhi_eq_div_charPolyC, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  exact (div_le_one (lt_of_lt_of_le (sq_pos_of_pos hω)
    (norm_charPolyC_zUpper_ge hα0 hω hα hθ))).mpr (norm_charPolyC_zUpper_ge hα0 hω hα hθ)

/-- Resolvent transfer bound `‖φ(z)‖ ≤ 1` along `Γ₋` for all `0 < α ≤ 2ω`. -/
theorem norm_resolventPhi_zLower_le_one {α ω θ : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (hθ : θ ∈ Set.Icc (Real.pi - Real.arcsin (underdampedTau α ω / ω))
      (2 * Real.pi - Real.arcsin (underdampedTau α ω / ω))) :
    ‖resolventPhi α ω (zLower α ω θ)‖ ≤ 1 := by
  have hconj := conj_zUpper α ω (2 * Real.pi - θ)
  rw [sub_sub_cancel] at hconj
  rw [← hconj, resolventPhi_conj, norm_conj]
  exact norm_resolventPhi_zUpper_le_one hα0 hω hα ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Lower bound `ω^2 ≤ ‖charPolyC α ω (zVert y)‖` on `Γ₀` whenever `√2 ω ≤ α`. -/
theorem norm_charPolyC_zVert_ge {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (y : ℝ) :
    ω ^ 2 ≤ ‖charPolyC α ω (zVert y)‖ := by
  have hval : charPolyC α ω (zVert y) = ((ω ^ 2 - y ^ 2 : ℝ) : ℂ) + ((α * y : ℝ) : ℂ) * I := by
    rw [charPolyC_apply, zVert_apply]
    push_cast
    rw [mul_pow, I_sq]
    ring
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hαsq : 2 * ω ^ 2 ≤ α ^ 2 := by
    calc 2 * ω ^ 2 = (√2 * ω) ^ 2 := by rw [mul_pow, hsq2]
      _ ≤ α ^ 2 := by nlinarith [show 0 ≤ √2 * ω by positivity]
  have hsq : (ω ^ 2) ^ 2 ≤ ‖charPolyC α ω (zVert y)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hval, Complex.normSq_add_mul_I]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  nlinarith [norm_nonneg (charPolyC α ω (zVert y)), sq_nonneg ω]

/-- Resolvent transfer bound `‖φ(z)‖ ≤ 1` along `Γ₀` whenever `√2 ω ≤ α`. -/
theorem norm_resolventPhi_zVert_le_one {α ω : ℝ} (hω : 0 < ω) (hα_low : √2 * ω ≤ α) (y : ℝ) :
    ‖resolventPhi α ω (zVert y)‖ ≤ 1 := by
  rw [resolventPhi_eq_div_charPolyC, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  exact (div_le_one (lt_of_lt_of_le (sq_pos_of_pos hω)
    (norm_charPolyC_zVert_ge hω hα_low y))).mpr (norm_charPolyC_zVert_ge hω hα_low y)

/-! ### Contour Linearity, Conjugate Symmetry, and FTC Annihilation -/

/-- Piecewise continuity of an integrand `f : ℂ → ℂ` on the three smooth arcs `Γ₊`, `Γ₋`, `Γ₀` of
`Γ`. -/
@[ext]
structure GammaCont (α ω : ℝ) (f : ℂ → ℂ) : Prop where
  upper : ContinuousOn (fun θ ↦ f (zUpper α ω θ))
    (Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω))
  lower : ContinuousOn (fun θ ↦ f (zLower α ω θ))
    (Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω))
  vert : ContinuousOn (fun y ↦ f (zVert y))
    (Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω))

theorem gammaCont_def {α ω : ℝ} {f : ℂ → ℂ} :
    GammaCont α ω f ↔
      ContinuousOn (fun θ ↦ f (zUpper α ω θ))
        (Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω)) ∧
      ContinuousOn (fun θ ↦ f (zLower α ω θ))
        (Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω)) ∧
      ContinuousOn (fun y ↦ f (zVert y))
        (Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω)) :=
  ⟨fun h ↦ ⟨h.upper, h.lower, h.vert⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Scaling a `GammaCont` integrand by a constant preserves contour continuity. -/
theorem GammaCont.const_mul {α ω : ℝ} {f : ℂ → ℂ} (hf : GammaCont α ω f) (c : ℂ) :
    GammaCont α ω (fun z ↦ c * f z) :=
  ⟨continuousOn_const.mul hf.upper, continuousOn_const.mul hf.lower,
    continuousOn_const.mul hf.vert⟩

/-- Adding two `GammaCont` integrands preserves contour continuity. -/
theorem GammaCont.add {α ω : ℝ} {f g : ℂ → ℂ} (hf : GammaCont α ω f) (hg : GammaCont α ω g) :
    GammaCont α ω (fun z ↦ f z + g z) :=
  ⟨hf.upper.add hg.upper, hf.lower.add hg.lower, hf.vert.add hg.vert⟩

/-- Congruence on the contour arcs preserves `GammaCont`. -/
theorem GammaCont.congr {α ω : ℝ} {f g : ℂ → ℂ} (hf : GammaCont α ω f)
    (hU : ∀ θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω),
      f (zUpper α ω θ) = g (zUpper α ω θ))
    (hL : ∀ θ ∈ Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
      f (zLower α ω θ) = g (zLower α ω θ))
    (hV : ∀ y ∈ Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω),
      f (zVert y) = g (zVert y)) :
    GammaCont α ω g :=
  ⟨hf.upper.congr fun θ hθ ↦ (hU θ hθ).symm,
    hf.lower.congr fun θ hθ ↦ (hL θ hθ).symm,
    hf.vert.congr fun y hy ↦ (hV y hy).symm⟩

/-- Piecewise continuity along `Γ` of the `gammaKernel` integrand for `0 < α ≤ 2ω`. -/
theorem gammaCont_kernel {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (m p : ℕ) (t : ℝ) :
    GammaCont α ω (fun z ↦
      z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z) := by
  simp_rw [resolventPhi_eq_div_charPolyC]
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousOn.div ?_ ?_ fun θ hθ ↦ charPolyC_zUpper_ne_zero hα0 hω hα hθ
    · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact (continuous_pow p).comp_continuousOn (continuous_zUpper α ω).continuousOn
      · exact (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_zUpper α ω))).continuousOn
      · refine ContinuousOn.pow (ContinuousOn.div continuousOn_const ?_
          fun θ hθ ↦ charPolyC_zUpper_ne_zero hα0 hω hα hθ) m
        simp_rw [charPolyC_apply]
        exact (Continuous.continuousOn (f := fun θ : ℝ ↦
          zUpper α ω θ ^ 2 + (α : ℂ) * zUpper α ω θ + (ω ^ 2 : ℂ)) (by fun_prop))
    · simp_rw [charPolyC_apply]
      exact (Continuous.continuousOn (f := fun θ : ℝ ↦
        zUpper α ω θ ^ 2 + (α : ℂ) * zUpper α ω θ + (ω ^ 2 : ℂ)) (by fun_prop))
  · refine ContinuousOn.div ?_ ?_ fun θ hθ ↦ charPolyC_zLower_ne_zero hα0 hω hα hθ
    · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact (continuous_pow p).comp_continuousOn (continuous_zLower α ω).continuousOn
      · exact (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_zLower α ω))).continuousOn
      · refine ContinuousOn.pow (ContinuousOn.div continuousOn_const ?_
          fun θ hθ ↦ charPolyC_zLower_ne_zero hα0 hω hα hθ) m
        simp_rw [charPolyC_apply]
        exact (Continuous.continuousOn (f := fun θ : ℝ ↦
          zLower α ω θ ^ 2 + (α : ℂ) * zLower α ω θ + (ω ^ 2 : ℂ)) (by fun_prop))
    · simp_rw [charPolyC_apply]
      exact (Continuous.continuousOn (f := fun θ : ℝ ↦
        zLower α ω θ ^ 2 + (α : ℂ) * zLower α ω θ + (ω ^ 2 : ℂ)) (by fun_prop))
  · refine ContinuousOn.div ?_ ?_ fun y _ ↦ charPolyC_zVert_ne_zero hα0 hω y
    · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact (continuous_pow p).comp_continuousOn continuous_zVert.continuousOn
      · exact (Complex.continuous_exp.comp
          (continuous_const.mul continuous_zVert)).continuousOn
      · refine ContinuousOn.pow (ContinuousOn.div continuousOn_const ?_
          fun y _ ↦ charPolyC_zVert_ne_zero hα0 hω y) m
        simp_rw [charPolyC_apply]
        exact (Continuous.continuousOn (f := fun y : ℝ ↦
          zVert y ^ 2 + (α : ℂ) * zVert y + (ω ^ 2 : ℂ)) (by fun_prop))
    · simp_rw [charPolyC_apply]
      exact (Continuous.continuousOn (f := fun y : ℝ ↦
        zVert y ^ 2 + (α : ℂ) * zVert y + (ω ^ 2 : ℂ)) (by fun_prop))

/-- Interval integrability on each smooth piece of `Γ` from `GammaCont α ω f`. -/
theorem gammaIntegral_pieces_integrable {α ω : ℝ} {f : ℂ → ℂ} (hf : GammaCont α ω f) :
    IntervalIntegrable (fun θ ↦ (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ))
      volume (gammaTheta α ω) (Real.pi + gammaTheta α ω) ∧
    IntervalIntegrable (fun θ ↦ (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ))
      volume (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω) ∧
    IntervalIntegrable (fun y ↦ I * f (zVert y))
      volume (-2 * underdampedTau α ω) (2 * underdampedTau α ω) := by
  have h1 : gammaTheta α ω ≤ Real.pi + gammaTheta α ω := by linarith [Real.pi_pos]
  have h2 : Real.pi - gammaTheta α ω ≤ 2 * Real.pi - gammaTheta α ω := by linarith [Real.pi_pos]
  have h3 : -2 * underdampedTau α ω ≤ 2 * underdampedTau α ω := by
    linarith [underdampedTau_nonneg α ω]
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousOn
        (fun θ : ℝ ↦ (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ))
        (Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω)) :=
      (Continuous.continuousOn (f := fun θ : ℝ ↦
        I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) (by fun_prop)).mul hf.upper
    exact hc.intervalIntegrable_of_Icc h1
  · have hc : ContinuousOn
        (fun θ : ℝ ↦ (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ))
        (Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω)) :=
      (Continuous.continuousOn (f := fun θ : ℝ ↦
        I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) (by fun_prop)).mul hf.lower
    exact hc.intervalIntegrable_of_Icc h2
  · exact (continuousOn_const.mul hf.vert).intervalIntegrable_of_Icc h3

/-- Additivity of `gammaIntegral` for piecewise-continuous integrands. -/
theorem gammaIntegral_add {α ω : ℝ} {f g : ℂ → ℂ}
    (hf : GammaCont α ω f) (hg : GammaCont α ω g) :
    gammaIntegral α ω (fun z ↦ f z + g z) = gammaIntegral α ω f + gammaIntegral α ω g := by
  obtain ⟨hf1, hf2, hf3⟩ := gammaIntegral_pieces_integrable hf
  obtain ⟨hg1, hg2, hg3⟩ := gammaIntegral_pieces_integrable hg
  simp only [gammaIntegral_apply, ← gammaTheta_apply]
  have ha : (∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (f (zUpper α ω θ) + g (zUpper α ω θ))) =
      (∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ)) +
      (∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * g (zUpper α ω θ)) := by
    rw [← intervalIntegral.integral_add hf1 hg1]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
  have hb : (∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (f (zLower α ω θ) + g (zLower α ω θ))) =
      (∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ)) +
      (∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * g (zLower α ω θ)) := by
    rw [← intervalIntegral.integral_add hf2 hg2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
  have hc : (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω),
      I * (f (zVert y) + g (zVert y))) =
      (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * f (zVert y)) +
      (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * g (zVert y)) := by
    rw [← intervalIntegral.integral_add hf3 hg3]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
  rw [ha, hb, hc]
  ring

/-- Complex scalar homogeneity of `gammaIntegral`. -/
theorem gammaIntegral_const_mul (α ω : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    gammaIntegral α ω (fun z ↦ c * f z) = c * gammaIntegral α ω f := by
  simp only [gammaIntegral_apply, ← gammaTheta_apply]
  have ha : (∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (c * f (zUpper α ω θ))) =
      c * ∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
  have hb : (∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * (c * f (zLower α ω θ))) =
      c * ∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
  have hc : (∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * (c * f (zVert y))) =
      c * ∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * f (zVert y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
  rw [ha, hb, hc]
  ring

/-- Difference linearity of `gammaIntegral` for piecewise-continuous integrands. -/
theorem gammaIntegral_sub {α ω : ℝ} {f g : ℂ → ℂ}
    (hf : GammaCont α ω f) (hg : GammaCont α ω g) :
    gammaIntegral α ω (fun z ↦ f z - g z) = gammaIntegral α ω f - gammaIntegral α ω g := by
  have hg_neg : GammaCont α ω (fun z ↦ (-1 : ℂ) * g z) := hg.const_mul (-1 : ℂ)
  have heq : (fun z ↦ f z - g z) = fun z ↦ f z + (-1 : ℂ) * g z := by ext z; ring
  rw [heq, gammaIntegral_add hf hg_neg, gammaIntegral_const_mul]
  ring

/-- Congruence of `gammaIntegral` for functions agreeing pointwise on all three contour arcs. -/
theorem gammaIntegral_congr {α ω : ℝ} {f g : ℂ → ℂ}
    (hU : ∀ θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω),
      f (zUpper α ω θ) = g (zUpper α ω θ))
    (hL : ∀ θ ∈ Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
      f (zLower α ω θ) = g (zLower α ω θ))
    (hV : ∀ y ∈ Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω),
      f (zVert y) = g (zVert y)) :
    gammaIntegral α ω f = gammaIntegral α ω g := by
  simp only [gammaIntegral_apply, ← gammaTheta_apply]
  have h1 : gammaTheta α ω ≤ Real.pi + gammaTheta α ω := by linarith [Real.pi_pos]
  have h2 : Real.pi - gammaTheta α ω ≤ 2 * Real.pi - gammaTheta α ω := by linarith [Real.pi_pos]
  have h3 : -2 * underdampedTau α ω ≤ 2 * underdampedTau α ω := by
    linarith [underdampedTau_nonneg α ω]
  congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le h1] at hθ; rw [hU θ hθ]
    · refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le h2] at hθ; rw [hL θ hθ]
  · refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le h3] at hy; rw [hV y hy]

/-- Complex conjugation identity for `gammaIntegral` along the conjugate-symmetric contour `Γ`. -/
theorem conj_gammaIntegral (α ω : ℝ) (f : ℂ → ℂ) :
    starRingEnd ℂ (gammaIntegral α ω f) =
      -gammaIntegral α ω (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) := by
  let F : ℂ → ℂ := fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))
  let θ₁ := gammaTheta α ω
  let r := underdampedTau α ω
  have hU_conj : starRingEnd ℂ (∫ θ in θ₁..(Real.pi + θ₁),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ)) =
      -(∫ θ in (Real.pi - θ₁)..(2 * Real.pi - θ₁),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * F (zLower α ω θ)) := by
    have hleU : θ₁ ≤ Real.pi + θ₁ := by linarith [Real.pi_pos]
    rw [intervalIntegral.integral_of_le hleU, ← integral_conj,
      ← intervalIntegral.integral_of_le hleU]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦
      -(I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * F (zLower α ω θ))
      (2 * Real.pi) (a := θ₁) (b := Real.pi + θ₁)
    have hbounds1 : 2 * Real.pi - (Real.pi + θ₁) = Real.pi - θ₁ := by ring
    have hstep : (∫ θ in θ₁..(Real.pi + θ₁),
        starRingEnd ℂ ((I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ))) =
        ∫ u in θ₁..(Real.pi + θ₁),
          -(I * (ω : ℂ) * Complex.exp (I * ((2 * Real.pi - u : ℝ) : ℂ))) *
            F (zLower α ω (2 * Real.pi - u)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hexp : starRingEnd ℂ (Complex.exp (I * (u : ℂ))) =
          Complex.exp (I * ((2 * Real.pi - u : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]
        have heq : I * ((2 * Real.pi - u : ℝ) : ℂ) =
            starRingEnd ℂ (I * (u : ℂ)) + 2 * (Real.pi : ℂ) * I := by
          push_cast; simp; ring
        rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, hexp, F, ← conj_zUpper,
        starRingEnd_self_apply]
      ring
    rw [hstep, hcomp, hbounds1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  have hL_conj : starRingEnd ℂ (∫ θ in (Real.pi - θ₁)..(2 * Real.pi - θ₁),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ)) =
      -(∫ θ in θ₁..(Real.pi + θ₁),
        (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * F (zUpper α ω θ)) := by
    have hleL : Real.pi - θ₁ ≤ 2 * Real.pi - θ₁ := by linarith [Real.pi_pos]
    rw [intervalIntegral.integral_of_le hleL, ← integral_conj,
      ← intervalIntegral.integral_of_le hleL]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦
      -(I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * F (zUpper α ω θ))
      (2 * Real.pi) (a := Real.pi - θ₁) (b := 2 * Real.pi - θ₁)
    have hbounds1 : 2 * Real.pi - (2 * Real.pi - θ₁) = θ₁ := by ring
    have hbounds2 : 2 * Real.pi - (Real.pi - θ₁) = Real.pi + θ₁ := by ring
    have hstep : (∫ θ in (Real.pi - θ₁)..(2 * Real.pi - θ₁),
        starRingEnd ℂ ((I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ))) =
        ∫ u in (Real.pi - θ₁)..(2 * Real.pi - θ₁),
          -(I * (ω : ℂ) * Complex.exp (I * ((2 * Real.pi - u : ℝ) : ℂ))) *
            F (zUpper α ω (2 * Real.pi - u)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hexp : starRingEnd ℂ (Complex.exp (I * (u : ℂ))) =
          Complex.exp (I * ((2 * Real.pi - u : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]
        have heq : I * ((2 * Real.pi - u : ℝ) : ℂ) =
            starRingEnd ℂ (I * (u : ℂ)) + 2 * (Real.pi : ℂ) * I := by
          push_cast; simp; ring
        rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, hexp, F, ← conj_zLower,
        starRingEnd_self_apply]
      ring
    rw [hstep, hcomp, hbounds1, hbounds2, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  have hV_conj : starRingEnd ℂ (∫ y in (-2 * r)..(2 * r), I * f (zVert y)) =
      -(∫ y in (-2 * r)..(2 * r), I * F (zVert y)) := by
    have hleV : -2 * r ≤ 2 * r := by linarith [underdampedTau_nonneg α ω]
    rw [intervalIntegral.integral_of_le hleV, ← integral_conj,
      ← intervalIntegral.integral_of_le hleV]
    have hcomp := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ -(I * F (zVert y)))
      (a := -2 * r) (b := 2 * r)
    have hstep : (∫ y in (-2 * r)..(2 * r), starRingEnd ℂ (I * f (zVert y))) =
        ∫ y in (-2 * r)..(2 * r), -(I * F (zVert (-y))) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [map_mul, Complex.conj_I, F, ← conj_zVert, starRingEnd_self_apply]
      ring
    rw [hstep, hcomp]
    simp only [neg_mul, neg_neg, intervalIntegral.integral_neg]
  simp only [gammaIntegral_apply, ← gammaTheta_apply, map_add]
  change _ + _ + _ = -(_ + _ + _)
  rw [hU_conj, hL_conj, hV_conj]
  ring

/-- The contour kernel `gammaKernel α ω m p t` is purely real for real parameters `α, ω, t`. -/
theorem gammaKernel_im_eq_zero (α ω : ℝ) (m p : ℕ) (t : ℝ) :
    (gammaKernel α ω m p t).im = 0 := by
  let g : ℂ → ℂ := fun z ↦
    z ^ p * Complex.exp ((t : ℂ) * z) * resolventPhi α ω z ^ m / charPolyC α ω z
  have hsym : (fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z))) = g := by
    ext z
    dsimp only [g]
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, ← Complex.exp_conj, resolventPhi_conj,
      charPolyC_conj]
    simp
  have hconj : starRingEnd ℂ (gammaKernel α ω m p t) = gammaKernel α ω m p t := by
    rw [gammaKernel_apply, map_mul, conj_gammaIntegral, hsym]
    have hpre : starRingEnd ℂ (1 / (2 * (Real.pi : ℂ) * I)) =
        -(1 / (2 * (Real.pi : ℂ) * I)) := by
      simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    rw [hpre]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- Annihilation of a function possessing a complex antiderivative `F` on a set containing the
closed loop `Γ`. -/
theorem gammaIntegral_eq_zero_of_hasDerivAt {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω)
    (hα : α ≤ 2 * ω) {S : Set ℂ} {F f : ℂ → ℂ}
    (hSU : ∀ θ ∈ Set.Icc (gammaTheta α ω) (Real.pi + gammaTheta α ω), zUpper α ω θ ∈ S)
    (hSL : ∀ θ ∈ Set.Icc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
      zLower α ω θ ∈ S)
    (hSV : ∀ y ∈ Set.Icc (-2 * underdampedTau α ω) (2 * underdampedTau α ω), zVert y ∈ S)
    (hF : ∀ z ∈ S, HasDerivAt F (f z) z) (hf : GammaCont α ω f) :
    gammaIntegral α ω f = 0 := by
  obtain ⟨hiU, hiL, hiV⟩ := gammaIntegral_pieces_integrable hf
  have hU : ∫ θ in gammaTheta α ω..(Real.pi + gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ) =
      F (-(α : ℂ)) - F (zVert (2 * underdampedTau α ω)) := by
    have hd : ∀ θ ∈ uIcc (gammaTheta α ω) (Real.pi + gammaTheta α ω),
        HasDerivAt (fun x ↦ F (zUpper α ω x))
          ((I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zUpper α ω θ)) θ := by
      intro θ hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hz : HasDerivAt (zUpper α ω) (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) θ := by
        have hlin : HasDerivAt (fun x : ℝ ↦ I * (x : ℂ)) I θ := by
          simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul I
        have hc := ((hlin.cexp.const_mul (ω : ℂ)).const_add
          (((-(α / 2) : ℝ) : ℂ) + I * (underdampedTau α ω : ℂ)))
        convert hc using 1
        · ext x; rw [zUpper_apply]
        · ring
      exact (((hF (zUpper α ω θ) (hSU θ hθ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ
        hz).congr_deriv (by simp [smul_eq_mul])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hiU, gammaTheta_apply,
      zUpper_end hα0 hω hα, zUpper_start hα0 hω hα]
  have hL : ∫ θ in (Real.pi - gammaTheta α ω)..(2 * Real.pi - gammaTheta α ω),
      (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ) =
      F (zVert (-2 * underdampedTau α ω)) - F (-(α : ℂ)) := by
    have hd : ∀ θ ∈ uIcc (Real.pi - gammaTheta α ω) (2 * Real.pi - gammaTheta α ω),
        HasDerivAt (fun x ↦ F (zLower α ω x))
          ((I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) * f (zLower α ω θ)) θ := by
      intro θ hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hz : HasDerivAt (zLower α ω) (I * (ω : ℂ) * Complex.exp (I * (θ : ℂ))) θ := by
        have hlin : HasDerivAt (fun x : ℝ ↦ I * (x : ℂ)) I θ := by
          simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul I
        have hc := ((hlin.cexp.const_mul (ω : ℂ)).const_add
          (((-(α / 2) : ℝ) : ℂ) - I * (underdampedTau α ω : ℂ)))
        convert hc using 1
        · ext x; rw [zLower_apply]
        · ring
      exact (((hF (zLower α ω θ) (hSL θ hθ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ
        hz).congr_deriv (by simp [smul_eq_mul])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hiL, gammaTheta_apply,
      zLower_end hα0 hω hα, zLower_start hα0 hω hα]
  have hV : ∫ y in (-2 * underdampedTau α ω)..(2 * underdampedTau α ω), I * f (zVert y) =
      F (zVert (2 * underdampedTau α ω)) - F (zVert (-2 * underdampedTau α ω)) := by
    have hd : ∀ y ∈ uIcc (-2 * underdampedTau α ω) (2 * underdampedTau α ω),
        HasDerivAt (fun x ↦ F (zVert x)) (I * f (zVert y)) y := by
      intro y hy
      rw [uIcc_of_le (by linarith [underdampedTau_nonneg α ω])] at hy
      have hz : HasDerivAt zVert I y := by
        simpa [zVert_def] using ((hasDerivAt_id y).ofReal_comp).const_mul I
      exact (((hF (zVert y) (hSV y hy)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y
        hz).congr_deriv (by simp [smul_eq_mul])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hiV]
  rw [gammaIntegral_apply, ← gammaTheta_apply, hU, hL, hV]
  ring

private noncomputable def polyExpAntideriv (t : ℂ) : ℕ → ℂ → ℂ
  | 0, z => t⁻¹ * Complex.exp (t * z)
  | p + 1, z => t⁻¹ * z ^ (p + 1) * Complex.exp (t * z) -
      ((p + 1 : ℂ) / t) * polyExpAntideriv t p z

private lemma hasDerivAt_polyExpAntideriv {t : ℂ} (ht : t ≠ 0) (p : ℕ) (z : ℂ) :
    HasDerivAt (polyExpAntideriv t p) (z ^ p * Complex.exp (t * z)) z := by
  induction p with
  | zero =>
    have h1 : HasDerivAt (fun w : ℂ ↦ t * w) t z := by
      simpa using (hasDerivAt_id z).const_mul t
    have h2 := h1.cexp.const_mul t⁻¹
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [pow_zero, one_mul]
    field_simp [ht]
  | succ p ih =>
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (p + 1)) (((p + 1 : ℕ) : ℂ) * z ^ p) z := by
      simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (p + 1) z
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (t * w)) (t * Complex.exp (t * z)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ t * w) t z := by
        simpa using (hasDerivAt_id z).const_mul t
      exact h1.cexp.congr_deriv (by ring)
    have hmul := (hpow.const_mul t⁻¹).mul hexp
    have hsub := hmul.sub (ih.const_mul ((p + 1 : ℂ) / t))
    refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · change _ = polyExpAntideriv t (p + 1) w
      simp only [polyExpAntideriv]
    · push_cast
      field_simp [ht]
      ring

/-- Annihilation of `z^p e^{t z}` around the closed contour `Γ` for all `p : ℕ`, `t : ℝ`. -/
theorem gammaIntegral_pow_mul_exp_eq_zero {α ω : ℝ} (hα0 : 0 < α) (hω : 0 < ω) (hα : α ≤ 2 * ω)
    (p : ℕ) (t : ℝ) :
    gammaIntegral α ω (fun z ↦ z ^ p * Complex.exp ((t : ℂ) * z)) = 0 := by
  have hc : GammaCont α ω (fun z ↦ z ^ p * Complex.exp ((t : ℂ) * z)) :=
    ⟨Continuous.continuousOn (f := fun θ : ℝ ↦
        zUpper α ω θ ^ p * Complex.exp ((t : ℂ) * zUpper α ω θ)) (by fun_prop),
      Continuous.continuousOn (f := fun θ : ℝ ↦
        zLower α ω θ ^ p * Complex.exp ((t : ℂ) * zLower α ω θ)) (by fun_prop),
      Continuous.continuousOn (f := fun y : ℝ ↦
        zVert y ^ p * Complex.exp ((t : ℂ) * zVert y)) (by fun_prop)⟩
  by_cases ht : t = 0
  · subst ht
    refine gammaIntegral_eq_zero_of_hasDerivAt hα0 hω hα (S := univ)
      (F := fun z ↦ z ^ (p + 1) / ((p + 1 : ℕ) : ℂ))
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun z _ ↦ ?_) hc
    have h1 := (hasDerivAt_pow (p + 1) z).div_const ((p + 1 : ℕ) : ℂ)
    have hne : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    convert h1 using 1
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Nat.add_sub_cancel]
    field_simp [hne]
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    exact gammaIntegral_eq_zero_of_hasDerivAt hα0 hω hα (S := univ)
      (F := polyExpAntideriv (t : ℂ) p)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
      (fun z _ ↦ hasDerivAt_polyExpAntideriv htc p z) hc

end Papers.arxiv_1512_08185
