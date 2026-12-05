module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Moser, "On statistical arc length of the Riemann Z(t)-curve", arXiv:1506.02395v1,
https://arxiv.org/abs/1506.02395v1 (first published in Acta Math. Univ. Comen. 54-55 (1988),
147-163). Original paper copyright (c) 2015 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Statistical Arc Length of the Riemann Curve and Asymptotic Formula

Formalization of the statistical arc length model and its main asymptotic theorem from
`main.tex` (`arXiv:1506.02395v1`, Sections 3 and 5):

1. **Asymptotic Gaussian density and statistical arc length** (Section 3):
   - The inverse-variance parameter `β(P) = 3 / (4 (log P)^3)` and the normalized one-dimensional
     Gaussian probability density `w_∞(Φ₁) = (1 / 2) √(3 / π) (log P)^{-3/2} exp(-β Φ₁^2)`,
     identified directly with `ProbabilityTheory.gaussianPDFReal 0 v` for
     `v = (2 / 3) (log P)^3`.
   - The asymptotic expectation `E_∞(√(1 + Φ₁^2))`, the process expectation `E_∞(Φ₂)` over
     `[T, T + U]`, and the statistical arc length `⟨L(t, U)⟩|_S`.
2. **Reduction to `K_0` and `K_1` and small-argument asymptotics** (Section 5):
   - Representation `E_∞(√(1 + Φ₁^2)) = √(3 / π) (log P)^{-3/2} F(β)` and the hyperbolic
     substitution `F(β) = (1 / 4) exp(β / 2) (K_0(β / 2) + K_1(β / 2))`.
   - Small-argument asymptotics `K_1(x) - x⁻¹ = O(x (|log x| + 1))` and
     `K_0(x) - log(2 / x) = O(1)` as `x → 0⁺`, proved directly from Schläfli's integral and the
     derivative relation `K_0' = -K_1`, yielding `F(β) = (2 / 3) (log P)^3 + O(log log P)`.
   - Main asymptotic theorem `E_∞(√(1 + Φ₁^2)) ~ (6 π)^{-1/2} (log T)^{3/2}` and uniform
     corollary `⟨L(t, U)⟩|_S ~ (6 π)^{-1/2} U (log T)^{3/2}` for `U ∈ (0, √T]`.

## Main declarations

* `statGaussianParam`, `statGaussianParam_def`, `statGaussianParam_pos`,
  `statGaussianParam_nonneg`: Gaussian exponential parameter `β = 3 / (4 (log P)^3)`
  (Eq. `(3.2)`, `(5.2)`).
* `statGaussianDensity`, `statGaussianDensity_def`, `statGaussianDensity_neg`,
  `statGaussianDensity_nonneg`, `statGaussianDensity_pos`, `statGaussianDensity_eq_gaussianPDFReal`,
  `integrable_statGaussianDensity`, `integral_statGaussianDensity_eq_one`: normalized asymptotic
  Gaussian density `w_∞`, its nonnegativity, integrability, total mass `1`, and equivalence with
  `ProbabilityTheory.gaussianPDFReal`.
* `statAsympExpIntegrand`, `statAsympExpIntegrand_def`,
  `integrable_sqrt_one_add_sq_mul_statGaussianDensity`, `statAsympExpIntegrand_pos`,
  `statAsympExpPhi2`, `statAsympExpPhi2_def`, `statAsympExpPhi2_eq_mul`, `statArcLength`,
  `statArcLength_def`, `statArcLength_eq_mul`: asymptotic expectations and statistical arc length
  `⟨L(t, U)⟩|_S`.
* `moserBesselF`, `moserBesselF_def`, `integrableOn_sqrt_one_add_sq_mul_exp_neg_mul_sq`,
  `statAsympExpIntegrand_eq_moserBesselF`, `moserBesselF_eq_besselK`: auxiliary integral `F(β)`
  and its expression in terms of `Real.besselK 0` and `Real.besselK 1`.
* `besselK_one_sub_inv_isBigO`, `besselK_zero_sub_log_isBigO`, `besselK_zero_half_beta_asymp`,
  `besselK_one_half_beta_asymp`, `moserBesselF_asymp`,
  `tendsto_log_sqrt_div_two_pi_rpow_three_halves`: small-argument `K_1`, `K_0`, and `F(β)`
  asymptotics and logarithmic scaling `(log P)^{3/2} ~ (2 √2)⁻¹ (log T)^{3/2}`.
* `tendsto_statAsympExpIntegrand_div`, `tendsto_statArcLength_div_uniform`,
  `tendsto_statArcLength_div`: main asymptotic theorem and uniform/pointwise corollaries for the
  statistical arc length.

## Source correspondence

* `main.tex` (`arXiv:1506.02395v1`):
  - Section 3, Eq. `(3.2)` (line 415, normalized as in Eq. `(5.1)`): `statGaussianParam`,
    `statGaussianDensity`, `integral_statGaussianDensity_eq_one`,
    `statGaussianDensity_eq_gaussianPDFReal`.
  - Section 3, Eq. `(3.5)` (line 430): `statAsympExpIntegrand`.
  - Section 3, Eq. `(3.6)` (line 434): `statAsympExpPhi2`, `statAsympExpPhi2_eq_mul`.
  - Section 3, Definition `(3.7)` (lines 439–448): `statArcLength`, `statArcLength_eq_mul`.
  - Section 3, Theorem, Eq. `(3.8)` (lines 452–456): `tendsto_statAsympExpIntegrand_div`.
  - Section 3, Eq. `(3.9)` and Corollary (lines 459–468): `tendsto_statArcLength_div_uniform`,
    `tendsto_statArcLength_div`.
  - Section 5, Eq. `(5.1)`–`(5.2)` (lines 560–565): `moserBesselF`,
    `statAsympExpIntegrand_eq_moserBesselF`.
  - Section 5, Eq. `(5.3)` (lines 573–585): `moserBesselF_eq_besselK`.
  - Section 5, small-`β` asymptotics (lines 618–632): `besselK_zero_sub_log_isBigO`,
    `besselK_zero_half_beta_asymp`, `besselK_one_sub_inv_isBigO`, `besselK_one_half_beta_asymp`,
    `moserBesselF_asymp`, `tendsto_log_sqrt_div_two_pi_rpow_three_halves`.

## Formalization notes

* Eq. `(3.2)` (line 415) omits the Gaussian normalization factor `√(3 / π)` needed for total mass
  `1`, whereas Section 5 Eq. `(5.1)` (line 561) uses the properly normalized density. Here
  `statGaussianDensity` formalizes the normalized density so that
  `integral_statGaussianDensity_eq_one` and Eq. `(5.1)` hold unconditionally.
* Line 580 prints `K_\nu(t)` instead of `K_\nu(z)` in Schläfli's integral.
* Line 589 prints the series for `K_0(z)` with a positive sign on `I_0(z) \ln(z/2)`, denominator
  `2^m` instead of `2^{2m}`, and omits the Euler–Mascheroni term; here the small-argument
  asymptotics of `K_1` and `K_0` are proved directly from Schläfli's integral and `K_0' = -K_1`.
* Line 466 (Corollary) states the asymptotic for `U ∈ (0, √T]`, which here holds uniformly in
  `U ∈ (0, √T]` (`tendsto_statArcLength_div_uniform`) as well as for any fixed `U > 0`
  (`tendsto_statArcLength_div`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_1506_02395

/-! ### Section 3: Asymptotic Gaussian density and statistical arc length -/

/-- Inverse-variance Gaussian parameter `β(P) = 3 / (4 * (log P)^3)`. -/
def statGaussianParam (P : ℝ) : ℝ :=
  3 / (4 * (Real.log P) ^ 3)

/-- Definitional unfolding lemma for `statGaussianParam`. -/
theorem statGaussianParam_def (P : ℝ) :
    statGaussianParam P = 3 / (4 * (Real.log P) ^ 3) := by rfl

/-- Positivity of `statGaussianParam P` for `1 < P`. -/
theorem statGaussianParam_pos {P : ℝ} (hP : 1 < P) : 0 < statGaussianParam P := by
  have hlog : 0 < Real.log P := Real.log_pos hP
  rw [statGaussianParam_def]
  positivity

/-- Nonnegativity of `statGaussianParam P` for `1 ≤ P`. -/
theorem statGaussianParam_nonneg {P : ℝ} (hP : 1 ≤ P) : 0 ≤ statGaussianParam P := by
  have hlog : 0 ≤ Real.log P := Real.log_nonneg hP
  rw [statGaussianParam_def]
  positivity

/-- Normalized one-dimensional asymptotic Gaussian probability density
`w_∞(P, x) = (1 / 2) * √(3 / π) / (log P)^(3 / 2) * exp (-statGaussianParam P * x^2)`. -/
def statGaussianDensity (P x : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ) *
    Real.exp (-statGaussianParam P * x ^ 2)

/-- Definitional unfolding lemma for `statGaussianDensity`. -/
theorem statGaussianDensity_def (P x : ℝ) :
    statGaussianDensity P x =
      (1 / 2) * Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ) *
        Real.exp (-statGaussianParam P * x ^ 2) := by rfl

/-- Symmetry of `statGaussianDensity P` under reflection `x ↦ -x`. -/
@[simp, grind =]
theorem statGaussianDensity_neg (P x : ℝ) :
    statGaussianDensity P (-x) = statGaussianDensity P x := by
  simp only [statGaussianDensity_def, neg_sq]

private lemma rpow_three_halves_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    a ^ (3 / 2 : ℝ) = 0 := by
  rcases ha.eq_or_lt with rfl | ha_neg
  · exact Real.zero_rpow (by norm_num)
  · rw [Real.rpow_def_of_neg ha_neg]
    have hcos : Real.cos ((3 / 2 : ℝ) * Real.pi) = 0 := by
      rw [show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hcos, mul_zero]

/-- Nonnegativity of `statGaussianDensity P x` for all `P, x : ℝ`. -/
theorem statGaussianDensity_nonneg (P x : ℝ) : 0 ≤ statGaussianDensity P x := by
  rw [statGaussianDensity_def]
  rcases le_or_gt (Real.log P) 0 with hlog | hlog
  · rw [rpow_three_halves_of_nonpos hlog, div_zero, zero_mul]
  · positivity

/-- Strict positivity of `statGaussianDensity P x` for `1 < P`. -/
theorem statGaussianDensity_pos {P : ℝ} (hP : 1 < P) (x : ℝ) :
    0 < statGaussianDensity P x := by
  have hlog : 0 < Real.log P := Real.log_pos hP
  rw [statGaussianDensity_def]
  positivity

/-- Identification of `statGaussianDensity P` with `ProbabilityTheory.gaussianPDFReal 0 v` for
variance `v = 2 / 3 * (log P)^3` when `1 < P`. -/
theorem statGaussianDensity_eq_gaussianPDFReal {P : ℝ} (hP : 1 < P) (x : ℝ) :
    statGaussianDensity P x =
      ProbabilityTheory.gaussianPDFReal 0
        (NNReal.mk (2 / 3 * (Real.log P) ^ 3)
          (mul_nonneg (by norm_num) (pow_nonneg (Real.log_nonneg hP.le) 3))) x := by
  have hlog : 0 < Real.log P := Real.log_pos hP
  have hrpow_sq : ((Real.log P) ^ (3 / 2 : ℝ)) ^ 2 = (Real.log P) ^ 3 := by
    rw [← Real.rpow_natCast ((Real.log P) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hlog.le,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsqrt :
      Real.sqrt (2 * Real.pi * (2 / 3 * (Real.log P) ^ 3)) =
        2 * Real.sqrt (Real.pi / 3) * (Real.log P) ^ (3 / 2 : ℝ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), hrpow_sq]
    ring
  have hnorm :
      (Real.sqrt (2 * Real.pi * (2 / 3 * (Real.log P) ^ 3)))⁻¹ =
        (1 / 2) * Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ) := by
    rw [hsqrt]
    have hprod : Real.sqrt (3 / Real.pi) * Real.sqrt (Real.pi / 3) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show 3 / Real.pi * (Real.pi / 3) = 1 by field_simp [Real.pi_ne_zero],
        Real.sqrt_one]
    have hrpow_ne : (Real.log P) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog _).ne'
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      2 * Real.sqrt (Real.pi / 3) * (Real.log P) ^ (3 / 2 : ℝ) *
          ((1 / 2) * Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ))
          = (Real.sqrt (3 / Real.pi) * Real.sqrt (Real.pi / 3)) *
              ((Real.log P) ^ (3 / 2 : ℝ) / (Real.log P) ^ (3 / 2 : ℝ)) := by ring
      _ = 1 * 1 := by rw [hprod, div_self hrpow_ne]
      _ = 1 := one_mul 1
  have hexp :
      -(x - 0) ^ 2 / (2 * (2 / 3 * (Real.log P) ^ 3)) = -statGaussianParam P * x ^ 2 := by
    rw [statGaussianParam_def]
    field_simp [hlog.ne']
    ring
  rw [ProbabilityTheory.gaussianPDFReal_def, statGaussianDensity_def, NNReal.coe_mk, hnorm]
  dsimp only
  rw [hexp]

/-- Integrability of `statGaussianDensity P` over `ℝ` for every `P : ℝ`. -/
theorem integrable_statGaussianDensity (P : ℝ) :
    Integrable (statGaussianDensity P) := by
  rcases le_or_gt (Real.log P) 0 with hlog | hlog
  · have hzero : statGaussianDensity P = 0 := by
      ext x
      rw [statGaussianDensity_def, rpow_three_halves_of_nonpos hlog, div_zero, zero_mul,
        Pi.zero_apply]
    rw [hzero]
    exact integrable_zero _ _ _
  · have hβ : 0 < statGaussianParam P := by
      rw [statGaussianParam_def]
      positivity
    have heq :
        statGaussianDensity P =
          fun x : ℝ ↦
            ((1 / 2) * Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ)) *
              Real.exp (-statGaussianParam P * x ^ 2) := by
      ext x
      rw [statGaussianDensity_def]
    rw [heq]
    exact (integrable_exp_neg_mul_sq hβ).const_mul _

/-- Total mass normalization: `∫ x, statGaussianDensity P x = 1` for `1 < P`. -/
theorem integral_statGaussianDensity_eq_one {P : ℝ} (hP : 1 < P) :
    ∫ x : ℝ, statGaussianDensity P x = 1 := by
  have hlog : 0 < Real.log P := Real.log_pos hP
  let v : ℝ≥0 :=
    NNReal.mk (2 / 3 * (Real.log P) ^ 3)
      (mul_nonneg (by norm_num) (pow_nonneg (Real.log_nonneg hP.le) 3))
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    dsimp only [v]
    rw [NNReal.coe_mk]
    positivity
  simp_rw [statGaussianDensity_eq_gaussianPDFReal hP]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv

/-- Asymptotic expectation `E_∞(√(1 + Φ₁^2)) = ∫ x, √(1 + x^2) * statGaussianDensity P x`. -/
def statAsympExpIntegrand (P : ℝ) : ℝ :=
  ∫ x : ℝ, Real.sqrt (1 + x ^ 2) * statGaussianDensity P x

/-- Definitional unfolding lemma for `statAsympExpIntegrand`. -/
theorem statAsympExpIntegrand_def (P : ℝ) :
    statAsympExpIntegrand P = ∫ x : ℝ, Real.sqrt (1 + x ^ 2) * statGaussianDensity P x := by rfl

/-- Integrability of `x ↦ √(1 + x^2) * exp (-β * x^2)` on `ℝ` for `0 < β`. -/
private lemma integrable_sqrt_one_add_sq_mul_exp_neg_mul_sq {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * Real.exp (-β * x ^ 2)) := by
  let M : ℝ := max 1 (2 / β)
  have hM1 : 1 ≤ M := le_max_left 1 (2 / β)
  have hM2 : 2 / β ≤ M := le_max_right 1 (2 / β)
  refine ((integrable_exp_neg_mul_sq (half_pos hβ)).const_mul M).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsqrt_le : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg x]
  have hpoly_le : 1 + x ^ 2 ≤ M * Real.exp ((β / 2) * x ^ 2) := by
    have h1 : 1 + x ^ 2 ≤ M * (1 + (β / 2) * x ^ 2) := by
      have hx : x ^ 2 = (2 / β) * ((β / 2) * x ^ 2) := by field_simp [hβ.ne']
      calc
        1 + x ^ 2 = 1 + (2 / β) * ((β / 2) * x ^ 2) := by nth_rw 1 [hx]
        _ ≤ M * 1 + M * ((β / 2) * x ^ 2) := by
          gcongr
          linarith
        _ = M * (1 + (β / 2) * x ^ 2) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((β / 2) * x ^ 2)])
      (by linarith))
  calc
    Real.sqrt (1 + x ^ 2) * Real.exp (-β * x ^ 2)
        ≤ (M * Real.exp ((β / 2) * x ^ 2)) * Real.exp (-β * x ^ 2) :=
      mul_le_mul_of_nonneg_right (hsqrt_le.trans hpoly_le) (Real.exp_pos _).le
    _ = M * Real.exp (-(β / 2) * x ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Integrability of `x ↦ √(1 + x^2) * statGaussianDensity P x` on `ℝ` for every `P : ℝ`. -/
theorem integrable_sqrt_one_add_sq_mul_statGaussianDensity (P : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * statGaussianDensity P x) := by
  rcases le_or_gt (Real.log P) 0 with hlog | hlog
  · have hzero : (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * statGaussianDensity P x) = 0 := by
      ext x
      rw [statGaussianDensity_def, rpow_three_halves_of_nonpos hlog, div_zero, zero_mul,
        mul_zero, Pi.zero_apply]
    rw [hzero]
    exact integrable_zero _ _ _
  · have hβ : 0 < statGaussianParam P := by
      rw [statGaussianParam_def]
      positivity
    have heq :
        (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * statGaussianDensity P x) =
          fun x : ℝ ↦
            ((1 / 2) * Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ)) *
              (Real.sqrt (1 + x ^ 2) * Real.exp (-statGaussianParam P * x ^ 2)) := by
      ext x
      rw [statGaussianDensity_def]
      ring
    rw [heq]
    exact (integrable_sqrt_one_add_sq_mul_exp_neg_mul_sq hβ).const_mul _

/-- Strict positivity of `statAsympExpIntegrand P` for `1 < P`. -/
theorem statAsympExpIntegrand_pos {P : ℝ} (hP : 1 < P) : 0 < statAsympExpIntegrand P := by
  rw [statAsympExpIntegrand_def,
    integral_pos_iff_support_of_nonneg (fun x ↦ by
      exact mul_nonneg (Real.sqrt_nonneg _) (statGaussianDensity_nonneg P x))
      (integrable_sqrt_one_add_sq_mul_statGaussianDensity P)]
  have hsupp :
      Function.support (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * statGaussianDensity P x) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (Real.sqrt_pos.mpr (by positivity)) (statGaussianDensity_pos hP x)).ne'
  rw [hsupp]
  simp

/-- Asymptotic expectation `E_∞(Φ₂)` on `[T, T + U]` with `P = √(T / (2 * π))`. -/
def statAsympExpPhi2 (T U : ℝ) : ℝ :=
  ∫ _ in T..(T + U), statAsympExpIntegrand (Real.sqrt (T / (2 * Real.pi)))

/-- Definitional unfolding lemma for `statAsympExpPhi2`. -/
theorem statAsympExpPhi2_def (T U : ℝ) :
    statAsympExpPhi2 T U =
      ∫ _ in T..(T + U), statAsympExpIntegrand (Real.sqrt (T / (2 * Real.pi))) := by rfl

/-- Evaluation `E_∞(Φ₂) = U * E_∞(√(1 + Φ₁^2))` with `P = √(T / (2 * π))`. -/
theorem statAsympExpPhi2_eq_mul (T U : ℝ) :
    statAsympExpPhi2 T U = U * statAsympExpIntegrand (Real.sqrt (T / (2 * Real.pi))) := by
  rw [statAsympExpPhi2_def, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]

/-- Statistical arc length `⟨L(t, U)⟩|_S = E_∞(Φ₂)` of the Riemann `Z(t)`-curve. -/
def statArcLength (T U : ℝ) : ℝ :=
  statAsympExpPhi2 T U

/-- Definitional unfolding lemma for `statArcLength`. -/
theorem statArcLength_def (T U : ℝ) :
    statArcLength T U = statAsympExpPhi2 T U := by rfl

/-- Evaluation `statArcLength T U = U * statAsympExpIntegrand (√(T / (2 * π)))`. -/
theorem statArcLength_eq_mul (T U : ℝ) :
    statArcLength T U = U * statAsympExpIntegrand (Real.sqrt (T / (2 * Real.pi))) := by
  rw [statArcLength_def, statAsympExpPhi2_eq_mul]

/-! ### Section 5: Auxiliary integral `F(β)` and reduction to `besselK` -/

/-- Auxiliary integral `F(β) = ∫ x in Ioi 0, √(1 + x^2) * exp (-β * x^2)`. -/
def moserBesselF (β : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.sqrt (1 + x ^ 2) * Real.exp (-β * x ^ 2)

/-- Definitional unfolding lemma for `moserBesselF`. -/
theorem moserBesselF_def (β : ℝ) :
    moserBesselF β = ∫ x in Ioi (0 : ℝ), Real.sqrt (1 + x ^ 2) * Real.exp (-β * x ^ 2) := by rfl

/-- Integrability of `x ↦ √(1 + x^2) * exp (-β * x^2)` on `(0, ∞)` for `0 < β`. -/
theorem integrableOn_sqrt_one_add_sq_mul_exp_neg_mul_sq {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * Real.exp (-β * x ^ 2)) (Ioi 0) :=
  (integrable_sqrt_one_add_sq_mul_exp_neg_mul_sq hβ).integrableOn

/-- Expression `E_∞(√(1 + Φ₁^2)) = √(3 / π) / (log P)^(3 / 2) * F(β)` for every `P : ℝ`. -/
theorem statAsympExpIntegrand_eq_moserBesselF (P : ℝ) :
    statAsympExpIntegrand P =
      Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ) *
        moserBesselF (statGaussianParam P) := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) * Real.exp (-statGaussianParam P * x ^ 2)
  have habs := integral_comp_abs (f := f)
  have heven : (fun x : ℝ ↦ f |x|) = f := by
    ext x
    simp [f, sq_abs]
  rw [heven] at habs
  have hpull :
      statAsympExpIntegrand P =
        ((1 / 2) * Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ)) * ∫ x : ℝ, f x := by
    rw [statAsympExpIntegrand_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [statGaussianDensity_def]
    ring
  rw [hpull, habs, ← moserBesselF_def]
  ring

/-- Representation `F(β) = (1 / 4) * exp (β / 2) * (K_0(β / 2) + K_1(β / 2))` for `0 < β`. -/
theorem moserBesselF_eq_besselK {β : ℝ} (hβ : 0 < β) :
    moserBesselF β =
      (1 / 4) * Real.exp (β / 2) * (Real.besselK 0 (β / 2) + Real.besselK 1 (β / 2)) := by
  have himg : Real.sinh '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ (by simpa using Real.sinh_strictMono ht), fun hx ↦ ?_⟩
    exact ⟨Real.arsinh x, Real.arsinh_pos_iff.mpr hx, Real.sinh_arsinh x⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    (fun t _ ↦ (Real.hasDerivAt_sinh t).hasDerivWithinAt) Real.sinh_injective.injOn
    (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * Real.exp (-β * x ^ 2))
  rw [himg, ← moserBesselF_def] at hsub
  have hsimp :
      ∫ t in Ioi (0 : ℝ), |Real.cosh t| •
          (Real.sqrt (1 + Real.sinh t ^ 2) * Real.exp (-β * Real.sinh t ^ 2)) =
        ((1 / 2) * Real.exp (β / 2)) *
          ∫ t in Ioi (0 : ℝ),
            Real.exp (-(β / 2) * Real.cosh (2 * t)) * (Real.cosh (2 * t) + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hcosh_sq : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hsqrt_cosh : Real.sqrt (1 + Real.sinh t ^ 2) = Real.cosh t := by
      rw [hcosh_sq, Real.sqrt_sq (Real.cosh_pos t).le]
    have h2cosh : 2 * Real.cosh t ^ 2 = Real.cosh (2 * t) + 1 := by
      rw [Real.cosh_eq, Real.cosh_eq, show 2 * t = t + t by ring,
        show -(t + t) = -t + -t by ring, Real.exp_add, Real.exp_add]
      have hmul : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination hmul
    have h2sinh : 2 * Real.sinh t ^ 2 = Real.cosh (2 * t) - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq t, h2cosh]
    have hexp_eq :
        Real.exp (-β * Real.sinh t ^ 2) =
          Real.exp (β / 2) * Real.exp (-(β / 2) * Real.cosh (2 * t)) := by
      rw [← Real.exp_add]
      congr 1
      linear_combination -(β / 2) * h2sinh
    rw [smul_eq_mul, abs_of_pos (Real.cosh_pos t), hsqrt_cosh, hexp_eq]
    linear_combination 1 / 2 * Real.exp (β / 2) * Real.exp (-(β / 2) * Real.cosh (2 * t)) *
      h2cosh
  have hscale := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-(β / 2) * Real.cosh u) * (Real.cosh u + 1)) (0 : ℝ) two_pos
  rw [mul_zero, smul_eq_mul] at hscale
  have hsplit :
      ∫ u in Ioi (0 : ℝ), Real.exp (-(β / 2) * Real.cosh u) * (Real.cosh u + 1) =
        Real.besselK 0 (β / 2) + Real.besselK 1 (β / 2) := by
    have h0 := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 (half_pos hβ)
    have h1 := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 (half_pos hβ)
    have hcongr :
        ∫ u in Ioi (0 : ℝ), Real.exp (-(β / 2) * Real.cosh u) * (Real.cosh u + 1) =
          ∫ u in Ioi (0 : ℝ),
            (Real.exp (-(β / 2) * Real.cosh u) * Real.cosh (0 * u) +
              Real.exp (-(β / 2) * Real.cosh u) * Real.cosh (1 * u)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [zero_mul, Real.cosh_zero, mul_one, one_mul]
      ring
    rw [hcongr, integral_add h0 h1, ← Real.besselK_def, ← Real.besselK_def]
  rw [hsub, hsimp, hscale, hsplit]
  ring

/-! ### Small-argument asymptotics of `Real.besselK` and `moserBesselF` -/

private lemma integrableOn_exp_neg_Ioi_local (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi a) := by
  simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a

private lemma integral_exp_neg_Ioi_local (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-t) = Real.exp (-a) := by
  have hderiv : ∀ t ∈ Ici a, HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id' t).neg
    exact (h1.exp.neg).congr_deriv (by ring)
  have htop : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_Ioi_local a) htop
  linarith

private lemma integrableOn_exp_neg_mul_cosh_mul_sinh {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.sinh t) (Ioi 0) := by
  refine (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hx).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hsinh_nn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht.le
  have hsinh_le : Real.sinh t ≤ Real.cosh t := by
    linarith [Real.cosh_sub_sinh t, Real.exp_pos (-t)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hsinh_nn), one_mul]
  exact mul_le_mul_of_nonneg_left hsinh_le (Real.exp_pos _).le

private lemma integral_exp_neg_mul_cosh_mul_sinh {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.sinh t = Real.exp (-x) / x := by
  have hint := integrableOn_exp_neg_mul_cosh_mul_sinh hx
  have hderiv :
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -x⁻¹ * Real.exp (-x * Real.cosh u))
          (Real.exp (-x * Real.cosh t) * Real.sinh t) t := by
    intro t _
    have hc : HasDerivAt (fun u : ℝ ↦ -x * Real.cosh u) (-x * Real.sinh t) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-x)).congr_deriv (by ring)
    refine (hc.exp.const_mul (-x⁻¹)).congr_deriv ?_
    field_simp [hx.ne']
  have htop : Tendsto (fun u : ℝ ↦ -x⁻¹ * Real.exp (-x * Real.cosh u)) atTop (𝓝 0) := by
    have hcosh : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun u ↦ ?_) (tendsto_id.atTop_div_const two_pos)
      rcases le_or_gt 0 u with hu | hu
      · have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h2 : 0 ≤ Real.exp (-u) := (Real.exp_pos (-u)).le
        rw [Real.cosh_eq]
        dsimp only [id_eq]
        linarith
      · dsimp only [id_eq]
        linarith [Real.cosh_pos u]
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-x * Real.cosh u)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun u : ℝ ↦ -x * Real.cosh u) atTop atBot := by
        rw [show (fun u : ℝ ↦ -x * Real.cosh u) = fun u ↦ -(x * Real.cosh u) by ext u; ring]
        exact tendsto_neg_atTop_atBot.comp (hcosh.const_mul_atTop hx)
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul (-x⁻¹)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [Real.cosh_zero, mul_one] at hftc
  linarith [show -x⁻¹ * Real.exp (-x) = -(Real.exp (-x) / x) by ring]

private lemma abs_besselK_one_sub_inv_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    |Real.besselK 1 x - x⁻¹| ≤ 2 * (x * (|Real.log x| + 1)) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi_local 0
  have h1_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.exp (-t)) (Ioi 0) := by
    refine hexp_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    have hexp_le : Real.exp (-x * Real.cosh t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos t])
    exact mul_le_of_le_one_left (Real.exp_pos _).le hexp_le
  have hsinh_int := integrableOn_exp_neg_mul_cosh_mul_sinh hx0
  have hsplit_K1 :
      Real.besselK 1 x =
        Real.exp (-x) / x +
          ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.exp (-t) := by
    have hcongr :
        Real.besselK 1 x =
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (-x * Real.cosh t) * Real.sinh t +
              Real.exp (-x * Real.cosh t) * Real.exp (-t)) := by
      rw [Real.besselK_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [one_mul, ← mul_add]
      congr 1
      linarith [Real.cosh_sub_sinh t]
    rw [hcongr, integral_add hsinh_int h1_int, integral_exp_neg_mul_cosh_mul_sinh hx0]
  have hid :
      Real.besselK 1 x - x⁻¹ =
        (Real.exp (-x) - 1 + x) / x +
          ∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) - 1) * Real.exp (-t) := by
    have hone : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
      simpa using integral_exp_neg_Ioi_local 0
    have hsub_int :
        ∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) - 1) * Real.exp (-t) =
          (∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.exp (-t)) - 1 := by
      have hcongr :
          (fun t : ℝ ↦ (Real.exp (-x * Real.cosh t) - 1) * Real.exp (-t)) =
            fun t ↦ Real.exp (-x * Real.cosh t) * Real.exp (-t) - Real.exp (-t) := by
        ext t; ring
      rw [hcongr, integral_sub h1_int hexp_int, hone]
    rw [hsplit_K1, hsub_int]
    field_simp [hx0.ne']
    ring
  have hterm1 : |(Real.exp (-x) - 1 + x) / x| ≤ x := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t
    have hderiv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt g (1 - Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id' t).neg
      exact ((h1.exp.sub_const 1).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hbd : ∀ t ∈ Icc (0 : ℝ) x, ‖1 - Real.exp (-t)‖ ≤ x := by
      intro t ht
      have hnn : 0 ≤ 1 - Real.exp (-t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      have hle : 1 - Real.exp (-t) ≤ x := by
        have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        linarith [ht.2]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (f' := fun t ↦ 1 - Real.exp (-t)) (s := Icc (0 : ℝ) x) (C := x)
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbd (convex_Icc 0 x)
      (⟨le_rfl, hx0.le⟩ : (0 : ℝ) ∈ Icc 0 x) ⟨hx0.le, le_rfl⟩
    have hg0 : g 0 = 0 := by simp [g]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hg0, sub_zero, sub_zero, abs_of_pos hx0] at hmv
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    simpa [g, sq] using hmv
  have hterm2 :
      |∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) - 1) * Real.exp (-t)| ≤
        x * (|Real.log x| + 1) := by
    let T : ℝ := -Real.log x
    have hT_nn : 0 ≤ T := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
    have hdiff_int :
        IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t)) (Ioi 0) := by
      have hcongr :
          (fun t : ℝ ↦ (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t)) =
            fun t ↦ Real.exp (-t) - Real.exp (-x * Real.cosh t) * Real.exp (-t) := by
        ext t; ring
      rw [hcongr]
      exact hexp_int.sub h1_int
    have hint_neg :
        |∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) - 1) * Real.exp (-t)| =
          ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t) := by
      have hnonneg :
          0 ≤ ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t) := by
        refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
        have hexp_le : Real.exp (-x * Real.cosh t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos t])
        exact mul_nonneg (sub_nonneg.mpr hexp_le) (Real.exp_pos _).le
      have hswap :
          (∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) - 1) * Real.exp (-t)) =
            -(∫ t in Ioi (0 : ℝ), (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        ring
      rw [hswap, abs_neg, abs_of_nonneg hnonneg]
    have hsplit :
        ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t) =
          (∫ t in Ioc (0 : ℝ) T, (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t)) +
            ∫ t in Ioi T, (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t) := by
      rw [← Ioc_union_Ioi_eq_Ioi hT_nn,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hdiff_int.mono_set Ioc_subset_Ioi_self) (hdiff_int.mono_set (Ioi_subset_Ioi hT_nn))]
    have hb1 :
        ∫ t in Ioc (0 : ℝ) T, (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t) ≤
          x * |Real.log x| := by
      have hconst : ∫ _ in Ioc (0 : ℝ) T, x = x * |Real.log x| := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hT_nn, sub_zero, smul_eq_mul, mul_comm,
          abs_of_nonpos (Real.log_nonpos hx0.le hx1)]
      refine (setIntegral_mono_on (hdiff_int.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_).trans_eq
        hconst
      have h1 : 1 - Real.exp (-x * Real.cosh t) ≤ x * Real.cosh t := by
        linarith [Real.add_one_le_exp (-x * Real.cosh t)]
      have h2 : Real.cosh t * Real.exp (-t) ≤ 1 := by
        rw [Real.cosh_eq]
        have hmul : Real.exp t * Real.exp (-t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hsq : Real.exp (-t) * Real.exp (-t) ≤ 1 := by
          have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          nlinarith [Real.exp_pos (-t)]
        nlinarith
      calc
        (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t)
            ≤ (x * Real.cosh t) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = x * (Real.cosh t * Real.exp (-t)) := by ring
        _ ≤ x * 1 := mul_le_mul_of_nonneg_left h2 hx0.le
        _ = x := mul_one x
    have hb2 :
        ∫ t in Ioi T, (1 - Real.exp (-x * Real.cosh t)) * Real.exp (-t) ≤ x := by
      have heval : ∫ t in Ioi T, Real.exp (-t) = x := by
        rw [integral_exp_neg_Ioi_local T, show -T = Real.log x by dsimp [T]; ring, Real.exp_log hx0]
      refine (setIntegral_mono_on (hdiff_int.mono_set (Ioi_subset_Ioi hT_nn))
        (integrableOn_exp_neg_Ioi_local T) measurableSet_Ioi fun t _ ↦ ?_).trans_eq heval
      have h1 : 1 - Real.exp (-x * Real.cosh t) ≤ 1 := by linarith [Real.exp_pos (-x * Real.cosh t)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h1
    rw [hint_neg, hsplit]
    linarith [show x * |Real.log x| + x = x * (|Real.log x| + 1) by ring]
  have hx_le : x ≤ x * (|Real.log x| + 1) := by
    nlinarith [abs_nonneg (Real.log x)]
  calc
    |Real.besselK 1 x - x⁻¹|
        ≤ |(Real.exp (-x) - 1 + x) / x| +
            |∫ t in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh t) - 1) * Real.exp (-t)| := by
      rw [hid]; exact abs_add_le _ _
    _ ≤ x + x * (|Real.log x| + 1) := add_le_add hterm1 hterm2
    _ ≤ 2 * (x * (|Real.log x| + 1)) := by linarith

/-- Small-argument asymptotic of `K_1`: `K_1(x) - x⁻¹ = O(x * (|log x| + 1))` as `x → 0⁺`. -/
theorem besselK_one_sub_inv_isBigO :
    (fun x ↦ Real.besselK 1 x - x⁻¹) =O[𝓝[>] 0] (fun x ↦ x * (|Real.log x| + 1)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  have hnn : 0 ≤ x * (|Real.log x| + 1) :=
    mul_nonneg hx.1.le (add_nonneg (abs_nonneg _) zero_le_one)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact abs_besselK_one_sub_inv_le hx

/-- Small-argument asymptotic of `K_0`: `K_0(x) - log (2 / x) = O(1)` as `x → 0⁺`. -/
theorem besselK_zero_sub_log_isBigO :
    (fun x ↦ Real.besselK 0 x - Real.log (2 / x)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  have hmul_le : ∀ t ∈ Ioc (0 : ℝ) 1, t * (|Real.log t| + 1) ≤ 3 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hlog_neg : |Real.log t| = -Real.log t := abs_of_nonpos (Real.log_nonpos ht0.le ht1)
    have hpow : -Real.log t = 2 * Real.log (t ^ (-(1 / 2 : ℝ))) := by
      rw [Real.log_rpow ht0]
      ring
    have hlog_le : Real.log (t ^ (-(1 / 2 : ℝ))) ≤ t ^ (-(1 / 2 : ℝ)) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _)).trans (by linarith)
    have ht_half : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]
      norm_num
    have ht_half_le : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hlog_le ht0.le]
  let g : ℝ → ℝ := fun t ↦ Real.besselK 0 t - Real.log (2 / t)
  refine IsBigO.of_bound (|g 1| + 6) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hderiv : ∀ t ∈ Icc x 1, HasDerivAt g (-(Real.besselK 1 t - t⁻¹)) t := by
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hK0 : HasDerivAt (Real.besselK 0) (-Real.besselK 1 t) t := by
      have h := Real.hasDerivAt_besselK 0 ht0
      rw [zero_sub, zero_add, Real.besselK_neg_left, ← two_mul,
        show -(2 * Real.besselK 1 t) / 2 = -Real.besselK 1 t by ring] at h
      exact h
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (2 / u)) (-t⁻¹) t := by
      have h2 : HasDerivAt (fun u : ℝ ↦ 2 / u) (-2 / t ^ 2) t := by
        refine ((hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_id' t) ht0.ne').congr_deriv ?_
        ring
      have hcomp := (Real.hasDerivAt_log (div_pos two_pos ht0).ne').comp t h2
      refine hcomp.congr_deriv ?_
      field_simp [ht0.ne']
    exact (hK0.sub hlog).congr_deriv (by ring)
  have hbd : ∀ t ∈ Icc x 1, ‖-(Real.besselK 1 t - t⁻¹)‖ ≤ 6 := by
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    rw [Real.norm_eq_abs, abs_neg]
    have h1 := abs_besselK_one_sub_inv_le ⟨ht0, ht.2⟩
    have h2 := hmul_le t ⟨ht0, ht.2⟩
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun t ↦ -(Real.besselK 1 t - t⁻¹)) (s := Icc x 1) (C := 6)
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbd (convex_Icc x 1)
    (⟨le_rfl, hx1⟩ : x ∈ Icc x 1) ⟨hx1, le_rfl⟩
  rw [Real.norm_eq_abs] at hmv
  have hgx : |g x| ≤ |g 1| + 6 := by
    calc
      |g x| = |g 1 - (g 1 - g x)| := by ring_nf
      _ ≤ |g 1| + |g 1 - g x| := abs_sub _ _
      _ ≤ |g 1| + 6 * ‖1 - x‖ := by linarith
      _ ≤ |g 1| + 6 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx1)]
        nlinarith [hx0]
  simpa [g] using hgx

private lemma tendsto_half_statGaussianParam_nhdsGT_zero :
    Tendsto (fun P : ℝ ↦ statGaussianParam P / 2) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hpow : Tendsto (fun P : ℝ ↦ 8 * (Real.log P) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp Real.tendsto_log_atTop |>.const_mul_atTop
        (by norm_num : (0 : ℝ) < 8)
    have hdiv : Tendsto (fun P : ℝ ↦ (3 : ℝ) / (8 * (Real.log P) ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    refine hdiv.congr' ?_
    filter_upwards with P
    rw [statGaussianParam_def]
    ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
    exact half_pos (statGaussianParam_pos hP)

/-- Small-`β` asymptotic `K_0(β / 2) - 3 * log (log P) = O(1)` as `P → ∞`. -/
theorem besselK_zero_half_beta_asymp :
    (fun P ↦ Real.besselK 0 (statGaussianParam P / 2) - 3 * Real.log (Real.log P))
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  have hcomp := besselK_zero_sub_log_isBigO.comp_tendsto tendsto_half_statGaussianParam_nhdsGT_zero
  have hconst : (fun _ : ℝ ↦ Real.log (16 / 3)) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
    isBigO_const_one (E := ℝ) (F := ℝ) (Real.log (16 / 3)) atTop
  refine (hcomp.add hconst).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
  have hlog : 0 < Real.log P := Real.log_pos hP
  have harg : 2 / (statGaussianParam P / 2) = (16 / 3 : ℝ) * (Real.log P) ^ 3 := by
    rw [statGaussianParam_def]
    field_simp [hlog.ne']
    ring
  dsimp only [Function.comp_apply]
  rw [harg, Real.log_mul (by positivity) (pow_pos hlog 3).ne',
    Real.log_pow, Nat.cast_ofNat]
  ring

/-- Small-`β` asymptotic `K_1(β / 2) - 8 / 3 * (log P)^3 = O(log (log P) / (log P)^3)`
as `P → ∞`. -/
theorem besselK_one_half_beta_asymp :
    (fun P ↦ Real.besselK 1 (statGaussianParam P / 2) - 8 / 3 * (Real.log P) ^ 3)
      =O[atTop] (fun P ↦ Real.log (Real.log P) / (Real.log P) ^ 3) := by
  have hcomp := besselK_one_sub_inv_isBigO.comp_tendsto tendsto_half_statGaussianParam_nhdsGT_zero
  have hbound :
      (fun P : ℝ ↦
          (statGaussianParam P / 2) * (|Real.log (statGaussianParam P / 2)| + 1))
        =O[atTop] (fun P ↦ Real.log (Real.log P) / (Real.log P) ^ 3) := by
    refine IsBigO.of_bound (3 / 8 * (|Real.log (3 / 8)| + 4)) ?_
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with P hP
    have hP0 : 0 < P := (Real.exp_pos _).trans hP
    have hlog1 : Real.exp 1 < Real.log P := (Real.lt_log_iff_exp_lt hP0).mpr hP
    have hlog_pos : 0 < Real.log P := (Real.exp_pos 1).trans hlog1
    have hlog2 : 1 < Real.log (Real.log P) := (Real.lt_log_iff_exp_lt hlog_pos).mpr hlog1
    have hβ2_eq : statGaussianParam P / 2 = (3 / 8 : ℝ) * ((Real.log P) ^ 3)⁻¹ := by
      rw [statGaussianParam_def]
      ring
    have hβ2_pos : 0 < statGaussianParam P / 2 := by
      rw [hβ2_eq]
      positivity
    have hlog_eq :
        Real.log (statGaussianParam P / 2) =
          Real.log (3 / 8) - 3 * Real.log (Real.log P) := by
      rw [hβ2_eq, Real.log_mul (by norm_num) (inv_ne_zero (pow_pos hlog_pos 3).ne'),
        Real.log_inv, Real.log_pow, Nat.cast_ofNat]
      ring
    have habs_log :
        |Real.log (statGaussianParam P / 2)| + 1 ≤
          (|Real.log (3 / 8)| + 4) * Real.log (Real.log P) := by
      rw [hlog_eq]
      have h1 : |Real.log (3 / 8) - 3 * Real.log (Real.log P)| ≤
          |Real.log (3 / 8)| + |3 * Real.log (Real.log P)| := abs_sub _ _
      have h2 : |3 * Real.log (Real.log P)| = 3 * Real.log (Real.log P) :=
        abs_of_pos (mul_pos (by norm_num) (zero_lt_one.trans hlog2))
      have h3 : |Real.log (3 / 8)| ≤ |Real.log (3 / 8)| * Real.log (Real.log P) :=
        le_mul_of_one_le_right (abs_nonneg _) hlog2.le
      nlinarith [hlog2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos hβ2_pos (by positivity)),
      abs_of_pos (div_pos (zero_lt_one.trans hlog2) (pow_pos hlog_pos 3))]
    calc
      (statGaussianParam P / 2) * (|Real.log (statGaussianParam P / 2)| + 1)
          ≤ ((3 / 8 : ℝ) * ((Real.log P) ^ 3)⁻¹) *
              ((|Real.log (3 / 8)| + 4) * Real.log (Real.log P)) := by
        rw [← hβ2_eq]
        exact mul_le_mul_of_nonneg_left habs_log hβ2_pos.le
      _ = (3 / 8 * (|Real.log (3 / 8)| + 4)) * (Real.log (Real.log P) / (Real.log P) ^ 3) := by
        ring
  refine (hcomp.trans hbound).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
  have hlog : 0 < Real.log P := Real.log_pos hP
  dsimp only [Function.comp_apply]
  rw [statGaussianParam_def]
  field_simp [hlog.ne']
  ring

/-- Small-`β` asymptotic `F(β) - 2 / 3 * (log P)^3 = O(log (log P))` as `P → ∞`. -/
theorem moserBesselF_asymp :
    (fun P ↦ moserBesselF (statGaussianParam P) - 2 / 3 * (Real.log P) ^ 3)
      =O[atTop] (fun P ↦ Real.log (Real.log P)) := by
  have hone_le_loglog : ∀ᶠ P : ℝ in atTop, 1 ≤ Real.log (Real.log P) := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with P hP
    have hP0 : 0 < P := (Real.exp_pos _).trans hP
    have hlog1 : Real.exp 1 < Real.log P := (Real.lt_log_iff_exp_lt hP0).mpr hP
    exact ((Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hlog1)).mpr hlog1).le
  have hone_isBigO : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] (fun P ↦ Real.log (Real.log P)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hone_le_loglog] with P hP
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul, abs_of_nonneg (zero_le_one.trans hP)]
    exact hP
  have hK0_isBigO :
      (fun P ↦ Real.besselK 0 (statGaussianParam P / 2)) =O[atTop]
        (fun P ↦ Real.log (Real.log P)) := by
    have h3 :
        (fun P : ℝ ↦ 3 * Real.log (Real.log P)) =O[atTop] (fun P ↦ Real.log (Real.log P)) :=
      (isBigO_refl _ _).const_mul_left 3
    have hsum := (besselK_zero_half_beta_asymp.trans hone_isBigO).add h3
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards with P
    ring
  have hK1_isBigO :
      (fun P ↦ Real.besselK 1 (statGaussianParam P / 2) - 8 / 3 * (Real.log P) ^ 3) =O[atTop]
        (fun P ↦ Real.log (Real.log P)) := by
    refine besselK_one_half_beta_asymp.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop (Real.exp 1), hone_le_loglog] with P hP hll
    have hlog1 : 1 < Real.log P := (Real.lt_log_iff_exp_lt (Real.exp_pos 1 |>.trans hP)).mpr hP
    have hpow1 : 1 ≤ (Real.log P) ^ 3 := one_le_pow₀ hlog1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (div_nonneg (zero_le_one.trans hll) (by positivity)),
      abs_of_nonneg (zero_le_one.trans hll)]
    exact div_le_self (zero_le_one.trans hll) hpow1
  have hexp_isBigO :
      (fun P ↦ Real.exp (statGaussianParam P / 2)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine isBigO_const_of_tendsto (y := (1 : ℝ)) ?_ one_ne_zero
    have h0 := (Real.continuous_exp.tendsto 0).comp
      (tendsto_half_statGaussianParam_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
    simpa [Real.exp_zero, Function.comp_def] using h0
  have hexp_sub_isBigO :
      (fun P ↦ 2 / 3 * (Real.log P) ^ 3 * (Real.exp (statGaussianParam P / 2) - 1)) =O[atTop]
        (fun P ↦ Real.log (Real.log P)) := by
    refine IsBigO.trans ?_ hone_isBigO
    refine IsBigO.of_bound (Real.exp 1 / 4) ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with P hP
    have hP0 : 0 < P := (Real.exp_pos 1).trans hP
    have hlog1 : 1 < Real.log P := (Real.lt_log_iff_exp_lt hP0).mpr hP
    have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hβ2_pos : 0 < statGaussianParam P / 2 :=
      half_pos (statGaussianParam_pos (lt_trans (by linarith) hP))
    have hβ2_le : statGaussianParam P / 2 ≤ 1 := by
      rw [statGaussianParam_def]
      have hpow1 : 1 ≤ (Real.log P) ^ 3 := one_le_pow₀ hlog1.le
      rw [div_div, div_le_one (by positivity)]
      linarith
    have hexp_sub_le : |Real.exp (statGaussianParam P / 2) - 1| ≤
        Real.exp 1 * (statGaussianParam P / 2) := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
        (f' := Real.exp) (s := Icc 0 1) (C := Real.exp 1)
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
          exact Real.exp_le_exp.mpr hu.2)
        (convex_Icc 0 1) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) ⟨hβ2_pos.le, hβ2_le⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_zero, sub_zero,
        abs_of_nonneg hβ2_pos.le] at hmv
      exact hmv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_mul,
      abs_of_pos (by positivity : 0 < 2 / 3 * (Real.log P) ^ 3)]
    calc
      2 / 3 * (Real.log P) ^ 3 * |Real.exp (statGaussianParam P / 2) - 1|
          ≤ 2 / 3 * (Real.log P) ^ 3 * (Real.exp 1 * (statGaussianParam P / 2)) :=
        mul_le_mul_of_nonneg_left hexp_sub_le (by positivity)
      _ = Real.exp 1 / 4 := by
        rw [statGaussianParam_def]
        field_simp [hlog1.ne']
  have hmain :
      (fun P ↦
          (1 / 4 : ℝ) * Real.exp (statGaussianParam P / 2) *
              (Real.besselK 0 (statGaussianParam P / 2) +
                (Real.besselK 1 (statGaussianParam P / 2) - 8 / 3 * (Real.log P) ^ 3)) +
            2 / 3 * (Real.log P) ^ 3 * (Real.exp (statGaussianParam P / 2) - 1))
        =O[atTop] (fun P ↦ Real.log (Real.log P)) := by
    have hprod := (hexp_isBigO.const_mul_left (1 / 4)).mul (hK0_isBigO.add hK1_isBigO)
    simp only [one_mul] at hprod
    exact hprod.add hexp_sub_isBigO
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
  rw [moserBesselF_eq_besselK (statGaussianParam_pos hP)]
  ring

/-! ### Main Theorem `(3.8)` and Corollary `(3.9)` -/

/-- Logarithmic scaling `(log (√(T / (2 * π))))^(3 / 2) / ((2 √2)⁻¹ * (log T)^(3 / 2)) → 1`
as `T → ∞`. -/
theorem tendsto_log_sqrt_div_two_pi_rpow_three_halves :
    Tendsto
      (fun T : ℝ ↦
        (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ (3 / 2 : ℝ) /
          (1 / (2 * Real.sqrt 2) * (Real.log T) ^ (3 / 2 : ℝ)))
      atTop (𝓝 1) := by
  have hratio_lim :
      Tendsto (fun T : ℝ ↦ Real.log (Real.sqrt (T / (2 * Real.pi))) / Real.log T)
        atTop (𝓝 (1 / 2)) := by
    have hlog_div : Tendsto (fun T : ℝ ↦ Real.log (2 * Real.pi) / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hlim :
        Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.log (2 * Real.pi) / Real.log T))
          atTop (𝓝 ((1 / 2 : ℝ) * (1 - 0))) :=
      (tendsto_const_nhds.sub hlog_div).const_mul (1 / 2)
    rw [sub_zero, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
    have hT0 : 0 < T := (by positivity : 0 < 2 * Real.pi).trans hT
    have hlogT : Real.log T ≠ 0 := by
      have h1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
      exact (Real.log_pos (h1.trans hT)).ne'
    rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos hT0 (by positivity)),
      Real.log_div hT0.ne' (by positivity)]
    field_simp [hlogT]
  have hrpow_lim :
      Tendsto
        (fun T : ℝ ↦ (Real.log (Real.sqrt (T / (2 * Real.pi))) / Real.log T) ^ (3 / 2 : ℝ))
        atTop (𝓝 ((1 / 2 : ℝ) ^ (3 / 2 : ℝ))) :=
    hratio_lim.rpow (tendsto_const_nhds (x := (3 / 2 : ℝ))) (Or.inl (by norm_num))
  have hhalf_pow : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 1 / (2 * Real.sqrt 2) := by
    have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [one_div, Real.inv_rpow zero_le_two, h2, one_div]
  have hdiv_lim := (hrpow_lim.div_const (1 / (2 * Real.sqrt 2)))
  rw [hhalf_pow, div_self (by positivity)] at hdiv_lim
  refine hdiv_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
  have h1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt : 1 < Real.sqrt (T / (2 * Real.pi)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by positivity)]
    linarith
  have hlog_P : 0 ≤ Real.log (Real.sqrt (T / (2 * Real.pi))) := (Real.log_pos hsqrt).le
  have hlog_T : 0 ≤ Real.log T := (Real.log_pos (h1.trans hT)).le
  rw [Real.div_rpow hlog_P hlog_T]
  ring

private lemma tendsto_moserBesselF_div_atTop :
    Tendsto
      (fun P : ℝ ↦ moserBesselF (statGaussianParam P) / (2 / 3 * (Real.log P) ^ 3))
      atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := moserBesselF_asymp.bound
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hlog_ratio : Tendsto (fun P : ℝ ↦ Real.log (Real.log P) / (Real.log P) ^ 3) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (3 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3)).tendsto_div_nhds_zero
    have hcomp := h0.comp Real.tendsto_log_atTop
    refine hcomp.congr' ?_
    filter_upwards with P
    dsimp only [Function.comp_apply]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbd_lim :
      Tendsto (fun P : ℝ ↦ (3 / 2 * C') * (Real.log (Real.log P) / (Real.log P) ^ 3))
        atTop (𝓝 0) := by
    simpa using hlog_ratio.const_mul (3 / 2 * C')
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hC, eventually_gt_atTop (Real.exp 1),
    (Metric.tendsto_nhds.mp hbd_lim) ε hε] with P hCP hP hεP
  have hP0 : 0 < P := (Real.exp_pos 1).trans hP
  have hlog1 : 1 < Real.log P := (Real.lt_log_iff_exp_lt hP0).mpr hP
  have hlog_pos : 0 < Real.log P := zero_lt_one.trans hlog1
  have hll_nn : 0 ≤ Real.log (Real.log P) := (Real.log_pos hlog1).le
  have hdenom_pos : 0 < 2 / 3 * (Real.log P) ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hll_nn] at hCP
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC'_nn)
      (div_nonneg hll_nn (by positivity)))] at hεP
  have hle :
      |moserBesselF (statGaussianParam P) / (2 / 3 * (Real.log P) ^ 3) - 1| ≤
        (3 / 2 * C') * (Real.log (Real.log P) / (Real.log P) ^ 3) := by
    have hdiv :
        moserBesselF (statGaussianParam P) / (2 / 3 * (Real.log P) ^ 3) - 1 =
          (moserBesselF (statGaussianParam P) - 2 / 3 * (Real.log P) ^ 3) /
            (2 / 3 * (Real.log P) ^ 3) := by
      field_simp [hdenom_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
    have hCC' : C * Real.log (Real.log P) ≤ C' * Real.log (Real.log P) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hll_nn
    calc
      |moserBesselF (statGaussianParam P) - 2 / 3 * (Real.log P) ^ 3|
          ≤ C' * Real.log (Real.log P) := hCP.trans hCC'
      _ = (3 / 2 * C') * (Real.log (Real.log P) / (Real.log P) ^ 3) *
            (2 / 3 * (Real.log P) ^ 3) := by
        field_simp [hlog_pos.ne']
  rw [Real.dist_eq]
  exact hle.trans_lt hεP

/-- **Main Theorem (Eq. (3.8))**:
`E_∞(√(1 + Φ₁^2)) ~ (6 * π)^(-1 / 2) * (log T)^(3 / 2)` as `T → ∞`, where
`P = √(T / (2 * π))`. -/
theorem tendsto_statAsympExpIntegrand_div :
    Tendsto
      (fun T : ℝ ↦
        statAsympExpIntegrand (Real.sqrt (T / (2 * Real.pi))) /
          (1 / Real.sqrt (6 * Real.pi) * (Real.log T) ^ (3 / 2 : ℝ)))
      atTop (𝓝 1) := by
  have hP_top : Tendsto (fun T : ℝ ↦ Real.sqrt (T / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have h1 :
      Tendsto
        (fun T : ℝ ↦
          statAsympExpIntegrand (Real.sqrt (T / (2 * Real.pi))) /
            (Real.sqrt (3 / Real.pi) * (2 / 3) *
              (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ (3 / 2 : ℝ)))
        atTop (𝓝 1) := by
    refine (tendsto_moserBesselF_div_atTop.comp hP_top).congr' ?_
    filter_upwards [hP_top.eventually (eventually_gt_atTop (1 : ℝ))] with T hT
    let P : ℝ := Real.sqrt (T / (2 * Real.pi))
    have hlog : 0 < Real.log P := Real.log_pos hT
    have hrpow_mul :
        (Real.log P) ^ (3 / 2 : ℝ) * (Real.log P) ^ (3 / 2 : ℝ) = (Real.log P) ^ 3 := by
      rw [← Real.rpow_add hlog, show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    dsimp only [Function.comp_apply]
    symm
    change statAsympExpIntegrand P /
        (Real.sqrt (3 / Real.pi) * (2 / 3) * (Real.log P) ^ (3 / 2 : ℝ)) =
      moserBesselF (statGaussianParam P) / (2 / 3 * (Real.log P) ^ 3)
    rw [statAsympExpIntegrand_eq_moserBesselF P]
    have hrpow_ne : (Real.log P) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog _).ne'
    have hsqrt_ne : Real.sqrt (3 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc
      Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ) *
            moserBesselF (statGaussianParam P) /
          (Real.sqrt (3 / Real.pi) * (2 / 3) * (Real.log P) ^ (3 / 2 : ℝ))
          = moserBesselF (statGaussianParam P) /
              (2 / 3 * ((Real.log P) ^ (3 / 2 : ℝ) * (Real.log P) ^ (3 / 2 : ℝ))) := by
        field_simp [hrpow_ne, hsqrt_ne]
      _ = moserBesselF (statGaussianParam P) / (2 / 3 * (Real.log P) ^ 3) := by rw [hrpow_mul]
  have hconst :
      Real.sqrt (3 / Real.pi) * (2 / 3) * (1 / (2 * Real.sqrt 2)) =
        1 / Real.sqrt (6 * Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hs1 : Real.sqrt (3 / Real.pi) ^ 2 = 3 / Real.pi := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs3 : Real.sqrt (6 * Real.pi) ^ 2 = 6 * Real.pi := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, div_pow, one_pow, hs1, hs2, hs3]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hmul := h1.mul tendsto_log_sqrt_div_two_pi_rpow_three_halves
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
  have h1_lt : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hP1 : 1 < Real.sqrt (T / (2 * Real.pi)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by positivity)]
    linarith
  have hlogP_ne : (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.log_pos hP1) _).ne'
  have hlogT_ne : (Real.log T) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.log_pos (h1_lt.trans hT)) _).ne'
  rw [← hconst]
  field_simp [hlogP_ne, hlogT_ne, (Real.sqrt_pos.mpr (by positivity : 0 < 3 / Real.pi)).ne',
    (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- **Main Corollary (uniform form, Eq. (3.9) and Corollary)**:
`⟨L(t, U)⟩|_S ~ (6 * π)^(-1 / 2) * U * (log T)^(3 / 2)` as `T → ∞`, uniformly for
`U ∈ (0, √T]`. -/
theorem tendsto_statArcLength_div_uniform :
    ∀ ε > 0, ∀ᶠ T in atTop, ∀ U ∈ Set.Ioc 0 (Real.sqrt T),
      |statArcLength T U /
          (1 / Real.sqrt (6 * Real.pi) * U * (Real.log T) ^ (3 / 2 : ℝ)) - 1| < ε := by
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp tendsto_statAsympExpIntegrand_div) ε hε] with T hT U hU
  have hU0 : U ≠ 0 := hU.1.ne'
  have hratio :
      statArcLength T U / (1 / Real.sqrt (6 * Real.pi) * U * (Real.log T) ^ (3 / 2 : ℝ)) =
        statAsympExpIntegrand (Real.sqrt (T / (2 * Real.pi))) /
          (1 / Real.sqrt (6 * Real.pi) * (Real.log T) ^ (3 / 2 : ℝ)) := by
    rw [statArcLength_eq_mul]
    field_simp [hU0]
  rw [hratio]
  simpa [Real.dist_eq] using hT

/-- **Main Corollary (fixed-`U` limit)**: for every `U > 0`,
`statArcLength T U / ((6 * π)^(-1 / 2) * U * (log T)^(3 / 2)) → 1` as `T → ∞`. -/
theorem tendsto_statArcLength_div {U : ℝ} (hU : 0 < U) :
    Tendsto
      (fun T : ℝ ↦
        statArcLength T U /
          (1 / Real.sqrt (6 * Real.pi) * U * (Real.log T) ^ (3 / 2 : ℝ)))
      atTop (𝓝 1) := by
  refine tendsto_statAsympExpIntegrand_div.congr' ?_
  filter_upwards with T
  rw [statArcLength_eq_mul]
  field_simp [hU.ne']

end Papers.arxiv_1506_02395

end
