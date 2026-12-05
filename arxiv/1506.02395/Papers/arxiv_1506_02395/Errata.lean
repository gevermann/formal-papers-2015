module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Moser, "On statistical arc length of the Riemann Z(t)-curve", arXiv:1506.02395v1,
https://arxiv.org/abs/1506.02395v1 (first published in Acta Math. Univ. Comen. 54-55 (1988),
147-163). Original paper copyright (c) 2015 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1506_02395.AsymptoticLength
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.OrderDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Statement Discrepancies, Counterexamples, and Repaired Identities for Statistical Arc Length

Formalization under standard Lean axioms of concrete counterexamples and repaired formulations
for the statement discrepancies in `main.tex` (`arXiv:1506.02395v1`, Sections 2, 3, and 5):

1. **Unnormalized Gaussian density in Section 3**:
   - The printed expression `w_∞(Φ₁) = (1 / 2) (log P)^{-3/2} exp(-β Φ₁^2)` omits the Gaussian
     normalization factor `√(3 / π)`. For every `P > 1`, its integral over `ℝ` equals
     `√(π / 3) > 1` rather than `1`, so it is not a probability density, fails the reduction to
     `F(β)` in Section 5, and shifts the main asymptotic constant from `(6 π)^{-1/2}` to
     `(3 √2)⁻¹`.
   - Restoring `√(3 / π)` recovers `statGaussianDensity` with unit total mass.
2. **Unscaled integration error term in Section 2**:
   - Smooth witnesses `errataZ1`, `errataR1`, and `errataZDeriv` satisfy all pointwise assumptions
     used in Section 2 (`|Z₁| ≤ T^{1/6} (log T)^2`, `|R₁| ≤ T^{-1/4} log T`, and
     `|√(1 + (Z')^2) - √(1 + Z₁^2)| ≤ T^{-1/12} (log T)^3` for `T ≥ e`), yet their integral
     difference on `[T, T + √T]` grows at least like `(2 / 7) T^{1/4} log T` and therefore fails
     `O(T^{-1/12} (log T)^3)`.
   - Restoring the interval-length factor `U` yields the valid bound `U * B` (and `O(U |R₁|)` via
     the `1`-Lipschitz property of `x ↦ √(1 + x^2)`).
3. **Modified Bessel `K_0(z)` series and digamma growth in Section 5**:
   - The printed series for `K_0(z)` carries a `+` sign on `I_0(z) log(z / 2)`, denominator `2^m`
     instead of `2^{2m}`, and starts at `m = 1` (omitting `ψ(1) = -γ`). At `z = 1 / 2`, this
     expression is strictly negative whereas `K_0(1 / 2) > 0`.
   - Moreover, `ψ(m + 1) = H_m - γ` tends to `+∞` and fails `ψ(m + 1) = O(1)`, instead satisfying
     `ψ(m + 1) - log(m + 1) = O((m + 1)⁻¹)`.
   - Restoring the minus sign, `2^{2m}` denominator, and `m = 0` term in `repairedBesselK0Series`
     yields the exact identity `Real.besselK 0 z = repairedBesselK0Series z` for all `0 < z`.

## Main declarations

* `printedGaussianDensity`, `printedGaussianDensity_def`, `printedGaussianDensity_neg`,
  `printedGaussianDensity_eq_mul_statGaussianDensity`,
  `statGaussianDensity_eq_mul_printedGaussianDensity`, `integrable_printedGaussianDensity`,
  `integral_printedGaussianDensity_eq`, `one_lt_integral_printedGaussianDensity`,
  `integral_printedGaussianDensity_ne_one`,
  `integrable_sqrt_one_add_sq_mul_printedGaussianDensity`,
  `integral_sqrt_one_add_sq_mul_printedGaussianDensity_eq`, `printedAsympExpIntegrand_ne_five_one`,
  `tendsto_printedAsympExpIntegrand_div`: unnormalized printed Gaussian density, total mass
  `√(π / 3) ≠ 1`, refutation of the Section 5 reduction, shifted asymptotic constant `(3 √2)⁻¹`,
  and normalization repair.
* `errataZ1`, `errataZ1_def`, `contDiff_errataZ1`, `errataR1`, `errataR1_def`, `contDiff_errataR1`,
  `errataZDeriv`, `errataZDeriv_def`, `contDiff_errataZDeriv`, `abs_errataZ1_le`,
  `abs_errataR1_le`, `abs_errataZDeriv_sq_sub_le`, `abs_sqrt_errataZDeriv_sub_le`,
  `two_sevenths_mul_le_integral_errata`, `not_isBigO_integral_errata_unscaled`,
  `abs_integral_sqrt_one_add_sq_sub_le`, `abs_integral_sqrt_one_add_sq_sub_le_of_add`,
  `isBigO_integral_errata_scaled`: smooth Section 2 counterexample refuting the unscaled
  `O(T^{-1/12} (log T)^3)` integral remainder and repaired `U`-scaled bounds.
* `printedBesselK0Series`, `printedBesselK0Series_def`, `summable_printedBesselK0Series_term`,
  `printedBesselK0Series_one_half_neg`, `printedBesselK0Series_one_half_ne_besselK`,
  `digamma_nat_add_one_eq_harmonic`, `tendsto_digamma_nat_add_one_atTop`,
  `not_isBigO_digamma_nat_add_one`, `isBigO_digamma_nat_add_one_sub_log`, `repairedBesselK0Series`,
  `repairedBesselK0Series_def`, `summable_repairedBesselK0Series_term`,
  `besselK_zero_eq_repairedBesselK0Series`: refutation of the printed `K_0(z)` series at
  `z = 1 / 2` and of `ψ(m + 1) = O(1)`, harmonic/logarithmic digamma asymptotics, and the repaired
  `K_0(z)` power-series identity on `(0, ∞)`.

## Source correspondence

* `main.tex` (`arXiv:1506.02395v1`):
  - Section 2, lines 334–370, Eq. `(2.1)`–`(2.2)`: `errataZ1`, `errataR1`, `errataZDeriv`,
    `abs_errataZ1_le`, `abs_errataR1_le`, `abs_errataZDeriv_sq_sub_le`,
    `abs_sqrt_errataZDeriv_sub_le`, `two_sevenths_mul_le_integral_errata`,
    `not_isBigO_integral_errata_unscaled`, `abs_integral_sqrt_one_add_sq_sub_le`,
    `abs_integral_sqrt_one_add_sq_sub_le_of_add`, `isBigO_integral_errata_scaled`.
  - Section 3, line 415, Eq. `(3.2)`, and Section 5, line 561, Eq. `(5.1)`:
    `printedGaussianDensity`, `integrable_printedGaussianDensity`,
    `integral_printedGaussianDensity_eq`, `integral_printedGaussianDensity_ne_one`,
    `printedAsympExpIntegrand_ne_five_one`, `tendsto_printedAsympExpIntegrand_div`,
    `statGaussianDensity_eq_mul_printedGaussianDensity`.
  - Section 5, line 589 (`K_0(z)` series) and line 608 (`ψ(m + 1) = O(1)`):
    `printedBesselK0Series`, `printedBesselK0Series_one_half_neg`,
    `printedBesselK0Series_one_half_ne_besselK`, `digamma_nat_add_one_eq_harmonic`,
    `not_isBigO_digamma_nat_add_one`, `isBigO_digamma_nat_add_one_sub_log`,
    `repairedBesselK0Series`, `besselK_zero_eq_repairedBesselK0Series`.

## Formalization notes

* Line 415 (Eq. `(3.2)`): omits the factor `√(3 / π)` in `w_∞(Φ₁)`, giving total mass `√(π / 3)`
  instead of `1` (`integral_printedGaussianDensity_eq`, `integral_printedGaussianDensity_ne_one`)
  and contradicting Eq. `(5.1)` (`printedAsympExpIntegrand_ne_five_one`).
* Lines 359–366 (Lemma 1, Eq. `(2.1)`): integrates a pointwise `O(T^{-1/12} (log T)^3)` error over
  `[T, T + U]` without multiplying by the interval length `U` (`not_isBigO_integral_errata_unscaled`
  at `U = √T`; repaired in `abs_integral_sqrt_one_add_sq_sub_le` and
  `isBigO_integral_errata_scaled`).
* Lines 589 and 608: prints `K_0(z)` with `+I_0(z) ln(z / 2)`, denominator `2^m` in place of
  `2^{2m}`, and `m ≥ 1` omitting `m = 0` (`printedBesselK0Series_one_half_neg`,
  `printedBesselK0Series_one_half_ne_besselK`; repaired in
  `besselK_zero_eq_repairedBesselK0Series`), and states `ψ(m + 1) = O(1)` despite logarithmic
  divergence (`not_isBigO_digamma_nat_add_one`, `isBigO_digamma_nat_add_one_sub_log`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_1506_02395

/-! ### Discrepancy 1: Missing `√(3 / π)` normalization factor in the printed Gaussian density -/

/-- The unnormalized Gaussian expression
`w_∞^printed(P, x) = (1 / 2) / (log P)^(3 / 2) * exp (-statGaussianParam P * x^2)` printed
without the `√(3 / π)` factor. -/
def printedGaussianDensity (P x : ℝ) : ℝ :=
  (1 / 2) / (Real.log P) ^ (3 / 2 : ℝ) * Real.exp (-statGaussianParam P * x ^ 2)

/-- Definitional unfolding lemma for `printedGaussianDensity`. -/
theorem printedGaussianDensity_def (P x : ℝ) :
    printedGaussianDensity P x =
      (1 / 2) / (Real.log P) ^ (3 / 2 : ℝ) * Real.exp (-statGaussianParam P * x ^ 2) := by rfl

/-- Evenness of `printedGaussianDensity P` under reflection `x ↦ -x`. -/
@[simp, grind =]
theorem printedGaussianDensity_neg (P x : ℝ) :
    printedGaussianDensity P (-x) = printedGaussianDensity P x := by
  simp only [printedGaussianDensity_def, neg_sq]

private lemma sqrt_pi_div_three_mul_sqrt_three_div_pi :
    Real.sqrt (Real.pi / 3) * Real.sqrt (3 / Real.pi) = 1 := by
  rw [← Real.sqrt_mul (by positivity),
    show Real.pi / 3 * (3 / Real.pi) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]

private lemma one_lt_sqrt_pi_div_three : 1 < Real.sqrt (Real.pi / 3) := by
  rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by norm_num)]
  linarith [Real.pi_gt_three]

/-- Exact scalar relation `printedGaussianDensity P x = √(π / 3) * statGaussianDensity P x` for
all `P, x : ℝ`. -/
theorem printedGaussianDensity_eq_mul_statGaussianDensity (P x : ℝ) :
    printedGaussianDensity P x = Real.sqrt (Real.pi / 3) * statGaussianDensity P x := by
  rw [printedGaussianDensity_def, statGaussianDensity_def]
  linear_combination
    -(1 / 2) / (Real.log P) ^ (3 / 2 : ℝ) * Real.exp (-statGaussianParam P * x ^ 2) *
      sqrt_pi_div_three_mul_sqrt_three_div_pi

/-- Normalization repair: multiplying `printedGaussianDensity` by `√(3 / π)` recovers the genuine
probability density `statGaussianDensity`. -/
theorem statGaussianDensity_eq_mul_printedGaussianDensity (P x : ℝ) :
    statGaussianDensity P x = Real.sqrt (3 / Real.pi) * printedGaussianDensity P x := by
  rw [printedGaussianDensity_def, statGaussianDensity_def]
  ring

/-- Integrability of `printedGaussianDensity P` over `ℝ` for every `P : ℝ`. -/
theorem integrable_printedGaussianDensity (P : ℝ) :
    Integrable (printedGaussianDensity P) := by
  have heq : printedGaussianDensity P =
      fun x ↦ Real.sqrt (Real.pi / 3) * statGaussianDensity P x :=
    funext (printedGaussianDensity_eq_mul_statGaussianDensity P)
  rw [heq]
  exact (integrable_statGaussianDensity P).const_mul (Real.sqrt (Real.pi / 3))

/-- Total integral of `printedGaussianDensity P` over `ℝ` equals `√(π / 3)` for `1 < P`. -/
theorem integral_printedGaussianDensity_eq {P : ℝ} (hP : 1 < P) :
    ∫ x : ℝ, printedGaussianDensity P x = Real.sqrt (Real.pi / 3) := by
  simp_rw [printedGaussianDensity_eq_mul_statGaussianDensity]
  rw [integral_const_mul, integral_statGaussianDensity_eq_one hP, mul_one]

/-- Strict excess over unit mass: `1 < ∫ x, printedGaussianDensity P x` for `1 < P`. -/
theorem one_lt_integral_printedGaussianDensity {P : ℝ} (hP : 1 < P) :
    1 < ∫ x : ℝ, printedGaussianDensity P x := by
  rw [integral_printedGaussianDensity_eq hP]
  exact one_lt_sqrt_pi_div_three

/-- Refutation of unit normalization: `∫ x, printedGaussianDensity P x ≠ 1` for `1 < P`, so
`printedGaussianDensity P` is not a probability density on `ℝ`. -/
theorem integral_printedGaussianDensity_ne_one {P : ℝ} (hP : 1 < P) :
    ∫ x : ℝ, printedGaussianDensity P x ≠ 1 :=
  (one_lt_integral_printedGaussianDensity hP).ne'

/-- Integrability of `x ↦ √(1 + x^2) * printedGaussianDensity P x` on `ℝ` for every `P : ℝ`. -/
theorem integrable_sqrt_one_add_sq_mul_printedGaussianDensity (P : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * printedGaussianDensity P x) := by
  have heq :
      (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * printedGaussianDensity P x) =
        fun x : ℝ ↦
          Real.sqrt (Real.pi / 3) * (Real.sqrt (1 + x ^ 2) * statGaussianDensity P x) := by
    ext x
    rw [printedGaussianDensity_eq_mul_statGaussianDensity]
    ring
  rw [heq]
  exact (integrable_sqrt_one_add_sq_mul_statGaussianDensity P).const_mul _

private lemma integral_sqrt_mul_printedGaussianDensity_eq_mul (P : ℝ) :
    (∫ x : ℝ, Real.sqrt (1 + x ^ 2) * printedGaussianDensity P x) =
      Real.sqrt (Real.pi / 3) * statAsympExpIntegrand P := by
  rw [statAsympExpIntegrand_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [printedGaussianDensity_eq_mul_statGaussianDensity]
  ring

/-- Exact evaluation of the unnormalized asymptotic expectation in terms of `moserBesselF`:
the `√(3 / π)` prefactor is absent for every `P : ℝ`. -/
theorem integral_sqrt_one_add_sq_mul_printedGaussianDensity_eq (P : ℝ) :
    (∫ x : ℝ, Real.sqrt (1 + x ^ 2) * printedGaussianDensity P x) =
      1 / (Real.log P) ^ (3 / 2 : ℝ) * moserBesselF (statGaussianParam P) := by
  rw [integral_sqrt_mul_printedGaussianDensity_eq_mul, statAsympExpIntegrand_eq_moserBesselF P]
  linear_combination
    1 / (Real.log P) ^ (3 / 2 : ℝ) * moserBesselF (statGaussianParam P) *
      sqrt_pi_div_three_mul_sqrt_three_div_pi

/-- Under `printedGaussianDensity`, for `1 < P`, the integral of
`√(1 + x^2) * printedGaussianDensity P x` differs from the normalized reduction
`√(3 / π) / (log P)^(3 / 2) * moserBesselF (statGaussianParam P)` by the factor `√(π / 3) > 1`. -/
theorem printedAsympExpIntegrand_ne_five_one {P : ℝ} (hP : 1 < P) :
    (∫ x : ℝ, Real.sqrt (1 + x ^ 2) * printedGaussianDensity P x) ≠
      Real.sqrt (3 / Real.pi) / (Real.log P) ^ (3 / 2 : ℝ) *
        moserBesselF (statGaussianParam P) := by
  rw [integral_sqrt_mul_printedGaussianDensity_eq_mul, ← statAsympExpIntegrand_eq_moserBesselF P]
  exact (lt_mul_of_one_lt_left (statAsympExpIntegrand_pos hP) one_lt_sqrt_pi_div_three).ne'

/-- Using `printedGaussianDensity` shifts the asymptotic leading constant as `T → ∞` (with
`P = √(T / (2 * π))`) from `(6 * π)^(-1 / 2)` to `(3 * √2)⁻¹`. -/
theorem tendsto_printedAsympExpIntegrand_div :
    Tendsto
      (fun T : ℝ ↦
        (∫ x : ℝ,
            Real.sqrt (1 + x ^ 2) * printedGaussianDensity (Real.sqrt (T / (2 * Real.pi))) x) /
          (1 / (3 * Real.sqrt 2) * (Real.log T) ^ (3 / 2 : ℝ)))
      atTop (𝓝 1) := by
  have hconst :
      Real.sqrt (Real.pi / 3) * (1 / Real.sqrt (6 * Real.pi)) = 1 / (3 * Real.sqrt 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, div_pow, mul_pow, one_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
    field_simp [Real.pi_ne_zero]
    norm_num
  refine tendsto_statAsympExpIntegrand_div.congr' ?_
  filter_upwards with T
  have hsqrt_ne : Real.sqrt (Real.pi / 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_sqrt_mul_printedGaussianDensity_eq_mul, ← hconst, mul_assoc,
    mul_div_mul_left _ _ hsqrt_ne]

/-! ### Discrepancy 2: Missing interval-length factor `U` in the Section 2 integration step -/

/-- Smooth main-term witness `Z₁(T, t) = T^(1 / 6)` satisfying `|Z₁(T, t)| ≤ T^(1 / 6) * (log T)^2`
for `T ≥ e`. -/
def errataZ1 (T _ : ℝ) : ℝ :=
  T ^ (1 / 6 : ℝ)

/-- Definitional unfolding lemma for `errataZ1`. -/
theorem errataZ1_def (T t : ℝ) : errataZ1 T t = T ^ (1 / 6 : ℝ) := by rfl

/-- Smoothness (`C^∞`) of `t ↦ errataZ1 T t` on `ℝ`. -/
theorem contDiff_errataZ1 (T : ℝ) : ContDiff ℝ ⊤ (errataZ1 T) :=
  contDiff_const

/-- Smooth remainder witness `R₁(T, t) = T^(-1 / 4) * log T` satisfying
`|R₁(T, t)| ≤ T^(-1 / 4) * log T` for `T ≥ 1`. -/
def errataR1 (T _ : ℝ) : ℝ :=
  T ^ (-(1 / 4 : ℝ)) * Real.log T

/-- Definitional unfolding lemma for `errataR1`. -/
theorem errataR1_def (T t : ℝ) : errataR1 T t = T ^ (-(1 / 4 : ℝ)) * Real.log T := by rfl

/-- Smoothness (`C^∞`) of `t ↦ errataR1 T t` on `ℝ`. -/
theorem contDiff_errataR1 (T : ℝ) : ContDiff ℝ ⊤ (errataR1 T) :=
  contDiff_const

/-- Combined derivative witness `Z'(T, t) = errataZ1 T t + errataR1 T t`. -/
def errataZDeriv (T t : ℝ) : ℝ :=
  errataZ1 T t + errataR1 T t

/-- Definitional unfolding lemma for `errataZDeriv`. -/
theorem errataZDeriv_def (T t : ℝ) : errataZDeriv T t = errataZ1 T t + errataR1 T t := by rfl

/-- Smoothness (`C^∞`) of `t ↦ errataZDeriv T t` on `ℝ`. -/
theorem contDiff_errataZDeriv (T : ℝ) : ContDiff ℝ ⊤ (errataZDeriv T) :=
  (contDiff_errataZ1 T).add (contDiff_errataR1 T)

/-- Pointwise main-term bound `|errataZ1 T t| ≤ T^(1 / 6) * (log T)^2` for `e ≤ T`. -/
theorem abs_errataZ1_le {T : ℝ} (hT : Real.exp 1 ≤ T) (t : ℝ) :
    |errataZ1 T t| ≤ T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hsq : 1 ≤ (Real.log T) ^ 2 := one_le_pow₀ hlog
  rw [errataZ1_def, abs_of_pos (Real.rpow_pos_of_pos hT_pos _)]
  exact le_mul_of_one_le_right (Real.rpow_nonneg hT_pos.le _) hsq

/-- Pointwise remainder bound `|errataR1 T t| ≤ T^(-1 / 4) * log T` for `1 ≤ T`. -/
theorem abs_errataR1_le {T : ℝ} (hT : 1 ≤ T) (t : ℝ) :
    |errataR1 T t| ≤ T ^ (-(1 / 4 : ℝ)) * Real.log T := by
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
  rw [errataR1_def, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) hlog)]

/-- Pointwise square-difference bound
`|errataZDeriv T t ^ 2 - errataZ1 T t ^ 2| ≤ 3 * (T^(-1 / 12) * (log T)^3)` for `e ≤ T`. -/
theorem abs_errataZDeriv_sq_sub_le {T : ℝ} (hT : Real.exp 1 ≤ T) (t : ℝ) :
    |errataZDeriv T t ^ 2 - errataZ1 T t ^ 2| ≤
      3 * (T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3) := by
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hT1 : 1 ≤ T := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hT
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hexp1 : T ^ (1 / 6 : ℝ) * T ^ (-(1 / 4 : ℝ)) = T ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hT_pos]; norm_num
  have hexp2 : (T ^ (-(1 / 4 : ℝ))) ^ 2 = T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; norm_num
  have hrpow_le : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 12 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hlog1 : Real.log T ≤ (Real.log T) ^ 3 := by nlinarith [sq_nonneg (Real.log T - 1)]
  have hlog2 : (Real.log T) ^ 2 ≤ (Real.log T) ^ 3 := by nlinarith
  have hexpand :
      errataZDeriv T t ^ 2 - errataZ1 T t ^ 2 =
        2 * (T ^ (-(1 / 12 : ℝ)) * Real.log T) + T ^ (-(1 / 2 : ℝ)) * (Real.log T) ^ 2 := by
    rw [errataZDeriv_def, errataZ1_def, errataR1_def]
    linear_combination 2 * Real.log T * hexp1 + (Real.log T) ^ 2 * hexp2
  have hnn1 : 0 ≤ T ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg hT_pos.le _
  have hnn2 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT_pos.le _
  rw [hexpand, abs_of_nonneg (by positivity)]
  have hb1 : T ^ (-(1 / 12 : ℝ)) * Real.log T ≤ T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 :=
    mul_le_mul_of_nonneg_left hlog1 hnn1
  have hb2 : T ^ (-(1 / 2 : ℝ)) * (Real.log T) ^ 2 ≤ T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 :=
    mul_le_mul hrpow_le hlog2 (by positivity) hnn1
  linarith

private lemma abs_sqrt_one_add_sq_sub_le (x y : ℝ) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| := by
  have hprod : 1 + x * y ≤ Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
    rcases le_or_gt (1 + x * y) 0 with hnp | hp
    · exact hnp.trans (by positivity)
    · rw [← Real.sqrt_mul (by positivity), Real.le_sqrt hp.le (by positivity)]
      nlinarith [sq_nonneg (x - y)]
  refine (sq_le_sq.mp ?_)
  have hsx : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsy : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Pointwise arc-length integrand error bound
`|√(1 + errataZDeriv T t ^ 2) - √(1 + errataZ1 T t ^ 2)| ≤ T^(-1 / 12) * (log T)^3` for `e ≤ T`. -/
theorem abs_sqrt_errataZDeriv_sub_le {T : ℝ} (hT : Real.exp 1 ≤ T) (t : ℝ) :
    |Real.sqrt (1 + errataZDeriv T t ^ 2) - Real.sqrt (1 + errataZ1 T t ^ 2)| ≤
      T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hT1 : 1 ≤ T := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hT
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hlip :
      |Real.sqrt (1 + errataZDeriv T t ^ 2) - Real.sqrt (1 + errataZ1 T t ^ 2)| ≤
        |errataR1 T t| := by
    simpa [errataZDeriv_def] using abs_sqrt_one_add_sq_sub_le (errataZDeriv T t) (errataZ1 T t)
  have hrpow : T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-(1 / 12 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hlog3 : Real.log T ≤ (Real.log T) ^ 3 := by nlinarith [sq_nonneg (Real.log T - 1)]
  exact (hlip.trans (abs_errataR1_le hT1 t)).trans
    (mul_le_mul hrpow hlog3 (by linarith) (Real.rpow_nonneg hT_pos.le _))

/-- Quantitative lower bound on `[T, T + √T]`: for `1 ≤ T`, the integrated square-root difference
of `errataZDeriv` and `errataZ1` is at least `(2 / 7) * T^(1 / 4) * log T`. -/
theorem two_sevenths_mul_le_integral_errata {T : ℝ} (hT : 1 ≤ T) :
    2 / 7 * (T ^ (1 / 4 : ℝ) * Real.log T) ≤
      ∫ t in T..(T + Real.sqrt T),
        (Real.sqrt (1 + errataZDeriv T t ^ 2) - Real.sqrt (1 + errataZ1 T t ^ 2)) := by
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  let a : ℝ := T ^ (1 / 6 : ℝ)
  let r : ℝ := T ^ (-(1 / 4 : ℝ)) * Real.log T
  have ha1 : 1 ≤ a := Real.one_le_rpow hT (by norm_num)
  have hr_nn : 0 ≤ r := mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.log_nonneg hT)
  have hr_le_3a : r ≤ 3 * a := by
    have hlog_pow : Real.log (T ^ (5 / 12 : ℝ)) ≤ T ^ (5 / 12 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos _)).trans (by linarith)
    rw [Real.log_rpow hT_pos] at hlog_pow
    have hlog_le : Real.log T ≤ 3 * T ^ (5 / 12 : ℝ) := by
      linarith [Real.rpow_nonneg hT_pos.le (5 / 12 : ℝ)]
    have hexp : T ^ (-(1 / 4 : ℝ)) * T ^ (5 / 12 : ℝ) = a := by
      dsimp only [a]; rw [← Real.rpow_add hT_pos]; norm_num
    calc
      r = T ^ (-(1 / 4 : ℝ)) * Real.log T := rfl
      _ ≤ T ^ (-(1 / 4 : ℝ)) * (3 * T ^ (5 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hT_pos.le _)
      _ = 3 * a := by linear_combination 3 * hexp
  have hsa : Real.sqrt (1 + a ^ 2) ≤ 2 * a :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hsar : Real.sqrt (1 + (a + r) ^ 2) ≤ 5 * a :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hdiff_nn : 0 ≤ Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
  have hprod_id :
      (Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2)) *
          (Real.sqrt (1 + (a + r) ^ 2) + Real.sqrt (1 + a ^ 2)) =
        2 * a * r + r ^ 2 := by
    have hs1 : Real.sqrt (1 + (a + r) ^ 2) ^ 2 = 1 + (a + r) ^ 2 := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hpt : 2 / 7 * r ≤ Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2) := by
    have hsum_le : Real.sqrt (1 + (a + r) ^ 2) + Real.sqrt (1 + a ^ 2) ≤ 7 * a := by linarith
    have hmul :
        2 * a * r ≤ (Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2)) * (7 * a) := by
      calc
        2 * a * r ≤ 2 * a * r + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
        _ = (Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2)) *
              (Real.sqrt (1 + (a + r) ^ 2) + Real.sqrt (1 + a ^ 2)) := hprod_id.symm
        _ ≤ (Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2)) * (7 * a) :=
          mul_le_mul_of_nonneg_left hsum_le hdiff_nn
    nlinarith
  have hint_eq :
      ∫ t in T..(T + Real.sqrt T),
          (Real.sqrt (1 + errataZDeriv T t ^ 2) - Real.sqrt (1 + errataZ1 T t ^ 2)) =
        Real.sqrt T * (Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2)) := by
    simp only [errataZDeriv_def, errataZ1_def, errataR1_def, a, r,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  have hsqrt_r : Real.sqrt T * r = T ^ (1 / 4 : ℝ) * Real.log T := by
    dsimp only [r]; rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hT_pos]; norm_num
  rw [hint_eq]
  calc
    2 / 7 * (T ^ (1 / 4 : ℝ) * Real.log T) = Real.sqrt T * (2 / 7 * r) := by
      linear_combination -(2 / 7) * hsqrt_r
    _ ≤ Real.sqrt T * (Real.sqrt (1 + (a + r) ^ 2) - Real.sqrt (1 + a ^ 2)) :=
      mul_le_mul_of_nonneg_left hpt (Real.sqrt_nonneg T)

/-- Counterexample to unscaled interval integration: although `errataZ1`, `errataR1`, and
`errataZDeriv` satisfy the pointwise bounds `|errataZ1 T t| ≤ T^(1 / 6) * (log T)^2`,
`|errataR1 T t| ≤ T^(-1 / 4) * log T`, and
`|√(1 + errataZDeriv T t ^ 2) - √(1 + errataZ1 T t ^ 2)| ≤ T^(-1 / 12) * (log T)^3` for `e ≤ T`,
the integrated difference over `[T, T + √T]` is not `O(T^(-1 / 12) * (log T)^3)` as `T → ∞`. -/
theorem not_isBigO_integral_errata_unscaled :
    ¬ ((fun T : ℝ ↦
        ∫ t in T..(T + Real.sqrt T),
          (Real.sqrt (1 + errataZDeriv T t ^ 2) - Real.sqrt (1 + errataZ1 T t ^ 2)))
      =O[atTop] (fun T : ℝ ↦ T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3)) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  rw [eventually_atTop] at hC
  obtain ⟨T₀, hT₀⟩ := hC
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let T : ℝ := max (max T₀ (Real.exp 1)) ((504 * C' + 1) ^ 6)
  have hTT₀ : T₀ ≤ T := (le_max_left T₀ (Real.exp 1)).trans (le_max_left _ _)
  have hTe : Real.exp 1 ≤ T := (le_max_right T₀ (Real.exp 1)).trans (le_max_left _ _)
  have hT_big : (504 * C' + 1) ^ 6 ≤ T := le_max_right _ _
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hTe
  have hT1 : 1 ≤ T := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hTe
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hTe
  have hlow := two_sevenths_mul_le_integral_errata hT1
  have hup := hT₀ T hTT₀
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by positivity) hlow),
    abs_of_pos (by positivity : 0 < T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3)] at hup
  have hup' :
      2 / 7 * (T ^ (1 / 4 : ℝ) * Real.log T) ≤
        C' * (T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3) :=
    (hlow.trans hup).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have hmul_pow : T ^ (1 / 12 : ℝ) * T ^ (1 / 4 : ℝ) = T ^ (1 / 6 : ℝ) * T ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    norm_num
  have hmul_cancel : T ^ (1 / 12 : ℝ) * T ^ (-(1 / 12 : ℝ)) = 1 := by
    rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero]
  have hscaled :
      2 / 7 * (T ^ (1 / 6 : ℝ) * T ^ (1 / 6 : ℝ) * Real.log T) ≤ C' * (Real.log T) ^ 3 := by
    calc
      2 / 7 * (T ^ (1 / 6 : ℝ) * T ^ (1 / 6 : ℝ) * Real.log T)
          = T ^ (1 / 12 : ℝ) * (2 / 7 * (T ^ (1 / 4 : ℝ) * Real.log T)) := by
        linear_combination -(2 / 7) * Real.log T * hmul_pow
      _ ≤ T ^ (1 / 12 : ℝ) * (C' * (T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3)) :=
        mul_le_mul_of_nonneg_left hup' (Real.rpow_nonneg hT_pos.le (1 / 12 : ℝ))
      _ = C' * (Real.log T) ^ 3 := by
        linear_combination C' * (Real.log T) ^ 3 * hmul_cancel
  have hdiv_log : 2 / 7 * (T ^ (1 / 6 : ℝ) * T ^ (1 / 6 : ℝ)) ≤ C' * (Real.log T) ^ 2 := by
    nlinarith [Real.rpow_pos_of_pos hT_pos (1 / 6 : ℝ)]
  have hlog_bd : Real.log T ≤ 12 * T ^ (1 / 12 : ℝ) := by
    have h1 : Real.log (T ^ (1 / 12 : ℝ)) ≤ T ^ (1 / 12 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos _)).trans (by linarith)
    rw [Real.log_rpow hT_pos] at h1; linarith
  have hlog_sq : (Real.log T) ^ 2 ≤ 144 * T ^ (1 / 6 : ℝ) := by
    have hsq12 : (T ^ (1 / 12 : ℝ)) ^ 2 = T ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; norm_num
    have hsq_le : (Real.log T) ^ 2 ≤ (12 * T ^ (1 / 12 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog_bd 2
    nlinarith
  have ht6_le : T ^ (1 / 6 : ℝ) ≤ 504 * C' := by
    have ht6_pos : 0 < T ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hT_pos _
    nlinarith
  have ht6_ge : 504 * C' + 1 ≤ T ^ (1 / 6 : ℝ) := by
    have hbase : 0 ≤ 504 * C' + 1 := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hT_big (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rwa [← Real.rpow_natCast (504 * C' + 1) 6, ← Real.rpow_mul hbase,
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  linarith

/-- Repaired interval-length integration bound: if `zDeriv` and `z1` are continuous on
`[T, T + U]` (`0 ≤ U`) and satisfy `|√(1 + zDeriv t ^ 2) - √(1 + z1 t ^ 2)| ≤ B` on `[T, T + U]`,
then the arc-length integral remainder is bounded by `U * B`. -/
theorem abs_integral_sqrt_one_add_sq_sub_le {zDeriv z1 : ℝ → ℝ} {T U B : ℝ}
    (hU : 0 ≤ U) (hzDeriv : ContinuousOn zDeriv (Icc T (T + U)))
    (hz1 : ContinuousOn z1 (Icc T (T + U)))
    (hB : ∀ t ∈ Icc T (T + U), |Real.sqrt (1 + zDeriv t ^ 2) - Real.sqrt (1 + z1 t ^ 2)| ≤ B) :
    |(∫ t in T..(T + U), Real.sqrt (1 + zDeriv t ^ 2)) -
        ∫ t in T..(T + U), Real.sqrt (1 + z1 t ^ 2)| ≤ U * B := by
  have hTU : T ≤ T + U := by linarith
  have hc1 : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 + zDeriv t ^ 2)) (Icc T (T + U)) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hzDeriv.pow 2))
  have hc2 : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 + z1 t ^ 2)) (Icc T (T + U)) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hz1.pow 2))
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (1 + zDeriv t ^ 2)) volume T (T + U) :=
    hc1.intervalIntegrable_of_Icc hTU
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (1 + z1 t ^ 2)) volume T (T + U) :=
    hc2.intervalIntegrable_of_Icc hTU
  rw [← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + U) (C := B)
    fun t ht ↦ by
      rw [uIoc_of_le hTU] at ht
      rw [Real.norm_eq_abs]
      exact hB t (Ioc_subset_Icc_self ht)
  rw [show |(T + U) - T| = U by rw [add_sub_cancel_left, abs_of_nonneg hU]] at hnorm
  linarith

/-- Sharpened `1`-Lipschitz arc-length integration bound: for `zDeriv = z1 + r1` on `[T, T + U]`
with `0 ≤ U` and `|r1 t| ≤ B`, the arc-length integral remainder is bounded directly by `U * B`,
independent of the size of `z1`. -/
theorem abs_integral_sqrt_one_add_sq_sub_le_of_add {z1 r1 : ℝ → ℝ} {T U B : ℝ}
    (hU : 0 ≤ U) (hz1 : ContinuousOn z1 (Icc T (T + U)))
    (hr1 : ContinuousOn r1 (Icc T (T + U)))
    (hB : ∀ t ∈ Icc T (T + U), |r1 t| ≤ B) :
    |(∫ t in T..(T + U), Real.sqrt (1 + (z1 t + r1 t) ^ 2)) -
        ∫ t in T..(T + U), Real.sqrt (1 + z1 t ^ 2)| ≤ U * B :=
  abs_integral_sqrt_one_add_sq_sub_le hU (hz1.add hr1) hz1 fun t ht ↦ by
    have h1 : |Real.sqrt (1 + (z1 t + r1 t) ^ 2) - Real.sqrt (1 + z1 t ^ 2)| ≤ |r1 t| := by
      simpa using abs_sqrt_one_add_sq_sub_le (z1 t + r1 t) (z1 t)
    exact h1.trans (hB t ht)

/-- With the missing interval-length factor `√T` restored, the integrated square-root difference of
`errataZDeriv` and `errataZ1` over `[T, T + √T]` satisfies
`=O[atTop] (fun T ↦ √T * (T^(-1 / 12) * (log T)^3))`. -/
theorem isBigO_integral_errata_scaled :
    (fun T : ℝ ↦
        ∫ t in T..(T + Real.sqrt T),
          (Real.sqrt (1 + errataZDeriv T t ^ 2) - Real.sqrt (1 + errataZ1 T t ^ 2)))
      =O[atTop] (fun T : ℝ ↦ Real.sqrt T * (T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hU : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hbd := abs_integral_sqrt_one_add_sq_sub_le (T := T) hU
    (contDiff_errataZDeriv T).continuous.continuousOn
    (contDiff_errataZ1 T).continuous.continuousOn
    fun t _ ↦ abs_sqrt_errataZDeriv_sub_le hT t
  have hi1 :
      IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (1 + errataZDeriv T t ^ 2))
        volume T (T + Real.sqrt T) :=
    (Real.continuous_sqrt.comp
      (continuous_const.add ((contDiff_errataZDeriv T).continuous.pow 2))).intervalIntegrable _ _
  have hi2 :
      IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (1 + errataZ1 T t ^ 2))
        volume T (T + Real.sqrt T) :=
    (Real.continuous_sqrt.comp
      (continuous_const.add ((contDiff_errataZ1 T).continuous.pow 2))).intervalIntegrable _ _
  have hrhs_nn : 0 ≤ Real.sqrt T * (T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3) := by positivity
  rw [intervalIntegral.integral_sub hi1 hi2, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg hrhs_nn]
  exact hbd

/-! ### Discrepancy 3: Printed `K_0(z)` series, `ψ(m + 1)` divergence, and repaired `K_0` series -/

/-- The printed `K_0(z)` series expression
`I_0(z) * log (z / 2) + ∑' m, if m = 0 then 0 else z^(2 m) / (2^m * (m!)^2) * ψ(m + 1)`. -/
def printedBesselK0Series (z : ℝ) : ℝ :=
  Real.besselI 0 z * Real.log (z / 2) +
    ∑' m : ℕ,
      if m = 0 then 0
      else z ^ (2 * m) / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) * Real.digamma (m + 1)

/-- Definitional unfolding lemma for `printedBesselK0Series`. -/
theorem printedBesselK0Series_def (z : ℝ) :
    printedBesselK0Series z =
      Real.besselI 0 z * Real.log (z / 2) +
        ∑' m : ℕ,
          if m = 0 then 0
          else z ^ (2 * m) / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) *
            Real.digamma (m + 1) := by rfl

private lemma digamma_nat_add_one_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.digamma ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact (Real.log_nonneg hm_one).trans (Real.digamma_le_log_le hm_pos).2

private lemma digamma_nat_add_one_le (m : ℕ) :
    Real.digamma ((m : ℝ) + 1) ≤ m := by
  have h1 : Real.digamma ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) :=
    (Real.digamma_le_log_le (by positivity)).1
  have h2 : Real.log ((m : ℝ) + 1) ≤ m :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  exact h1.trans h2

private lemma natCast_le_factorial_sq (m : ℕ) : (m : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h2 : (m : ℝ) ≤ m.factorial := by exact_mod_cast Nat.self_le_factorial m
  nlinarith

/-- Summability of the summands in `printedBesselK0Series z` for every `z : ℝ`. -/
theorem summable_printedBesselK0Series_term (z : ℝ) :
    Summable fun m : ℕ ↦
      if m = 0 then (0 : ℝ)
      else z ^ (2 * m) / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) * Real.digamma (m + 1) := by
  refine (Real.summable_pow_div_factorial (z ^ 2)).of_norm_bounded fun m ↦ ?_
  split_ifs with hm
  · subst hm
    simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hdig_nn : 0 ≤ Real.digamma ((m : ℝ) + 1) := digamma_nat_add_one_nonneg hm1
    have hdig_le : Real.digamma ((m : ℝ) + 1) ≤ m.factorial :=
      (digamma_nat_add_one_le m).trans (by exact_mod_cast Nat.self_le_factorial m)
    have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [Real.norm_eq_abs, pow_mul, abs_of_nonneg (by positivity)]
    have hden : (m.factorial : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) :=
      le_mul_of_one_le_left hfac_pos.le h2pow
    calc
      (z ^ 2) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) * Real.digamma ((m : ℝ) + 1)
          ≤ (z ^ 2) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) * m.factorial :=
        mul_le_mul_of_nonneg_left hdig_le (by positivity)
      _ = (z ^ 2) ^ m / ((2 : ℝ) ^ m * m.factorial) := by
        field_simp [hfac_pos.ne']
      _ ≤ (z ^ 2) ^ m / m.factorial :=
        div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg z) m) hfac_pos hden

/-- At `z = 1 / 2`, `printedBesselK0Series (1 / 2) < 0`. -/
theorem printedBesselK0Series_one_half_neg : printedBesselK0Series (1 / 2) < 0 := by
  have hexp_half_neg : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hexp_prod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, Real.exp_zero]
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_one_lt : Real.exp 1 < 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_quarter : Real.log ((1 / 2 : ℝ) / 2) < -1 := by
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    have hprod1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, show (1 : ℝ) + (-1) = 0 by norm_num, Real.exp_zero]
    nlinarith [Real.exp_pos (-1 : ℝ)]
  have hfirst : Real.besselI 0 (1 / 2) * Real.log ((1 / 2 : ℝ) / 2) < -1 := by
    nlinarith [Real.one_le_besselI_zero_left (1 / 2)]
  let b : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (1 / 8 : ℝ) ^ m
  have hb_hasSum : HasSum b (1 / 7 : ℝ) := by
    have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
    refine ((hgeom.sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))).congr_fun fun m ↦ ?_).trans_eq (by norm_num)
    dsimp only [b]; rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [hm]]
  have hterm_le : ∀ m : ℕ,
      (if m = 0 then (0 : ℝ)
        else (1 / 2 : ℝ) ^ (2 * m) / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) *
          Real.digamma (m + 1)) ≤ b m := fun m ↦ by
    dsimp only [b]; split_ifs
    · exact le_rfl
    · have hfac_sq_pos : (0 : ℝ) < (m.factorial : ℝ) ^ 2 := by
        have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
        positivity
      have hdig_div : Real.digamma ((m : ℝ) + 1) / (m.factorial : ℝ) ^ 2 ≤ 1 :=
        (div_le_one hfac_sq_pos).mpr ((digamma_nat_add_one_le m).trans (natCast_le_factorial_sq m))
      have hpow_eq : (1 / 2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ m = (1 / 8 : ℝ) ^ m := by
        rw [pow_mul, div_eq_mul_inv, ← inv_pow, ← mul_pow]; norm_num
      calc
        (1 / 2 : ℝ) ^ (2 * m) / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) *
            Real.digamma ((m : ℝ) + 1)
            = ((1 / 2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ m) *
                (Real.digamma ((m : ℝ) + 1) / (m.factorial : ℝ) ^ 2) := by ring
        _ ≤ (1 / 8 : ℝ) ^ m * 1 := by
          rw [hpow_eq]; exact mul_le_mul_of_nonneg_left hdig_div (by positivity)
        _ = (1 / 8 : ℝ) ^ m := mul_one _
  have htsum_le :
      (∑' m : ℕ,
          if m = 0 then (0 : ℝ)
          else (1 / 2 : ℝ) ^ (2 * m) / ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) *
            Real.digamma (m + 1)) ≤ 1 / 7 := by
    rw [← hb_hasSum.tsum_eq]
    exact (summable_printedBesselK0Series_term (1 / 2)).tsum_le_tsum hterm_le hb_hasSum.summable
  rw [printedBesselK0Series_def]; linarith

/-- Refutation of the printed `K_0(z)` series at `z = 1 / 2`: `printedBesselK0Series (1 / 2) < 0`
whereas `0 < Real.besselK 0 (1 / 2)`. -/
theorem printedBesselK0Series_one_half_ne_besselK :
    printedBesselK0Series (1 / 2) ≠ Real.besselK 0 (1 / 2) :=
  (printedBesselK0Series_one_half_neg.trans (Real.besselK_pos 0 (by norm_num))).ne

/-- Exact evaluation of `Real.digamma` at positive integers in terms of harmonic numbers and the
Euler–Mascheroni constant: `ψ(m + 1) = harmonic m - γ`. -/
theorem digamma_nat_add_one_eq_harmonic (m : ℕ) :
    Real.digamma ((m : ℝ) + 1) = (harmonic m : ℝ) - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal]
  push_cast
  exact Complex.digamma_nat_add_one m

/-- Logarithmic divergence `Real.digamma (m + 1) → +∞` as `m → ∞`. -/
theorem tendsto_digamma_nat_add_one_atTop :
    Tendsto (fun m : ℕ ↦ Real.digamma ((m : ℝ) + 1)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by positivity
  exact (Real.digamma_le_log_le hm_pos).2

/-- Refutation of the boundedness claim `ψ(m + 1) = O(1)` as `m → ∞`. -/
theorem not_isBigO_digamma_nat_add_one :
    ¬ ((fun m : ℕ ↦ Real.digamma ((m : ℝ) + 1)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hgt := tendsto_digamma_nat_add_one_atTop.eventually (eventually_gt_atTop (max C 0))
  obtain ⟨m, hm_bd, hm_gt⟩ := (hC.and hgt).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
    abs_of_pos ((le_max_right C 0).trans_lt hm_gt)] at hm_bd
  linarith [le_max_left C 0]

/-- Repaired asymptotic for `Real.digamma` at positive integers:
`ψ(m + 1) - log (m + 1) = O((m + 1)⁻¹)` as `m → ∞`. -/
theorem isBigO_digamma_nat_add_one_sub_log :
    (fun m : ℕ ↦ Real.digamma ((m : ℝ) + 1) - Real.log ((m : ℝ) + 1)) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards with m
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (inv_pos.mpr hm1), ← one_div]
  exact Real.abs_digamma_sub_log_le hm1

/-- Repaired power-series representation of `K_0(z)`:
`-I_0(z) * log (z / 2) + ∑' m, (z / 2)^(2 m) / (m!)^2 * ψ(m + 1)`. -/
def repairedBesselK0Series (z : ℝ) : ℝ :=
  -Real.besselI 0 z * Real.log (z / 2) +
    ∑' m : ℕ, (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 * Real.digamma (m + 1)

/-- Definitional unfolding lemma for `repairedBesselK0Series`. -/
theorem repairedBesselK0Series_def (z : ℝ) :
    repairedBesselK0Series z =
      -Real.besselI 0 z * Real.log (z / 2) +
        ∑' m : ℕ, (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 * Real.digamma (m + 1) := by rfl

/-- Summability of the summands in `repairedBesselK0Series z` for every `z : ℝ`. -/
theorem summable_repairedBesselK0Series_term (z : ℝ) :
    Summable fun m : ℕ ↦ (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 * Real.digamma (m + 1) := by
  let C : ℝ := max |Real.digamma 1| 1
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ((Real.summable_pow_div_factorial ((z / 2) ^ 2)).mul_left C).of_norm_bounded fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one, one_mul,
      mul_one, Nat.cast_zero, zero_add, Real.norm_eq_abs]
    exact le_max_left |Real.digamma 1| 1
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hdig_nn : 0 ≤ Real.digamma ((m : ℝ) + 1) := digamma_nat_add_one_nonneg hm1
    have hdig_le : Real.digamma ((m : ℝ) + 1) ≤ m.factorial :=
      (digamma_nat_add_one_le m).trans (by exact_mod_cast Nat.self_le_factorial m)
    have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [Real.norm_eq_abs, pow_mul, abs_of_nonneg (by positivity)]
    calc
      ((z / 2) ^ 2) ^ m / (m.factorial : ℝ) ^ 2 * Real.digamma ((m : ℝ) + 1)
          ≤ ((z / 2) ^ 2) ^ m / (m.factorial : ℝ) ^ 2 * m.factorial :=
        mul_le_mul_of_nonneg_left hdig_le (by positivity)
      _ = ((z / 2) ^ 2) ^ m / m.factorial := by field_simp [hfac_pos.ne']
      _ ≤ C * (((z / 2) ^ 2) ^ m / m.factorial) :=
        le_mul_of_one_le_left (by positivity) hC1

private lemma exp_neg_abs_digamma_one_le_gamma {w : ℝ} (hw : 0 < w) :
    Real.exp (-|Real.digamma 1|) ≤ Real.Gamma w := by
  have hp1 : ∀ k : ℕ, (1 : ℝ) ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp2 : ∀ k : ℕ, (2 : ℝ) ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf1 : (Real.log ∘ Real.Gamma) 1 = 0 := by simp [Real.Gamma_one]
  have hf2 : (Real.log ∘ Real.Gamma) 2 = 0 := by simp
  suffices hlog : -|Real.digamma 1| ≤ Real.log (Real.Gamma w) by
    calc
      Real.exp (-|Real.digamma 1|) ≤ Real.exp (Real.log (Real.Gamma w)) :=
        Real.exp_le_exp.mpr hlog
      _ = Real.Gamma w := Real.exp_log (Real.Gamma_pos_of_pos hw)
  rcases lt_trichotomy w 1 with hw1 | rfl | hw1
  · have hsl := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (mem_Ioi.mpr hw)
      (mem_Ioi.mpr zero_lt_one) hw1 (Real.hasDerivAt_log_Gamma hp1)
    rw [slope_def_field, hf1, zero_sub, Function.comp_apply, div_le_iff₀ (by linarith)] at hsl
    nlinarith [le_abs_self (Real.digamma 1), abs_nonneg (Real.digamma 1)]
  · rw [Real.Gamma_one, Real.log_one]; exact neg_nonpos.mpr (abs_nonneg _)
  · rcases le_or_gt w 2 with hw2 | hw2
    · have hsl := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (mem_Ioi.mpr zero_lt_one)
        (mem_Ioi.mpr hw) hw1 (Real.hasDerivAt_log_Gamma hp1)
      rw [slope_def_field, hf1, sub_zero, Function.comp_apply, le_div_iff₀ (by linarith)] at hsl
      nlinarith [neg_abs_le (Real.digamma 1), abs_nonneg (Real.digamma 1)]
    · have hsl := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (mem_Ioi.mpr zero_lt_two)
        (mem_Ioi.mpr hw) hw2 (Real.hasDerivAt_log_Gamma hp2)
      have hd2 : 0 ≤ Real.digamma 2 := by
        simpa [Real.log_one, one_add_one_eq_two] using (Real.digamma_le_log_le zero_lt_one).2
      rw [slope_def_field, hf2, sub_zero, Function.comp_apply, le_div_iff₀ (by linarith)] at hsl
      nlinarith [abs_nonneg (Real.digamma 1)]

private lemma hasDerivAt_gamma_pos {w : ℝ} (hw : 0 < w) :
    HasDerivAt Real.Gamma (Real.Gamma w * Real.digamma w) w := by
  have hp : ∀ k : ℕ, w ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hev : (fun u : ℝ ↦ Real.exp ((Real.log ∘ Real.Gamma) u)) =ᶠ[𝓝 w] Real.Gamma := by
    filter_upwards [Ioi_mem_nhds hw] with u hu
    exact Real.exp_log (Real.Gamma_pos_of_pos hu)
  exact ((Real.hasDerivAt_log_Gamma hp).exp.congr_of_eventuallyEq hev.symm).congr_deriv
    (by rw [Function.comp_apply, Real.exp_log (Real.Gamma_pos_of_pos hw)])

private lemma norm_besselIOrderTermDeriv_le {z : ℝ} (hz : 0 < z) (m : ℕ)
    {ν : ℝ} (hν : ν ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ‖(z / 2) ^ (2 * (m : ℝ) + ν) / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
        (Real.log (z / 2) - Real.digamma ((m : ℝ) + ν + 1))‖ ≤
      (Real.exp |Real.log (z / 2)| * Real.exp |Real.digamma 1| * (|Real.log (z / 2)| + 3)) *
        (5 * (2 * (z / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
  have hz2 : 0 < z / 2 := half_pos hz
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hw_half : 1 / 2 < (m : ℝ) + ν + 1 := by linarith [hν.1]
  have hw_pos : 0 < (m : ℝ) + ν + 1 := by linarith
  have hpow_split : (z / 2) ^ (2 * (m : ℝ) + ν) = ((z / 2) ^ 2) ^ m * (z / 2) ^ ν := by
    rw [Real.rpow_add hz2, show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
  have hrpow_bd : (z / 2) ^ ν ≤ Real.exp |Real.log (z / 2)| := by
    rw [Real.rpow_def_of_pos hz2]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    nlinarith [abs_lt.mpr ⟨show -1 < ν by linarith [hν.1], show ν < 1 by linarith [hν.2]⟩,
      abs_nonneg (Real.log (z / 2))]
  have hgam_inv : (Real.Gamma ((m : ℝ) + ν + 1))⁻¹ ≤ Real.exp |Real.digamma 1| := by
    have h1 := exp_neg_abs_digamma_one_le_gamma hw_pos
    rw [Real.exp_neg] at h1; exact inv_le_of_inv_le₀ (Real.exp_pos _) h1
  have hlog_w : |Real.log ((m : ℝ) + ν + 1)| ≤ (m : ℝ) + 1 := by
    refine abs_le.mpr ⟨?_, (Real.log_le_sub_one_of_pos hw_pos).trans (by linarith [hν.2])⟩
    have hmono := Real.log_le_log (by norm_num) hw_half.le
    rw [one_div, Real.log_inv] at hmono; linarith [Real.log_two_lt_d9]
  have hdig_bd : |Real.digamma ((m : ℝ) + ν + 1)| ≤ (m : ℝ) + 3 := by
    have herr := Real.abs_digamma_sub_log_le hw_pos
    have hinv : 1 / ((m : ℝ) + ν + 1) ≤ 2 := (div_le_iff₀ hw_pos).mpr (by linarith)
    have htri := abs_add_le
      (Real.digamma ((m : ℝ) + ν + 1) - Real.log ((m : ℝ) + ν + 1))
      (Real.log ((m : ℝ) + ν + 1))
    rw [sub_add_cancel] at htri; linarith
  have hdiff_bd :
      |Real.log (z / 2) - Real.digamma ((m : ℝ) + ν + 1)| ≤
        (|Real.log (z / 2)| + 3) * ((m : ℝ) + 1) := by
    have htri := abs_sub (Real.log (z / 2)) (Real.digamma ((m : ℝ) + ν + 1))
    nlinarith [abs_nonneg (Real.log (z / 2))]
  have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hgam_pos := Real.Gamma_pos_of_pos hw_pos
  have hg_le :
      (z / 2) ^ (2 * (m : ℝ) + ν) / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) ≤
        (((z / 2) ^ 2) ^ m / (m.factorial : ℝ)) *
          (Real.exp |Real.log (z / 2)| * Real.exp |Real.digamma 1|) := by
    rw [hpow_split, div_mul_eq_div_div, div_eq_mul_inv (_ / _),
      show ((z / 2) ^ 2) ^ m * (z / 2) ^ ν / (m.factorial : ℝ) *
          (Real.Gamma ((m : ℝ) + ν + 1))⁻¹ =
        (((z / 2) ^ 2) ^ m / (m.factorial : ℝ)) *
          ((z / 2) ^ ν * (Real.Gamma ((m : ℝ) + ν + 1))⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul hrpow_bd hgam_inv (inv_nonneg.mpr hgam_pos.le) (Real.exp_pos _).le
  have hm_pow : (m : ℝ) + 1 ≤ 5 * (2 : ℝ) ^ m := by
    have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self.le
    have h1_2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (z / 2) ^ (2 * (m : ℝ) + ν) / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
        |Real.log (z / 2) - Real.digamma ((m : ℝ) + ν + 1)|
        ≤ ((((z / 2) ^ 2) ^ m / (m.factorial : ℝ)) *
            (Real.exp |Real.log (z / 2)| * Real.exp |Real.digamma 1|)) *
            ((|Real.log (z / 2)| + 3) * ((m : ℝ) + 1)) :=
      mul_le_mul hg_le hdiff_bd (abs_nonneg _) (by positivity)
    _ ≤ ((((z / 2) ^ 2) ^ m / (m.factorial : ℝ)) *
            (Real.exp |Real.log (z / 2)| * Real.exp |Real.digamma 1|)) *
            ((|Real.log (z / 2)| + 3) * (5 * (2 : ℝ) ^ m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm_pow (by positivity)) (by positivity)
    _ = (Real.exp |Real.log (z / 2)| * Real.exp |Real.digamma 1| * (|Real.log (z / 2)| + 3)) *
          (5 * (2 * (z / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
      rw [mul_pow]; ring

private lemma hasDerivAt_besselI_order_zero {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun ν : ℝ ↦ Real.besselI ν z) (-repairedBesselK0Series z) 0 := by
  have hz2 : 0 < z / 2 := half_pos hz
  let g : ℕ → ℝ → ℝ := fun m ν ↦
    (z / 2) ^ (2 * (m : ℝ) + ν) / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))
  let g' : ℕ → ℝ → ℝ := fun m ν ↦
    g m ν * (Real.log (z / 2) - Real.digamma ((m : ℝ) + ν + 1))
  let C : ℝ :=
    Real.exp |Real.log (z / 2)| * Real.exp |Real.digamma 1| * (|Real.log (z / 2)| + 3)
  let u : ℕ → ℝ := fun m ↦ C * (5 * (2 * (z / 2) ^ 2) ^ m / (m.factorial : ℝ))
  have hu : Summable u :=
    (((Real.summable_pow_div_factorial (2 * (z / 2) ^ 2)).mul_left 5).congr
      fun _ ↦ by ring).mul_left C
  have hg_deriv : ∀ m : ℕ, ∀ ν ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (g m) (g' m ν) ν := by
    intro m ν hν
    have hw : 0 < (m : ℝ) + ν + 1 := by linarith [hν.1, Nat.cast_nonneg (α := ℝ) m]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    have hgam_ne : Real.Gamma ((m : ℝ) + ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos hw).ne'
    have hnum : HasDerivAt (fun μ : ℝ ↦ (z / 2) ^ (2 * (m : ℝ) + μ))
        ((z / 2) ^ (2 * (m : ℝ) + ν) * Real.log (z / 2)) ν := by
      refine (((hasDerivAt_id' ν).const_add (2 * (m : ℝ))).const_rpow hz2).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun μ : ℝ ↦ (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + μ + 1))
        ((m.factorial : ℝ) *
          (Real.Gamma ((m : ℝ) + ν + 1) * Real.digamma ((m : ℝ) + ν + 1))) ν := by
      have hshift : HasDerivAt (fun μ : ℝ ↦ (m : ℝ) + μ + 1) 1 ν :=
        ((hasDerivAt_id' ν).const_add (m : ℝ)).add_const (1 : ℝ)
      refine (((hasDerivAt_gamma_pos hw).comp ν hshift).const_mul (m.factorial : ℝ)).congr_deriv ?_
      ring
    refine (hnum.div hden (mul_ne_zero hfac_ne hgam_ne)).congr_deriv ?_
    dsimp only [g', g]
    field_simp [hfac_ne, hgam_ne]
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hg0_sum : Summable (fun m : ℕ ↦ g m 0) := (Real.hasSum_besselI 0 z).summable
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-1 / 2 : ℝ) (1 / 2)).isPreconnected hg_deriv
    (fun m _ hν ↦ norm_besselIOrderTermDeriv_le hz m hν) h0_mem hg0_sum h0_mem
  have htsum_eq : (fun ν : ℝ ↦ ∑' m : ℕ, g m ν) = fun ν : ℝ ↦ Real.besselI ν z :=
    funext fun ν ↦ (Real.hasSum_besselI ν z).tsum_eq
  rw [htsum_eq] at htsum_deriv
  refine htsum_deriv.congr_deriv ?_
  have hg0_term : ∀ m : ℕ, g m 0 = (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 := fun m ↦ by
    dsimp only [g]
    rw [add_zero, add_zero, show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.Gamma_nat_eq_factorial, sq]
  have hg'0_eq :
      (fun m : ℕ ↦ g' m 0) =
        fun m : ℕ ↦
          (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 * Real.log (z / 2) -
            (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 * Real.digamma (m + 1) := by
    ext m; dsimp only [g']; rw [hg0_term m, add_zero]; ring
  have hs1 : Summable fun m : ℕ ↦ (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 * Real.log (z / 2) :=
    (hg0_sum.mul_right (Real.log (z / 2))).congr fun m ↦ by rw [hg0_term m]
  have hI0_tsum : ∑' m : ℕ, (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 = Real.besselI 0 z := by
    rw [← (Real.hasSum_besselI 0 z).tsum_eq]
    exact tsum_congr fun m ↦ (hg0_term m).symm
  rw [hg'0_eq, hs1.tsum_sub (summable_repairedBesselK0Series_term z), tsum_mul_right,
    hI0_tsum, repairedBesselK0Series_def]
  ring

/-- **Repaired power-series identity for `K_0(z)`**: for every `0 < z`,
`Real.besselK 0 z = -Real.besselI 0 z * Real.log (z / 2) + ∑' m, (z / 2)^(2 m) / (m!)^2 * ψ(m + 1)`.
-/
theorem besselK_zero_eq_repairedBesselK0Series {z : ℝ} (hz : 0 < z) :
    Real.besselK 0 z = repairedBesselK0Series z := by
  have hsin : HasDerivAt (fun ν : ℝ ↦ 2 * Real.sin (Real.pi * ν)) (2 * Real.pi) 0 := by
    refine (((Real.hasDerivAt_sin (Real.pi * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi)).const_mul 2).congr_deriv ?_
    rw [mul_zero, Real.cos_zero]; ring
  have hlhs :
      HasDerivAt (fun ν : ℝ ↦ 2 * Real.sin (Real.pi * ν) * Real.besselK ν z)
        (2 * Real.pi * Real.besselK 0 z) 0 := by
    refine (hsin.mul (Real.hasDerivAt_besselK_order 0 hz)).congr_deriv ?_
    rw [mul_zero, Real.sin_zero, mul_zero, zero_mul, add_zero]
  have hdI := hasDerivAt_besselI_order_zero hz
  have hdI0 : HasDerivAt (fun ν : ℝ ↦ Real.besselI ν z) (-repairedBesselK0Series z) (-(0 : ℝ)) :=
    by simpa only [neg_zero] using hdI
  have hdI_neg : HasDerivAt (fun ν : ℝ ↦ Real.besselI (-ν) z) (repairedBesselK0Series z) 0 := by
    refine (HasDerivAt.comp (h₂ := fun ν : ℝ ↦ Real.besselI ν z) (h := fun ν : ℝ ↦ -ν)
      (0 : ℝ) hdI0 (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
    ring
  have hrhs :
      HasDerivAt (fun ν : ℝ ↦ Real.pi * (Real.besselI (-ν) z - Real.besselI ν z))
        (2 * Real.pi * repairedBesselK0Series z) 0 := by
    refine ((hdI_neg.sub hdI).const_mul Real.pi).congr_deriv ?_
    ring
  have hcongr :
      (fun ν : ℝ ↦ 2 * Real.sin (Real.pi * ν) * Real.besselK ν z) =
        fun ν : ℝ ↦ Real.pi * (Real.besselI (-ν) z - Real.besselI ν z) :=
    funext fun ν ↦ Real.two_mul_sin_pi_mul_besselK ν hz
  rw [hcongr] at hlhs
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hlhs.unique hrhs)

end Papers.arxiv_1506_02395

end
