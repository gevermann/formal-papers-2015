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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability in the Overdamped Regime (`α > 2ω`) and Critical Boundary Case

This module formalizes the uniform stability theory in the overdamped sector `α > 2ω > 0`
(together with the critically damped boundary case `α = 2ω` for uniform initial spacing and
velocities) for the deterministic one-way road traffic system.

## Main declarations

- `Papers.arxiv_1512_08185.lemma_f_t_max`, `Papers.arxiv_1512_08185.lemma_f_t_max_abs`:
  repaired upper bound for two-exponential combinations `a e^{λ_+ t} + b e^{λ_- t} + c`.
- `Papers.arxiv_1512_08185.lemma_mainLemma`, `Papers.arxiv_1512_08185.lemma_mainLemma_sSup`:
  uniform-in-`k` and uniform-in-`t` a priori bound for the auxiliary overdamped chain.
- `Papers.arxiv_1512_08185.th_stability_1`, `Papers.arxiv_1512_08185.th_stability_1_etacond`:
  uniform spacing bounds and collision-freeness near stationary motion.
- `Papers.arxiv_1512_08185.th_stability_2_part1`,
  `Papers.arxiv_1512_08185.th_stability_2_part1_iSup`,
  `Papers.arxiv_1512_08185.th_stability_2_part1_pos`,
  `Papers.arxiv_1512_08185.th_stability_2_part2`:
  velocity deviation contraction, velocity positivity, and collision-free asymptotic stationarity.
- `Papers.arxiv_1512_08185.th_stability_3`, `Papers.arxiv_1512_08185.remark_th3`,
  `Papers.arxiv_1512_08185.corollary_th3`, `Papers.arxiv_1512_08185.remark_general_stab`:
  non-stationary spacing stability, critically damped zero-perturbation stability, and existence
  of stabilizing control parameters `(α, ω, d)` for arbitrary bounded positive initial spacings.

## Source correspondence

Corresponds to Section 2.1 (Theorem 1, Equation (12), Theorem 2, Theorem 3, Remark 2, Corollary 1,
and Remark 3) and Sections 3.1–3.3 (Lemma 1 and Lemma 2) of `arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

- Lemma 2 (`main.tex:660–669`) asserts `|f(t)| ≤ max{c, a + b + c}` for arbitrary real `a`; this
  fails when `a < 0` is large in magnitude because `f(t)` can dip below `-max{c, a + b + c}`. The
  repaired statement `lemma_f_t_max` proves the sound upper bound `f(t) ≤ max c (a + b + c)` for
  `b ≥ 0`, which is what the proof of Lemma 1 actually requires (`lemma_f_t_max_abs` recovers the
  absolute value when `f(t) ≥ 0`, as holds for the majorant of `|x_k(t)|` in Equation (25)).
- Theorem 2 part 1 (`main.tex:309`) writes `v_k(t) = \dot{z}_k(0) > 0`; the typo `\dot{z}_k(0)`
  is repaired to `\dot{z}_k(t)` in `th_stability_2_part1_pos`.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory intervalIntegral Real

/-! ### Elementary exponential and discriminant helpers -/

/-- Upper bound for a two-exponential sum with negative exponents `lamMinus < lamPlus < 0` and
nonnegative fast-decay coefficient `b ≥ 0` on `[0, ∞)`. -/
theorem lemma_f_t_max {a b c lamMinus lamPlus : ℝ}
    (hb : 0 ≤ b) (hlam : lamMinus < lamPlus) (hlamPlus : lamPlus < 0)
    {t : ℝ} (ht : 0 ≤ t) :
    a * exp (lamPlus * t) + b * exp (lamMinus * t) + c ≤ max c (a + b + c) := by
  have hlp_le : exp (lamPlus * t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlamPlus.le ht)
  have hlm_le : exp (lamMinus * t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (lt_trans hlam hlamPlus).le ht)
  rcases le_or_gt 0 a with ha | ha
  · have h1 : a * exp (lamPlus * t) ≤ a := by nlinarith
    have h2 : b * exp (lamMinus * t) ≤ b := by nlinarith
    exact le_trans (by linarith) (le_max_right c (a + b + c))
  · have hfactor : a * exp (lamPlus * t) + b * exp (lamMinus * t) =
        exp (lamPlus * t) * (a + b * exp ((lamMinus - lamPlus) * t)) := by
      have hexp : exp (lamPlus * t) * exp ((lamMinus - lamPlus) * t) = exp (lamMinus * t) := by
        rw [← exp_add]; congr 1; ring
      rw [mul_add, ← mul_assoc, mul_comm (exp (lamPlus * t)) b, mul_assoc, hexp]
      ring
    rw [hfactor]
    rcases le_or_gt (a + b * exp ((lamMinus - lamPlus) * t)) 0 with hsign | hsign
    · have hprod : exp (lamPlus * t) * (a + b * exp ((lamMinus - lamPlus) * t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hsign
      exact le_trans (by linarith) (le_max_left c (a + b + c))
    · have hdiff_le : exp ((lamMinus - lamPlus) * t) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam.le) ht)
      have hinner : a + b * exp ((lamMinus - lamPlus) * t) ≤ a + b := by nlinarith
      have hprod : exp (lamPlus * t) * (a + b * exp ((lamMinus - lamPlus) * t)) ≤ a + b := by
        have hpos_ab : 0 ≤ a + b := by linarith
        calc exp (lamPlus * t) * (a + b * exp ((lamMinus - lamPlus) * t))
            ≤ exp (lamPlus * t) * (a + b) :=
              mul_le_mul_of_nonneg_left hinner (exp_pos _).le
          _ ≤ 1 * (a + b) := mul_le_mul_of_nonneg_right hlp_le hpos_ab
          _ = a + b := one_mul _
      exact le_trans (by linarith) (le_max_right c (a + b + c))

/-- Absolute-value corollary of `lemma_f_t_max` whenever the expression is nonnegative. -/
theorem lemma_f_t_max_abs {a b c lamMinus lamPlus : ℝ}
    (hb : 0 ≤ b) (hlam : lamMinus < lamPlus) (hlamPlus : lamPlus < 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hf_nonneg : 0 ≤ a * exp (lamPlus * t) + b * exp (lamMinus * t) + c) :
    |a * exp (lamPlus * t) + b * exp (lamMinus * t) + c| ≤ max c (a + b + c) := by
  rw [abs_of_nonneg hf_nonneg]
  exact lemma_f_t_max hb hlam hlamPlus ht

/-- Relation `2 γ = √(α^2 - 4 ω^2)` in the overdamped regime. -/
private lemma two_mul_overdampedGamma {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    2 * overdampedGamma α ω = √(α ^ 2 - 4 * ω ^ 2) := by
  have hpos : 0 ≤ 2 * overdampedGamma α ω := by linarith [overdampedGamma_pos hω hα]
  have hsq : (2 * overdampedGamma α ω) ^ 2 = α ^ 2 - 4 * ω ^ 2 := by
    have h := overdampedGamma_sq hω hα
    nlinarith
  rw [← hsq, sqrt_sq hpos]

/-- Factorization `√(α^2 - 4 ω^2) = α √(1 - (2 ω / α)^2)` in the overdamped regime. -/
private lemma sqrt_disc_eq_alpha_mul {α ω : ℝ} (hω : 0 < ω) (hα : 2 * ω < α) :
    √(α ^ 2 - 4 * ω ^ 2) = α * √(1 - (2 * ω / α) ^ 2) := by
  have hα0 : 0 < α := by linarith
  have hrad : 0 ≤ 1 - (2 * ω / α) ^ 2 := by
    have hlt : 2 * ω / α < 1 := (div_lt_one hα0).mpr hα
    have hnn : 0 ≤ 2 * ω / α := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ α * √(1 - (2 * ω / α) ^ 2) := by positivity
  have hsq : (α * √(1 - (2 * ω / α) ^ 2)) ^ 2 = α ^ 2 - 4 * ω ^ 2 := by
    rw [mul_pow, sq_sqrt hrad]
    field_simp [hα0.ne']
    ring
  rw [← hsq, sqrt_sq hrhs_nn]

/-- Exact value of the shifted exponential integral `∫_0^t e^{λ (t - s)} ds`. -/
private lemma integral_exp_sub_shift {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, exp (lam * (t - s)) = (exp (lam * t) - 1) / lam := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ -(1 / lam) * exp (lam * (t - s))) (exp (lam * (t - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun s ↦ lam * (t - s)) (-lam) x := by
      simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul lam
    have h2 := h1.exp.const_mul (-(1 / lam))
    convert h2 using 1
    field_simp [hlam]
  have hint : IntervalIntegrable (fun s ↦ exp (lam * (t - s))) volume 0 t :=
    (continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, exp_zero, sub_zero]
  field_simp [hlam]
  ring

/-- Exact value of the critically damped convolution kernel integral
`∫_0^t ω^2 (t - s) e^{-ω (t - s)} ds`. -/
private lemma integral_critical_kernel (ω t : ℝ) :
    ∫ s in (0 : ℝ)..t, ω ^ 2 * (t - s) * exp (-ω * (t - s)) =
      1 - (1 + ω * t) * exp (-ω * t) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ (1 + ω * (t - s)) * exp (-ω * (t - s)))
        (ω ^ 2 * (t - x) * exp (-ω * (t - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun s ↦ 1 + ω * (t - s)) (-ω) x := by
      simpa using (((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul ω).const_add 1
    have h2 : HasDerivAt (fun s ↦ -ω * (t - s)) ω x := by
      simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-ω)
    convert h1.mul h2.exp using 1
    ring
  have hint : IntervalIntegrable
      (fun s ↦ ω ^ 2 * (t - s) * exp (-ω * (t - s))) volume 0 t :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      (continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, add_zero, exp_zero, mul_one, sub_zero]

/-! ### Uniform overdamped recurrence bound -/

/-- One-step a priori bound for the forced overdamped oscillator
`y'' + α y' + ω^2 y = ω^2 f` on `[0, ∞)`. -/
private lemma overdamped_step_bound {α ω Y A C : ℝ} {f y : ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α)
    (hf_cont : ContinuousOn f (Ici 0)) (hy : IsSecondOrderSol α ω (fun t ↦ ω ^ 2 * f t) y)
    (hY : ∀ t, 0 ≤ t → |f t| ≤ Y) (hA : |y 0| ≤ A) (hC : |derivWithin y (Ici 0) 0| ≤ C) :
    ∀ t, 0 ≤ t → |y t| ≤ max Y ((α * A + 2 * C) / (2 * overdampedGamma α ω)) := by
  set γ := overdampedGamma α ω
  set lp := lambdaPlus α ω
  set lm := lambdaMinus α ω
  have hγ : 0 < γ := overdampedGamma_pos hω hα
  have hγ_lt : γ < α / 2 := overdampedGamma_lt_half_alpha hω hα
  have hlp : lp < 0 := lambdaPlus_lt_zero hω hα
  have hlm_lt : lm < lp := lambdaMinus_lt_lambdaPlus hω hα
  have hlm : lm < 0 := lt_trans hlm_lt hlp
  have hdiff : lp - lm = 2 * γ := lambdaPlus_sub_lambdaMinus α ω
  have hprod : lp * lm = ω ^ 2 := lambdaPlus_mul_lambdaMinus hω hα
  have hY0 : 0 ≤ Y := le_trans (abs_nonneg (f 0)) (hY 0 le_rfl)
  have hA0 : 0 ≤ A := le_trans (abs_nonneg (y 0)) hA
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (derivWithin y (Ici 0) 0)) hC
  have hf_scaled : ContinuousOn (fun s ↦ ω ^ 2 * f s) (Ici 0) :=
    continuousOn_const.mul hf_cont
  set y₀ := y 0
  set v₀ := derivWithin y (Ici 0) 0
  set cp := ((α / 2 + γ) * y₀ + v₀) / (2 * γ)
  set cm := ((-(α / 2) + γ) * y₀ - v₀) / (2 * γ)
  have hcp_le : |cp| ≤ ((α / 2 + γ) * A + C) / (2 * γ) := by
    have hpos : 0 < α / 2 + γ := by linarith
    rw [show |cp| = |(α / 2 + γ) * y₀ + v₀| / (2 * γ) by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * γ)]]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    calc |(α / 2 + γ) * y₀ + v₀|
        ≤ |(α / 2 + γ) * y₀| + |v₀| := abs_add_le _ _
      _ = (α / 2 + γ) * |y₀| + |v₀| := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ (α / 2 + γ) * A + C := by nlinarith
  have hcm_le : |cm| ≤ ((α / 2 - γ) * A + C) / (2 * γ) := by
    have hpos : 0 < α / 2 - γ := by linarith
    rw [show |cm| = |(-(α / 2) + γ) * y₀ - v₀| / (2 * γ) by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * γ)]]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    calc |(-(α / 2) + γ) * y₀ - v₀|
        ≤ |(-(α / 2) + γ) * y₀| + |v₀| := abs_sub _ _
      _ = |-(α / 2 - γ)| * |y₀| + |v₀| := by
          rw [abs_mul, show -(α / 2) + γ = -(α / 2 - γ) by ring]
      _ = (α / 2 - γ) * |y₀| + |v₀| := by rw [abs_neg, abs_of_pos hpos]
      _ ≤ (α / 2 - γ) * A + C := by nlinarith
  intro t ht
  rw [overdampedDuhamel_eq hω hα hf_scaled hy ht, overdampedDuhamel_integral_eq hf_scaled ht]
  have hint_lhs : IntervalIntegrable
      (fun s ↦ |(exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * f s)|) volume 0 t :=
    ((((((continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).sub (continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id)))).continuousOn).mul hf_scaled).abs).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun s ↦ (ω ^ 2 * Y) * (exp (lp * (t - s)) - exp (lm * (t - s)))) volume 0 t :=
    (continuous_const.mul ((continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).sub (continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))))).intervalIntegrable 0 t
  have hint_bound : |∫ s in (0 : ℝ)..t,
      (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * f s)| ≤
      (ω ^ 2 * Y) * ((exp (lp * t) - 1) / lp - (exp (lm * t) - 1) / lm) := by
    have h1 := abs_integral_le_integral_abs (μ := volume) ht (f := fun s ↦
      (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * f s))
    have h2 : ∫ s in (0 : ℝ)..t,
          |(exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * f s)| ≤
        ∫ s in (0 : ℝ)..t, (ω ^ 2 * Y) * (exp (lp * (t - s)) - exp (lm * (t - s))) := by
      refine integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hdiff_nn : 0 ≤ exp (lp * (t - s)) - exp (lm * (t - s)) :=
        sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlm_lt.le hts))
      rw [abs_mul, abs_mul, abs_of_nonneg hdiff_nn, abs_of_nonneg (sq_nonneg ω)]
      have hfs : |f s| ≤ Y := hY s hs.1
      have hmul : ω ^ 2 * |f s| ≤ ω ^ 2 * Y :=
        mul_le_mul_of_nonneg_left hfs (sq_nonneg ω)
      nlinarith
    have heval : ∫ s in (0 : ℝ)..t,
        (ω ^ 2 * Y) * (exp (lp * (t - s)) - exp (lm * (t - s))) =
        (ω ^ 2 * Y) * ((exp (lp * t) - 1) / lp - (exp (lm * t) - 1) / lm) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hip : IntervalIntegrable (fun s ↦ exp (lp * (t - s))) volume 0 t :=
        (continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).intervalIntegrable 0 t
      have him : IntervalIntegrable (fun s ↦ exp (lm * (t - s))) volume 0 t :=
        (continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).intervalIntegrable 0 t
      rw [intervalIntegral.integral_sub hip him,
        integral_exp_sub_shift hlp.ne t, integral_exp_sub_shift hlm.ne t]
    exact le_trans h1 (heval ▸ h2)
  have hker_alg : (1 / (2 * γ)) *
      ((ω ^ 2 * Y) * ((exp (lp * t) - 1) / lp - (exp (lm * t) - 1) / lm)) =
      (Y * lm / (2 * γ)) * exp (lp * t) + (-Y * lp / (2 * γ)) * exp (lm * t) + Y := by
    rw [← hprod]
    field_simp [hγ.ne', hlp.ne, hlm.ne]
    nlinarith [hdiff]
  set a' := ((α / 2 + γ) * A + C + Y * lm) / (2 * γ)
  set b' := ((α / 2 - γ) * A + C - Y * lp) / (2 * γ)
  have hb'_nn : 0 ≤ b' := by
    refine div_nonneg ?_ (by linarith)
    nlinarith [hγ_lt, hA0, hC0, hY0, hlp]
  have hsum : a' + b' + Y = (α * A + 2 * C) / (2 * γ) := by
    dsimp only [a', b']
    field_simp [hγ.ne']
    nlinarith [hdiff]
  have htri : |cp * exp (lp * t) + cm * exp (lm * t) +
      (1 / (2 * γ)) * ∫ s in (0 : ℝ)..t,
        (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * f s)| ≤
      a' * exp (lp * t) + b' * exp (lm * t) + Y := by
    have h1 := abs_add_le (cp * exp (lp * t) + cm * exp (lm * t))
      ((1 / (2 * γ)) * ∫ s in (0 : ℝ)..t,
        (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * f s))
    have h2 := abs_add_le (cp * exp (lp * t)) (cm * exp (lm * t))
    have h3 : |cp * exp (lp * t)| ≤ ((α / 2 + γ) * A + C) / (2 * γ) * exp (lp * t) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right hcp_le (exp_pos _).le
    have h4 : |cm * exp (lm * t)| ≤ ((α / 2 - γ) * A + C) / (2 * γ) * exp (lm * t) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right hcm_le (exp_pos _).le
    have h5 : |(1 / (2 * γ)) * ∫ s in (0 : ℝ)..t,
        (exp (lp * (t - s)) - exp (lm * (t - s))) * (ω ^ 2 * f s)| ≤
        (Y * lm / (2 * γ)) * exp (lp * t) + (-Y * lp / (2 * γ)) * exp (lm * t) + Y := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * γ)), ← hker_alg]
      exact mul_le_mul_of_nonneg_left hint_bound (by positivity)
    have hcomb : ((α / 2 + γ) * A + C) / (2 * γ) * exp (lp * t) +
        ((α / 2 - γ) * A + C) / (2 * γ) * exp (lm * t) +
        ((Y * lm / (2 * γ)) * exp (lp * t) + (-Y * lp / (2 * γ)) * exp (lm * t) + Y) =
        a' * exp (lp * t) + b' * exp (lm * t) + Y := by
      dsimp only [a', b']
      ring
    linarith
  exact le_trans htri (hsum ▸ lemma_f_t_max hb'_nn hlm_lt hlp ht)

/-- Uniform a priori bound on `[0, ∞)` for the auxiliary overdamped chain (`α > 2ω > 0`). -/
theorem lemma_mainLemma {α ω Q A C : ℝ} {x : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α)
    (hx : IsAuxiliarySolution α ω x) (hx₀ : ContinuousOn (x 0) (Ici 0))
    (hQ : ∀ t, 0 ≤ t → |x 0 t| ≤ Q)
    (hA : ∀ k, 1 ≤ k → |x k 0| ≤ A)
    (hC : ∀ k, 1 ≤ k → |derivWithin (x k) (Ici 0) 0| ≤ C) :
    ∀ k t, 0 ≤ t → |x k t| ≤ max Q ((α * A + 2 * C) / √(α ^ 2 - 4 * ω ^ 2)) := by
  rw [← two_mul_overdampedGamma hω hα]
  set B := (α * A + 2 * C) / (2 * overdampedGamma α ω)
  set M := max Q B
  have hx' := isAuxiliarySolution_def.mp hx
  have hcont : ∀ k : ℕ, ContinuousOn (x k) (Ici 0) := fun k ↦ by
    cases k with
    | zero => exact hx₀
    | succ m => exact (hx' (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).continuousOn
  intro k
  induction k with
  | zero =>
    intro t ht
    exact le_trans (hQ t ht) (le_max_left Q B)
  | succ k ih =>
    have hsol := hx' (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.add_sub_cancel] at hsol
    have hstep := overdamped_step_bound hω hα (hcont k) hsol ih
      (hA (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
      (hC (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
    have hmax : max M B = M := max_eq_left (le_max_right Q B)
    intro t ht
    exact hmax ▸ hstep t ht

/-- Supremum-parameterized version of `lemma_mainLemma` when the forcing and initial data ranges
are bounded above. -/
theorem lemma_mainLemma_sSup {α ω : ℝ} {x : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α)
    (hx : IsAuxiliarySolution α ω x) (hx₀ : ContinuousOn (x 0) (Ici 0))
    (hQ_bdd : BddAbove (Set.range fun t : Ici (0 : ℝ) ↦ |x 0 t.1|))
    (hA_bdd : BddAbove (Set.range fun k : { k : ℕ // 1 ≤ k } ↦ |x k.1 0|))
    (hC_bdd : BddAbove
      (Set.range fun k : { k : ℕ // 1 ≤ k } ↦ |derivWithin (x k.1) (Ici 0) 0|)) :
    ∀ k t, 0 ≤ t → |x k t| ≤
      max (sSup (Set.range fun t : Ici (0 : ℝ) ↦ |x 0 t.1|))
        ((α * sSup (Set.range fun k : { k : ℕ // 1 ≤ k } ↦ |x k.1 0|) +
          2 * sSup (Set.range fun k : { k : ℕ // 1 ≤ k } ↦ |derivWithin (x k.1) (Ici 0) 0|)) /
          √(α ^ 2 - 4 * ω ^ 2)) :=
  lemma_mainLemma hω hα hx hx₀
    (fun t ht ↦ le_csSup hQ_bdd ⟨⟨t, ht⟩, rfl⟩)
    (fun k hk ↦ le_csSup hA_bdd ⟨⟨k, hk⟩, rfl⟩)
    (fun k hk ↦ le_csSup hC_bdd ⟨⟨k, hk⟩, rfl⟩)

/-! ### Stability near stationary motion -/

/-- Derivative of the stationary deviation `q_k(t) = z_k(t) - (v t - k a)` at `t = 0`. -/
private lemma derivWithin_deviation_zero {α ω d v : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z) {k : ℕ} (hk : 1 ≤ k) :
    derivWithin (fun t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)) (Ici 0) 0 =
      derivWithin (z k) (Ici 0) 0 - v := by
  have h1 := (isTrafficSolution_def.mp hz k hk 0 le_rfl).1
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ v * t - (k : ℝ) * eqSpacing α ω d v) v (Ici 0) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul v).sub_const
      ((k : ℝ) * eqSpacing α ω d v)).hasDerivWithinAt (s := Ici 0)
    simpa using this
  exact (h1.sub h2).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- Derivative of the spacing deviation `r_k(t) - d = z_{k-1}(t) - z_k(t) - d` at `t = 0`. -/
private lemma derivWithin_spacingDeviation_zero {α ω d : ℝ} {z : ℕ → ℝ → ℝ}
    (hz : IsTrafficSolution α ω d z)
    (hz₀ : HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) 0) (Ici 0) 0)
    {k : ℕ} (hk : 1 ≤ k) :
    derivWithin (fun t ↦ spacing z k t - d) (Ici 0) 0 =
      derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0 := by
  have hprev : HasDerivWithinAt (z (k - 1)) (derivWithin (z (k - 1)) (Ici 0) 0) (Ici 0) 0 := by
    by_cases hk1 : k = 1
    · subst hk1; exact hz₀
    · exact (isTrafficSolution_def.mp hz (k - 1) (by omega) 0 le_rfl).1
  have hcur := (isTrafficSolution_def.mp hz k hk 0 le_rfl).1
  have hfun : (fun t ↦ spacing z k t - d) = fun t ↦ z (k - 1) t - z k t - d := by
    ext t; simp [spacing_apply]
  rw [hfun]
  exact ((hprev.sub hcur).sub_const d).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- Uniform spacing stability and collision-freeness for perturbations of stationary motion in
the overdamped regime `α > 2ω > 0`. -/
theorem th_stability_1 {α ω d v δ θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ContinuousOn (z 0) (Ici 0))
    (hz_init : ∀ k, 1 ≤ k → |z k 0 + (k : ℝ) * eqSpacing α ω d v| ≤ θ * eqSpacing α ω d v)
    (hv_init : ∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - v| ≤ β * v)
    (hlead : ∀ t, 0 ≤ t → |z 0 t - v * t| ≤ δ * eqSpacing α ω d v)
    (heps : 2 * max δ ((θ + 2 * v * β / (α * eqSpacing α ω d v)) /
      √(1 - (2 * ω / α) ^ 2)) < 1) :
    let a := eqSpacing α ω d v
    let ε := 2 * max δ ((θ + 2 * v * β / (α * a)) / √(1 - (2 * ω / α) ^ 2))
    (0 : EReal) < infSpacing z ∧
      (((1 - ε) * a : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ (((1 + ε) * a : ℝ) : EReal) := by
  dsimp only
  set a := eqSpacing α ω d v
  set ε := 2 * max δ ((θ + 2 * v * β / (α * a)) / √(1 - (2 * ω / α) ^ 2))
  have hα0 : 0 < α := by linarith
  have ha : 0 < a := by
    rw [show a = d + α / ω ^ 2 * v from eqSpacing_apply α ω d v]
    have hnonneg : 0 ≤ α / ω ^ 2 * v := by positivity
    linarith
  let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - (v * t - (k : ℝ) * a)
  have hq : IsAuxiliarySolution α ω q := isAuxiliarySolution_deviation hω.ne' hz
  have hq₀ : ContinuousOn (q 0) (Ici 0) := by
    have hfun : q 0 = fun t ↦ z 0 t - v * t := by ext t; simp [q]
    rw [hfun]
    exact hz₀.sub (continuousOn_const.mul continuousOn_id)
  have hqQ : ∀ t, 0 ≤ t → |q 0 t| ≤ δ * a := by
    intro t ht
    simpa [q] using hlead t ht
  have hqA : ∀ k, 1 ≤ k → |q k 0| ≤ θ * a := by
    intro k hk
    have hval : q k 0 = z k 0 + (k : ℝ) * a := by dsimp [q]; ring
    rw [hval]
    exact hz_init k hk
  have hqC : ∀ k, 1 ≤ k → |derivWithin (q k) (Ici 0) 0| ≤ β * v := by
    intro k hk
    rw [derivWithin_deviation_zero hz hk]
    exact hv_init k hk
  have hmain := lemma_mainLemma hω hα hq hq₀ hqQ hqA hqC
  have hbound_eq : max (δ * a) ((α * (θ * a) + 2 * (β * v)) / √(α ^ 2 - 4 * ω ^ 2)) =
      (ε / 2) * a := by
    rw [sqrt_disc_eq_alpha_mul hω hα]
    have hterm : (α * (θ * a) + 2 * (β * v)) / (α * √(1 - (2 * ω / α) ^ 2)) =
        ((θ + 2 * v * β / (α * a)) / √(1 - (2 * ω / α) ^ 2)) * a := by
      field_simp [hα0.ne', ha.ne']
    rw [hterm, ← max_mul_of_nonneg _ _ ha.le]
    dsimp only [ε]
    ring
  have hq_le : ∀ k t, 0 ≤ t → |q k t| ≤ (ε / 2) * a := fun k t ht ↦
    hbound_eq ▸ hmain k t ht
  have hr_bounds : ∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
      (1 - ε) * a ≤ spacing z k t ∧ spacing z k t ≤ (1 + ε) * a := by
    intro k hk t ht
    have hsp : spacing z k t = a + q (k - 1) t - q k t := by
      rw [spacing_apply]
      dsimp only [q]
      rw [Nat.cast_sub hk, Nat.cast_one]
      ring
    have h1 := abs_le.mp (hq_le (k - 1) t ht)
    have h2 := abs_le.mp (hq_le k t ht)
    rw [hsp]
    constructor <;> linarith
  have hpos_lo : (0 : ℝ) < (1 - ε) * a := mul_pos (sub_pos.mpr heps) ha
  exact ⟨lt_infSpacing_of_le hpos_lo (fun k hk t ht ↦ (hr_bounds k hk t ht).1),
    le_infSpacing_iff.mpr (fun k hk t ht ↦ (hr_bounds k hk t ht).1),
    infSpacing_le_supSpacing z,
    supSpacing_le_iff.mpr (fun k hk t ht ↦ (hr_bounds k hk t ht).2)⟩

/-- Collision-freeness sufficient condition for pure initial-position perturbations
(`δ = 0`, `β = 0`) of stationary motion in the overdamped regime. -/
theorem th_stability_1_etacond {α ω d v θ : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz_init : ∀ k, 1 ≤ k → |z k 0 + (k : ℝ) * eqSpacing α ω d v| ≤ θ * eqSpacing α ω d v)
    (hv_init : ∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = v)
    (hθ : θ < (1 / 2) * √(1 - (2 * ω / α) ^ 2)) :
    (0 : EReal) < infSpacing z := by
  have hα0 : 0 < α := by linarith
  have ha : 0 < eqSpacing α ω d v := by
    rw [eqSpacing_apply]
    have hnn : 0 ≤ α / ω ^ 2 * v := by positivity
    linarith
  have hθ0 : 0 ≤ θ := by
    have h1 := le_trans (abs_nonneg _) (hz_init 1 le_rfl)
    exact nonneg_of_mul_nonneg_left h1 ha
  have hrad_pos : 0 < √(1 - (2 * ω / α) ^ 2) := by
    refine sqrt_pos.mpr ?_
    have hlt : 2 * ω / α < 1 := (div_lt_one hα0).mpr hα
    have hnn : 0 ≤ 2 * ω / α := by positivity
    nlinarith
  have hz₀_cont : ContinuousOn (z 0) (Ici 0) :=
    (continuousOn_const.mul continuousOn_id).congr (fun t ht ↦ hz₀ t ht)
  have hlead : ∀ t, 0 ≤ t → |z 0 t - v * t| ≤ 0 * eqSpacing α ω d v := by
    intro t ht
    simp [hz₀ t ht]
  have hv_init' : ∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - v| ≤ 0 * v := by
    intro k hk
    simp [hv_init k hk]
  have heps : 2 * max (0 : ℝ) ((θ + 2 * v * 0 / (α * eqSpacing α ω d v)) /
      √(1 - (2 * ω / α) ^ 2)) < 1 := by
    simp only [mul_zero, zero_div, add_zero]
    rw [max_eq_right (div_nonneg hθ0 hrad_pos.le)]
    have hdiv : θ / √(1 - (2 * ω / α) ^ 2) < 1 / 2 :=
      (div_lt_iff₀ hrad_pos).mpr (by linarith)
    linarith
  exact (th_stability_1 hω hα hd hv hz hz₀_cont hz_init hv_init' hlead heps).1

/-! ### Velocity contraction and collision-free asymptotic stationarity -/

/-- Velocity deviation contraction in the overdamped regime: starting from equilibrium initial
conditions, every following car's velocity deviation from `v` is bounded by any uniform bound
on the leader's velocity deviation. -/
theorem th_stability_2_part1 {α ω d v M : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α)
    (hz : IsTrafficSolution α ω d z)
    (hz₀_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t)
    (hz₀_cont : ContinuousOn (derivWithin (z 0) (Ici 0)) (Ici 0))
    (ha_k : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v ∧ derivWithin (z k) (Ici 0) 0 = v)
    (hM : ∀ t, 0 ≤ t → |derivWithin (z 0) (Ici 0) t - v| ≤ M) :
    ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → |derivWithin (z k) (Ici 0) t - v| ≤ M := by
  let u : ℕ → ℝ → ℝ := fun k t ↦ derivWithin (z k) (Ici 0) t - v
  have hu : IsAuxiliarySolution α ω u := isAuxiliarySolution_velocityDeviation hz hz₀_deriv
  have hu₀ : ContinuousOn (u 0) (Ici 0) := hz₀_cont.sub continuousOn_const
  have huA : ∀ k, 1 ≤ k → |u k 0| ≤ 0 := by
    intro k _
    simp [u, (ha_k k).2]
  have huC : ∀ k, 1 ≤ k → |derivWithin (u k) (Ici 0) 0| ≤ 0 := by
    intro k hk
    have h2 := (isTrafficSolution_def.mp hz k hk 0 le_rfl).2.sub_const v
    have hdu : derivWithin (u k) (Ici 0) 0 =
        ω ^ 2 * (z (k - 1) 0 - z k 0 - d) - α * derivWithin (z k) (Ici 0) 0 :=
      h2.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    rw [hdu, (ha_k (k - 1)).1, (ha_k k).1, (ha_k k).2, Nat.cast_sub hk, Nat.cast_one,
      eqSpacing_apply]
    have hzero : ω ^ 2 * (-(((k : ℝ) - 1) * (d + α / ω ^ 2 * v)) -
        -((k : ℝ) * (d + α / ω ^ 2 * v)) - d) - α * v = 0 := by
      field_simp [hω.ne']
      ring
    have hzero' : ω ^ 2 * (-((k : ℝ) - 1) * (d + α / ω ^ 2 * v) -
        -(k : ℝ) * (d + α / ω ^ 2 * v) - d) - α * v = 0 := by
      linarith
    rw [hzero', abs_zero]
  have hmain := lemma_mainLemma hω hα hu hu₀ hM huA huC
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 le_rfl)
  have hmax : max M ((α * 0 + 2 * 0) / √(α ^ 2 - 4 * ω ^ 2)) = M := by
    simp only [mul_zero, add_zero, zero_div]
    exact max_eq_left hM0
  intro k _ t ht
  exact hmax ▸ hmain k t ht

/-- Extended-real supremum form of velocity deviation contraction in the overdamped regime. -/
theorem th_stability_2_part1_iSup {α ω d v : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α)
    (hz : IsTrafficSolution α ω d z)
    (hz₀_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t)
    (hz₀_cont : ContinuousOn (derivWithin (z 0) (Ici 0)) (Ici 0))
    (ha_k : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v ∧ derivWithin (z k) (Ici 0) 0 = v) :
    ∀ k, 1 ≤ k →
      (⨆ (t : ℝ) (_ : 0 ≤ t), ((|derivWithin (z k) (Ici 0) t - v| : ℝ) : EReal)) ≤
        ⨆ (t : ℝ) (_ : 0 ≤ t), ((|derivWithin (z 0) (Ici 0) t - v| : ℝ) : EReal) := by
  intro k hk
  set S₀ : EReal := ⨆ (t : ℝ) (_ : 0 ≤ t), ((|derivWithin (z 0) (Ici 0) t - v| : ℝ) : EReal)
  cases hS₀ : S₀ with
  | top => exact le_top
  | bot =>
    have hle : ((|derivWithin (z 0) (Ici 0) 0 - v| : ℝ) : EReal) ≤ S₀ :=
      le_iSup_of_le 0 <| le_iSup_of_le le_rfl le_rfl
    rw [hS₀] at hle
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
  | coe M =>
    have hM : ∀ t, 0 ≤ t → |derivWithin (z 0) (Ici 0) t - v| ≤ M := by
      intro t ht
      have hle : ((|derivWithin (z 0) (Ici 0) t - v| : ℝ) : EReal) ≤ S₀ :=
        le_iSup_of_le t <| le_iSup_of_le ht le_rfl
      rw [hS₀, EReal.coe_le_coe_iff] at hle
      exact hle
    have hbound := th_stability_2_part1 hω hα hz hz₀_deriv hz₀_cont ha_k hM k hk
    simp only [iSup_le_iff, EReal.coe_le_coe_iff]
    exact hbound

/-- Positivity of all particle velocities on `[0, ∞)` when the leader's velocity deviation from
`v` is uniformly bounded by `M < v`. -/
theorem th_stability_2_part1_pos {α ω d v M : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α)
    (hz : IsTrafficSolution α ω d z)
    (hz₀_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t)
    (hz₀_cont : ContinuousOn (derivWithin (z 0) (Ici 0)) (Ici 0))
    (ha_k : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v ∧ derivWithin (z k) (Ici 0) 0 = v)
    (hM : ∀ t, 0 ≤ t → |derivWithin (z 0) (Ici 0) t - v| ≤ M) (hMv : M < v) :
    ∀ k t, 0 ≤ t → 0 < derivWithin (z k) (Ici 0) t := by
  intro k t ht
  have habs : |derivWithin (z k) (Ici 0) t - v| ≤ M := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hM t ht
    · exact th_stability_2_part1 hω hα hz hz₀_deriv hz₀_cont ha_k hM k hk t ht
  linarith [(abs_le.mp habs).1]

/-- Collision-free asymptotic convergence to stationary motion in the overdamped regime when the
leader moves at constant velocity `z_0(t) = v t`. -/
theorem th_stability_2_part2 {α ω d v θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α) (hd : 0 < d) (hv : 0 ≤ v)
    (hz : IsTrafficSolution α ω d z) (hz₀ : ∀ t, 0 ≤ t → z 0 t = v * t)
    (hz_init : ∀ k, 1 ≤ k → |z k 0 + (k : ℝ) * eqSpacing α ω d v| ≤ θ * eqSpacing α ω d v)
    (hv_init : ∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - v| ≤ β * v)
    (hζ : 2 * ((θ + 2 * v * β / (α * eqSpacing α ω d v)) /
      √(1 - (2 * ω / α) ^ 2)) < 1) :
    let a := eqSpacing α ω d v
    let ζ := 2 * ((θ + 2 * v * β / (α * a)) / √(1 - (2 * ω / α) ^ 2))
    (∀ k : ℕ, Tendsto (fun t ↦ z k t - (v * t - (k : ℝ) * a)) atTop (𝓝 0)) ∧
      (0 : EReal) < infSpacing z ∧
      (((1 - ζ) * a : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ (((1 + ζ) * a : ℝ) : EReal) := by
  dsimp only
  set a := eqSpacing α ω d v
  have hα0 : 0 < α := by linarith
  have ha : 0 < a := by
    rw [show a = d + α / ω ^ 2 * v from eqSpacing_apply α ω d v]
    have hnn : 0 ≤ α / ω ^ 2 * v := by positivity
    linarith
  have hθ0 : 0 ≤ θ :=
    nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) (hz_init 1 le_rfl)) ha
  have hβv0 : 0 ≤ v * β := by
    have h1 := le_trans (abs_nonneg _) (hv_init 1 le_rfl)
    linarith
  have hnonneg_rhs : 0 ≤ (θ + 2 * v * β / (α * a)) / √(1 - (2 * ω / α) ^ 2) :=
    div_nonneg (add_nonneg hθ0 (div_nonneg (by linarith) (mul_pos hα0 ha).le)) (sqrt_nonneg _)
  have hmax : max (0 : ℝ) ((θ + 2 * v * β / (α * a)) / √(1 - (2 * ω / α) ^ 2)) =
      (θ + 2 * v * β / (α * a)) / √(1 - (2 * ω / α) ^ 2) :=
    max_eq_right hnonneg_rhs
  have hz₀_cont : ContinuousOn (z 0) (Ici 0) :=
    (continuousOn_const.mul continuousOn_id).congr (fun t ht ↦ hz₀ t ht)
  have hlead : ∀ t, 0 ≤ t → |z 0 t - v * t| ≤ 0 * a := by
    intro t ht; simp [hz₀ t ht]
  have hstab := th_stability_1 hω hα hd hv hz hz₀_cont hz_init hv_init hlead (by rwa [hmax])
  dsimp only at hstab
  rw [hmax] at hstab
  exact ⟨remark_finite_dim_asymptotic_stationary hα0 hω hz hz₀, hstab⟩

/-! ### Non-stationary initial conditions and critical boundary case -/

/-- Uniform spacing stability for non-stationary initial conditions with bounded leader velocity
and acceleration in the overdamped regime `α > 2ω > 0`. -/
theorem th_stability_3 {α ω d vMax aMax θ β : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω < α) (hd : 0 < d)
    (hz : IsTrafficSolution α ω d z) (hz₀ : LeaderBounds (z 0) vMax aMax)
    (hr_init : ∀ k, 1 ≤ k → (1 - θ) * d ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + θ) * d)
    (hv_init : ∀ k, 1 ≤ k →
      |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ β)
    (hη : max (dStar α ω vMax aMax / d)
      ((θ + 2 * β / (α * d)) / √(1 - (2 * ω / α) ^ 2)) < 1) :
    let η := max (dStar α ω vMax aMax / d)
      ((θ + 2 * β / (α * d)) / √(1 - (2 * ω / α) ^ 2))
    (0 : EReal) < infSpacing z ∧
      (((1 - η) * d : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ (((1 + η) * d : ℝ) : EReal) := by
  dsimp only
  set η := max (dStar α ω vMax aMax / d)
    ((θ + 2 * β / (α * d)) / √(1 - (2 * ω / α) ^ 2))
  have hα0 : 0 < α := by linarith
  have hlb := leaderBounds_def.mp hz₀
  let x : ℕ → ℝ → ℝ := fun k t ↦
    if k = 0 then
      (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
        α * derivWithin (z 0) (Ici 0) t) / ω ^ 2
    else spacing z k t - d
  have hx : IsAuxiliarySolution α ω x :=
    isAuxiliarySolution_spacingDeviation hω.ne' hz hlb.1
  have hx₀_cont : ContinuousOn (x 0) (Ici 0) := by
    have hfun : x 0 = fun t ↦
        (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
          α * derivWithin (z 0) (Ici 0) t) / ω ^ 2 := by
      ext t; simp [x]
    rw [hfun]
    exact ((isC2OnIci_def.mp hlb.1).2.2.add
      (continuousOn_const.mul hlb.1.continuousOn_derivWithin)).div_const (ω ^ 2)
  have hxQ : ∀ t, 0 ≤ t → |x 0 t| ≤ dStar α ω vMax aMax := by
    intro t ht
    simp only [x, ↓reduceIte, dStar_apply, abs_div, abs_of_pos (sq_pos_of_pos hω)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ω)
    calc |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
            α * derivWithin (z 0) (Ici 0) t|
        ≤ |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t| +
            |α * derivWithin (z 0) (Ici 0) t| := abs_add_le _ _
      _ = |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t| +
            α * |derivWithin (z 0) (Ici 0) t| := by rw [abs_mul, abs_of_pos hα0]
      _ ≤ aMax + α * vMax := by
          have hv_le := hlb.2.1 t ht
          have ha_le := hlb.2.2 t ht
          nlinarith
  have hxA : ∀ k, 1 ≤ k → |x k 0| ≤ θ * d := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp only [x, hk0, ↓reduceIte]
    have h1 := hr_init k hk
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hxC : ∀ k, 1 ≤ k → |derivWithin (x k) (Ici 0) 0| ≤ β := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hfun : x k = fun t ↦ spacing z k t - d := by ext t; simp [x, hk0]
    rw [hfun, derivWithin_spacingDeviation_zero hz ((isC2OnIci_def.mp hlb.1).1 0 le_rfl) hk]
    exact hv_init k hk
  have hmain := lemma_mainLemma hω hα hx hx₀_cont hxQ hxA hxC
  have hbound_eq : max (dStar α ω vMax aMax)
      ((α * (θ * d) + 2 * β) / √(α ^ 2 - 4 * ω ^ 2)) = η * d := by
    rw [sqrt_disc_eq_alpha_mul hω hα]
    have h1 : dStar α ω vMax aMax = (dStar α ω vMax aMax / d) * d := by
      field_simp [hd.ne']
    have h2 : (α * (θ * d) + 2 * β) / (α * √(1 - (2 * ω / α) ^ 2)) =
        ((θ + 2 * β / (α * d)) / √(1 - (2 * ω / α) ^ 2)) * d := by
      field_simp [hα0.ne', hd.ne']
    rw [h1, h2, ← max_mul_of_nonneg _ _ hd.le]
  have hr_bounds : ∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
      (1 - η) * d ≤ spacing z k t ∧ spacing z k t ≤ (1 + η) * d := by
    intro k hk t ht
    have hk0 : k ≠ 0 := by omega
    have hle := hbound_eq ▸ hmain k t ht
    simp only [x, hk0, ↓reduceIte] at hle
    have habs := abs_le.mp hle
    constructor <;> linarith
  have hpos_lo : (0 : ℝ) < (1 - η) * d := mul_pos (sub_pos.mpr hη) hd
  exact ⟨lt_infSpacing_of_le hpos_lo (fun k hk t ht ↦ (hr_bounds k hk t ht).1),
    le_infSpacing_iff.mpr (fun k hk t ht ↦ (hr_bounds k hk t ht).1),
    infSpacing_le_supSpacing z,
    supSpacing_le_iff.mpr (fun k hk t ht ↦ (hr_bounds k hk t ht).2)⟩

/-- Uniform propagation bound for the critically damped (`α = 2ω`) auxiliary chain with zero
initial positions and velocities for all `k ≥ 1`. -/
private lemma critical_zero_ic_bound {ω Q : ℝ} {x : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hx : IsAuxiliarySolution (2 * ω) ω x) (hx₀ : ContinuousOn (x 0) (Ici 0))
    (hQ : ∀ t, 0 ≤ t → |x 0 t| ≤ Q)
    (hA : ∀ k, 1 ≤ k → x k 0 = 0)
    (hC : ∀ k, 1 ≤ k → derivWithin (x k) (Ici 0) 0 = 0) :
    ∀ k t, 0 ≤ t → |x k t| ≤ Q := by
  have hQ0 : 0 ≤ Q := le_trans (abs_nonneg _) (hQ 0 le_rfl)
  have hx' := isAuxiliarySolution_def.mp hx
  have hcont : ∀ k : ℕ, ContinuousOn (x k) (Ici 0) := fun k ↦ by
    cases k with
    | zero => exact hx₀
    | succ m => exact (hx' (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).continuousOn
  intro k
  induction k with
  | zero => exact hQ
  | succ k ih =>
    have hsol := hx' (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    simp only [Nat.add_sub_cancel] at hsol
    have hf_cont : ContinuousOn (fun s ↦ ω ^ 2 * x k s) (Ici 0) :=
      continuousOn_const.mul (hcont k)
    have h0 := hA (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hv0 := hC (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    intro t ht
    rw [criticalDuhamel_eq hf_cont hsol ht, criticalDuhamel_integral_eq hf_cont ht, h0, hv0]
    simp only [mul_zero, add_zero, zero_mul, zero_add]
    have hint_lhs : IntervalIntegrable
        (fun s ↦ |(t - s) * exp (-ω * (t - s)) * (ω ^ 2 * x k s)|) volume 0 t :=
      ((((((continuous_const.sub continuous_id).mul (continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn).mul
        hf_cont).abs).mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
    have hint_rhs : IntervalIntegrable
        (fun s ↦ Q * (ω ^ 2 * (t - s) * exp (-ω * (t - s)))) volume 0 t :=
      (continuous_const.mul ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        (continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))))).intervalIntegrable 0 t
    have h1 := abs_integral_le_integral_abs (μ := volume) ht (f := fun s ↦
      (t - s) * exp (-ω * (t - s)) * (ω ^ 2 * x k s))
    have h2 : ∫ s in (0 : ℝ)..t, |(t - s) * exp (-ω * (t - s)) * (ω ^ 2 * x k s)| ≤
        ∫ s in (0 : ℝ)..t, Q * (ω ^ 2 * (t - s) * exp (-ω * (t - s))) := by
      refine integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hts, abs_of_pos (exp_pos _),
        abs_of_nonneg (sq_nonneg ω)]
      have hxs : |x k s| ≤ Q := ih s hs.1
      have hker : 0 ≤ (t - s) * exp (-ω * (t - s)) * ω ^ 2 := by positivity
      calc (t - s) * exp (-ω * (t - s)) * (ω ^ 2 * |x k s|)
          = ((t - s) * exp (-ω * (t - s)) * ω ^ 2) * |x k s| := by ring
        _ ≤ ((t - s) * exp (-ω * (t - s)) * ω ^ 2) * Q :=
            mul_le_mul_of_nonneg_left hxs hker
        _ = Q * (ω ^ 2 * (t - s) * exp (-ω * (t - s))) := by ring
    rw [intervalIntegral.integral_const_mul, integral_critical_kernel ω t] at h2
    have hfactor_le : 1 - (1 + ω * t) * exp (-ω * t) ≤ 1 := by
      have hpos : 0 < (1 + ω * t) * exp (-ω * t) := by positivity
      linarith
    exact le_trans (le_trans h1 h2) (by nlinarith)

/-- Critically damped (`α = 2ω`) spacing stability under exact equilibrium spacing `r_k(0) = d`
and matching initial velocities `z_{k-1}'(0) = z_k'(0)`. -/
theorem remark_th3 {ω d vMax aMax : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω)
    (hz : IsTrafficSolution (2 * ω) ω d z) (hz₀ : LeaderBounds (z 0) vMax aMax)
    (hr_init : ∀ k, 1 ≤ k → spacing z k 0 = d)
    (hv_init : ∀ k, 1 ≤ k →
      derivWithin (z (k - 1)) (Ici 0) 0 = derivWithin (z k) (Ici 0) 0)
    (hdStar : dStar (2 * ω) ω vMax aMax < d) :
    (0 : EReal) < infSpacing z ∧
      ((d - dStar (2 * ω) ω vMax aMax : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ ((d + dStar (2 * ω) ω vMax aMax : ℝ) : EReal) := by
  have hlb := leaderBounds_def.mp hz₀
  let x : ℕ → ℝ → ℝ := fun k t ↦
    if k = 0 then
      (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
        (2 * ω) * derivWithin (z 0) (Ici 0) t) / ω ^ 2
    else spacing z k t - d
  have hx : IsAuxiliarySolution (2 * ω) ω x :=
    isAuxiliarySolution_spacingDeviation hω.ne' hz hlb.1
  have hx₀_cont : ContinuousOn (x 0) (Ici 0) := by
    have hfun : x 0 = fun t ↦
        (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
          (2 * ω) * derivWithin (z 0) (Ici 0) t) / ω ^ 2 := by
      ext t; simp [x]
    rw [hfun]
    exact ((isC2OnIci_def.mp hlb.1).2.2.add
      (continuousOn_const.mul hlb.1.continuousOn_derivWithin)).div_const (ω ^ 2)
  have hxQ : ∀ t, 0 ≤ t → |x 0 t| ≤ dStar (2 * ω) ω vMax aMax := by
    intro t ht
    simp only [x, ↓reduceIte, dStar_apply, abs_div, abs_of_pos (sq_pos_of_pos hω)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ω)
    calc |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
            2 * ω * derivWithin (z 0) (Ici 0) t|
        ≤ |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t| +
            |2 * ω * derivWithin (z 0) (Ici 0) t| := abs_add_le _ _
      _ = |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t| +
            2 * ω * |derivWithin (z 0) (Ici 0) t| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ω)]
      _ ≤ aMax + 2 * ω * vMax := by
          have hv_le := hlb.2.1 t ht
          have ha_le := hlb.2.2 t ht
          nlinarith
  have hxA : ∀ k, 1 ≤ k → x k 0 = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp only [x, hk0, ↓reduceIte, hr_init k hk, sub_self]
  have hxC : ∀ k, 1 ≤ k → derivWithin (x k) (Ici 0) 0 = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hfun : x k = fun t ↦ spacing z k t - d := by ext t; simp [x, hk0]
    rw [hfun, derivWithin_spacingDeviation_zero hz ((isC2OnIci_def.mp hlb.1).1 0 le_rfl) hk,
      hv_init k hk, sub_self]
  have hbound := critical_zero_ic_bound hω hx hx₀_cont hxQ hxA hxC
  have hr_bounds : ∀ k, 1 ≤ k → ∀ t, 0 ≤ t →
      d - dStar (2 * ω) ω vMax aMax ≤ spacing z k t ∧
        spacing z k t ≤ d + dStar (2 * ω) ω vMax aMax := by
    intro k hk t ht
    have hk0 : k ≠ 0 := by omega
    have hle := hbound k t ht
    simp only [x, hk0, ↓reduceIte] at hle
    have habs := abs_le.mp hle
    constructor <;> linarith
  exact ⟨lt_infSpacing_of_le (sub_pos.mpr hdStar) (fun k hk t ht ↦ (hr_bounds k hk t ht).1),
    le_infSpacing_iff.mpr (fun k hk t ht ↦ (hr_bounds k hk t ht).1),
    infSpacing_le_supSpacing z,
    supSpacing_le_iff.mpr (fun k hk t ht ↦ (hr_bounds k hk t ht).2)⟩

/-- Uniform spacing stability `d - d^* ≤ I ≤ S ≤ d + d^*` for all `α ≥ 2ω > 0` when all cars
start with spacing `d` and identical initial velocity `z_k'(0) = z_0'(0)`. -/
theorem corollary_th3 {α ω d vMax aMax : ℝ} {z : ℕ → ℝ → ℝ}
    (hω : 0 < ω) (hα : 2 * ω ≤ α)
    (hz : IsTrafficSolution α ω d z) (hz₀ : LeaderBounds (z 0) vMax aMax)
    (hr_init : ∀ k, 1 ≤ k → spacing z k 0 = d)
    (hv_init : ∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = derivWithin (z 0) (Ici 0) 0)
    (hdStar : dStar α ω vMax aMax < d) :
    (0 : EReal) < infSpacing z ∧
      ((d - dStar α ω vMax aMax : ℝ) : EReal) ≤ infSpacing z ∧
      infSpacing z ≤ supSpacing z ∧
      supSpacing z ≤ ((d + dStar α ω vMax aMax : ℝ) : EReal) := by
  have hv_diff : ∀ k, 1 ≤ k →
      derivWithin (z (k - 1)) (Ici 0) 0 = derivWithin (z k) (Ici 0) 0 := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1; exact (hv_init 1 le_rfl).symm
    · exact (hv_init (k - 1) (by omega)).trans (hv_init k hk).symm
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · exact remark_th3 hω hz hz₀ hr_init hv_diff hdStar
  · have hlb := leaderBounds_def.mp hz₀
    have hvMax0 : 0 ≤ vMax := le_trans (abs_nonneg _) (hlb.2.1 0 le_rfl)
    have haMax0 : 0 ≤ aMax := le_trans (abs_nonneg _) (hlb.2.2 0 le_rfl)
    have hα0 : 0 < α := by linarith
    have hdStar0 : 0 ≤ dStar α ω vMax aMax := by
      rw [dStar_apply]
      exact div_nonneg (by nlinarith) (sq_nonneg ω)
    have hd : 0 < d := lt_of_le_of_lt hdStar0 hdStar
    have hη_eq : max (dStar α ω vMax aMax / d)
        (((0 : ℝ) + 2 * 0 / (α * d)) / √(1 - (2 * ω / α) ^ 2)) =
        dStar α ω vMax aMax / d := by
      simp only [mul_zero, zero_div, add_zero]
      exact max_eq_left (div_nonneg hdStar0 hd.le)
    have hη : max (dStar α ω vMax aMax / d)
        (((0 : ℝ) + 2 * 0 / (α * d)) / √(1 - (2 * ω / α) ^ 2)) < 1 := by
      rw [hη_eq]
      exact (div_lt_one hd).mpr hdStar
    have hr_init' : ∀ k, 1 ≤ k →
        (1 - (0 : ℝ)) * d ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + (0 : ℝ)) * d := by
      intro k hk
      rw [hr_init k hk]
      simp
    have hv_init' : ∀ k, 1 ≤ k →
        |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ (0 : ℝ) := by
      intro k hk
      simp [hv_diff k hk]
    have hstab := th_stability_3 hω hα_gt hd hz hz₀ hr_init' hv_init' hη
    dsimp only at hstab
    rw [hη_eq] at hstab
    have hlo : (1 - dStar α ω vMax aMax / d) * d = d - dStar α ω vMax aMax := by
      field_simp [hd.ne']
    have hhi : (1 + dStar α ω vMax aMax / d) * d = d + dStar α ω vMax aMax := by
      field_simp [hd.ne']
    rw [hlo, hhi] at hstab
    exact hstab

/-- Existence of stabilizing overdamped control parameters `(α, ω, d)` guaranteeing
`0 < I ≤ S < ∞` for arbitrary positive bounded initial spacings, bounded initial velocity
differences, and bounded leader velocity and acceleration. -/
theorem remark_general_stab {A B C vMax aMax : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hC : 0 ≤ C) (hvMax : 0 ≤ vMax) (haMax : 0 ≤ aMax) :
    ∃ α ω d : ℝ, 0 < ω ∧ 2 * ω < α ∧ 0 < d ∧
      ∀ z : ℕ → ℝ → ℝ,
        IsTrafficSolution α ω d z →
        LeaderBounds (z 0) vMax aMax →
        (∀ k, 1 ≤ k → A ≤ spacing z k 0 ∧ spacing z k 0 ≤ B) →
        (∀ k, 1 ≤ k → |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ C) →
        (0 : EReal) < infSpacing z ∧ infSpacing z ≤ supSpacing z ∧ supSpacing z < ⊤ := by
  set d := (A + B) / 2
  set θ := (B - A) / (A + B)
  have hd : 0 < d := by dsimp [d]; linarith
  have hAB_pos : 0 < A + B := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hAB_pos.le
  have hθ1 : θ < 1 := (div_lt_one hAB_pos).mpr (by linarith)
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  set m := (1 + θ) / 2
  have hm0 : 0 < m := by dsimp [m]; linarith
  have hm1 : m < 1 := by dsimp [m]; linarith
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith
  set ρ := √(1 - m ^ 2) / 2
  have hρ0 : 0 < ρ := half_pos (sqrt_pos.mpr h1m2)
  have hρ_sq : ρ ^ 2 = (1 - m ^ 2) / 4 := by
    dsimp [ρ]
    rw [div_pow, sq_sqrt h1m2.le]
    ring
  have hρ1 : ρ < 1 := by
    have hsq_lt : ρ ^ 2 < 1 := by nlinarith [sq_nonneg m]
    nlinarith
  set c₂ := ρ ^ 2 * d / 4
  have hc₂ : 0 < c₂ := by positivity
  set α := 1 + 4 * C / ((1 - θ) * d) + (vMax + aMax + 1) / c₂
  set ω := (ρ / 2) * α
  have hC_term_nn : 0 ≤ 4 * C / ((1 - θ) * d) := div_nonneg (by linarith) (mul_pos h1mθ hd).le
  have hv_term_pos : 0 < (vMax + aMax + 1) / c₂ := div_pos (by linarith) hc₂
  have hα_ge1 : 1 ≤ α := by dsimp [α]; linarith
  have hα0 : 0 < α := by linarith
  have hω0 : 0 < ω := by dsimp [ω]; positivity
  have h2ω : 2 * ω < α := by
    dsimp [ω]
    nlinarith
  have h_lo_eq : (1 - θ) * d = A := by
    dsimp [θ, d]; field_simp [hAB_pos.ne']; ring
  have h_hi_eq : (1 + θ) * d = B := by
    dsimp [θ, d]; field_simp [hAB_pos.ne']; ring
  have hdStar_lt : dStar α ω vMax aMax / d < 1 := by
    rw [dStar_apply, div_div, div_lt_one (mul_pos (sq_pos_of_pos hω0) hd)]
    have hα_ge : (vMax + aMax + 1) / c₂ ≤ α := by dsimp [α]; linarith
    have hc2_mul : vMax + aMax + 1 ≤ α * c₂ := (div_le_iff₀ hc₂).mp hα_ge
    have hωd : ω ^ 2 * d = c₂ * α ^ 2 := by dsimp [ω, c₂]; ring
    rw [hωd]
    have hstep : (vMax + aMax + 1) * α ≤ c₂ * α ^ 2 := by nlinarith
    have ha_mul : aMax ≤ aMax * α := by nlinarith
    nlinarith
  have hrad_gt : m < √(1 - (2 * ω / α) ^ 2) := by
    have hratio : 2 * ω / α = ρ := by
      dsimp [ω]; field_simp [hα0.ne']
    rw [hratio, hρ_sq]
    have hsq : m ^ 2 < 1 - (1 - m ^ 2) / 4 := by nlinarith
    exact lt_sqrt_of_sq_lt hsq
  have hsecond_lt : (θ + 2 * C / (α * d)) / √(1 - (2 * ω / α) ^ 2) < 1 := by
    have hrad_pos : 0 < √(1 - (2 * ω / α) ^ 2) := lt_trans hm0 hrad_gt
    rw [div_lt_one hrad_pos]
    have hα_ge : 4 * C / ((1 - θ) * d) ≤ α := by dsimp [α]; linarith
    have hC_le : 2 * C / (α * d) ≤ (1 - θ) / 2 := by
      have hmul : 4 * C ≤ α * ((1 - θ) * d) := (div_le_iff₀ (mul_pos h1mθ hd)).mp hα_ge
      rw [div_le_iff₀ (mul_pos hα0 hd)]
      linarith
    have hle_m : θ + 2 * C / (α * d) ≤ m := by dsimp [m]; linarith
    exact lt_of_le_of_lt hle_m hrad_gt
  have hη : max (dStar α ω vMax aMax / d)
      ((θ + 2 * C / (α * d)) / √(1 - (2 * ω / α) ^ 2)) < 1 :=
    max_lt hdStar_lt hsecond_lt
  refine ⟨α, ω, d, hω0, h2ω, hd, fun z hz hz₀ hr_init hv_init ↦ ?_⟩
  have hr_init' : ∀ k, 1 ≤ k →
      (1 - θ) * d ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + θ) * d := by
    rw [h_lo_eq, h_hi_eq]
    exact hr_init
  have hstab := th_stability_3 hω0 h2ω hd hz hz₀ hr_init' hv_init hη
  exact ⟨hstab.1, hstab.2.2.1, lt_of_le_of_lt hstab.2.2.2 (EReal.coe_lt_top _)⟩

end Papers.arxiv_1512_08185
