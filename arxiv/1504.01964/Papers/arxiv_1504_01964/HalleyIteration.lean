module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Roberts, "A Robust Approximation to a
   Lambert-Type Function", arXiv:1504.01964v1, https://arxiv.org/abs/1504.01964. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_01964.AnalyticProperties

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Halley Iteration and Piecewise Initial Estimate for $g(x) = \log(W_0(e^x))$

Formalizes the target residual function $h_x(y) = y + e^y - x$, its first and second derivatives
$h_x'(y) = 1 + e^y > 0$ and $h_x''(y) = e^y > 0$, the a posteriori residual error bound
$|y - g(x)| \le |y + e^y - x|$, Halley's third-order rational update formula, positivity and
non-cancellation of the Halley denominator, the exact algebraic error recurrence for a Halley
step, and the continuous piecewise-linear/logarithmic initial estimate $y_0(x)$ with uniform
error bound $|y_0(x) - g(x)| \le 8/25$ on all of $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_1504_01964.residualLogW`: target residual $h_x(y) = y + e^y - x$.
* `Papers.arxiv_1504_01964.abs_sub_logLambertWExp_le_abs_residualLogW`: a posteriori residual
  error certificate $|y - g(x)| \le |y + e^y - x|$.
* `Papers.arxiv_1504_01964.halleyStep`, `Papers.arxiv_1504_01964.halleyDenomLogW`,
  `Papers.arxiv_1504_01964.halleyStepLogW`: general Halley update and specialized iteration step
  for $y + e^y - x = 0$.
* `Papers.arxiv_1504_01964.halleyDenomLogW_pos_of_sub_le_four`,
  `Papers.arxiv_1504_01964.second_term_lt_first_term_of_sub_le_two`,
  `Papers.arxiv_1504_01964.halleyDenomLogW_ge_of_le_logLambertWExp`: denominator positivity and
  absence of subtraction cancellation.
* `Papers.arxiv_1504_01964.halleyStepLogW_sub_logLambertWExp_eq`: exact algebraic error
  identity for one Halley step.
* `Papers.arxiv_1504_01964.initialEstimate`,
  `Papers.arxiv_1504_01964.continuous_initialEstimate`,
  `Papers.arxiv_1504_01964.lipschitzWith_one_initialEstimate`,
  `Papers.arxiv_1504_01964.abs_initialEstimate_sub_logLambertWExp_le`: piecewise initial
  approximation $y_0(x)$ and its global accuracy bound $|y_0(x) - g(x)| \le 8/25$.

## Source correspondence

* `robust-lamw-approx.tex` (`arXiv:1504.01964v1`):
  - Section 3 (target function $h(y) = y + e^y - x$ and derivatives $h'(y)$, $h''(y)$):
    `residualLogW`, `residualLogW_eq_zero_iff`, `hasDerivAt_residualLogW`, `deriv_residualLogW`,
    `deriv_residualLogW_pos`, `hasDerivAt_deriv_residualLogW`, `second_deriv_residualLogW`,
    `second_deriv_residualLogW_pos`.
  - Section 3 (piecewise initial estimate $y_0(x)$): `initialEstimate`,
    `initialEstimate_of_le_neg_exp`, `initialEstimate_of_ge_exp`, `initialEstimate_of_mem_Ioo`,
    `continuous_initialEstimate`, `lipschitzWith_one_initialEstimate`,
    `abs_initialEstimate_sub_logLambertWExp_le`.
  - Section 3, Eq. (6) (`\label{eqiter}`, Halley iteration & denominator non-cancellation):
    `halleyStep`, `halleyDenomLogW`, `halleyStepLogW`, `halleyStepLogW_eq_halleyStep`,
    `halleyDenomLogW_pos_of_sub_le_four`, `second_term_lt_first_term_of_sub_le_two`,
    `halleyDenomLogW_ge_of_le_logLambertWExp`, `halleyStepLogW_sub_logLambertWExp_eq`.
  - Section 3 (residual stopping criterion): `abs_sub_logLambertWExp_le_abs_residualLogW`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1504_01964

/-! ### Target residual function `h(y) = y + exp y - x` and derivatives -/

/-- Target residual function $h_x(y) = y + e^y - x$ whose unique root is $y = g(x)$. -/
def residualLogW (x y : ℝ) : ℝ :=
  y + Real.exp y - x

/-- Definitional unfolding of `residualLogW`. -/
theorem residualLogW_def (x y : ℝ) : residualLogW x y = y + Real.exp y - x := by
  rfl

/-- Root characterization: $h_x(y) = 0 \iff y = g(x)$. -/
theorem residualLogW_eq_zero_iff (x y : ℝ) : residualLogW x y = 0 ↔ y = logLambertWExp x := by
  rw [residualLogW_def, sub_eq_zero, ← logLambertWExp_eq_iff, eq_comm]

/-- First derivative of $y \mapsto h_x(y)$ is $h_x'(y) = 1 + e^y$. -/
theorem hasDerivAt_residualLogW (x y : ℝ) :
    HasDerivAt (residualLogW x) (1 + Real.exp y) y :=
  ((hasDerivAt_id y).add (Real.hasDerivAt_exp y)).sub_const x

/-- First derivative formula $h_x'(y) = 1 + e^y$. -/
theorem deriv_residualLogW (x y : ℝ) : deriv (residualLogW x) y = 1 + Real.exp y :=
  (hasDerivAt_residualLogW x y).deriv

/-- Strict positivity of the first derivative: $1 < h_x'(y)$ (and hence $h_x'(y) \neq 0$). -/
theorem deriv_residualLogW_pos (x y : ℝ) : 0 < deriv (residualLogW x) y := by
  rw [deriv_residualLogW]
  linarith [Real.exp_pos y]

/-- Second derivative of $y \mapsto h_x(y)$ is $h_x''(y) = e^y$. -/
theorem hasDerivAt_deriv_residualLogW (x y : ℝ) :
    HasDerivAt (deriv (residualLogW x)) (Real.exp y) y := by
  have heq : deriv (residualLogW x) = fun t : ℝ ↦ 1 + Real.exp t :=
    funext (deriv_residualLogW x)
  rw [heq]
  have h := (hasDerivAt_const y (1 : ℝ)).add (Real.hasDerivAt_exp y)
  rw [zero_add] at h
  exact h

/-- Second derivative formula $h_x''(y) = e^y$. -/
theorem second_deriv_residualLogW (x y : ℝ) :
    deriv (deriv (residualLogW x)) y = Real.exp y :=
  (hasDerivAt_deriv_residualLogW x y).deriv

/-- Strict positivity of the second derivative: $h_x''(y) > 0$. -/
theorem second_deriv_residualLogW_pos (x y : ℝ) :
    0 < deriv (deriv (residualLogW x)) y := by
  rw [second_deriv_residualLogW]
  exact Real.exp_pos y

/-- A posteriori residual error bound: $|y - g(x)| \le |y + e^y - x|$ for all $x, y \in \mathbb{R}$,
justifying residual-based stopping criteria. -/
theorem abs_sub_logLambertWExp_le_abs_residualLogW (x y : ℝ) :
    |y - logLambertWExp x| ≤ |residualLogW x y| := by
  set yStar : ℝ := logLambertWExp x
  have hx : x = yStar + Real.exp yStar := (logLambertWExp_add_exp x).symm
  rw [residualLogW_def, hx]
  rcases le_total y yStar with hle | hge
  · have hexp : Real.exp y ≤ Real.exp yStar := Real.exp_le_exp.mpr hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (by linarith)]
    linarith
  · have hexp : Real.exp yStar ≤ Real.exp y := Real.exp_le_exp.mpr hge
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (by linarith)]
    linarith

/-! ### General and specialized Halley iteration steps -/

/-- General scalar Halley iteration update
$y_{\mathrm{next}} = y - \frac{2 f f'}{2 (f')^2 - f f''}$. -/
def halleyStep (f f' f'' y : ℝ) : ℝ :=
  y - 2 * f * f' / (2 * f' ^ 2 - f * f'')

/-- Definitional unfolding of `halleyStep`. -/
theorem halleyStep_def (f f' f'' y : ℝ) :
    halleyStep f f' f'' y = y - 2 * f * f' / (2 * f' ^ 2 - f * f'') := by
  rfl

/-- Denominator $D(x, y) = 2(1 + e^y)^2 - (y + e^y - x) e^y$ of the specialized Halley step for
$y + e^y - x = 0$. -/
def halleyDenomLogW (x y : ℝ) : ℝ :=
  2 * (1 + Real.exp y) ^ 2 - (y + Real.exp y - x) * Real.exp y

/-- Definitional unfolding of `halleyDenomLogW`. -/
theorem halleyDenomLogW_def (x y : ℝ) :
    halleyDenomLogW x y = 2 * (1 + Real.exp y) ^ 2 - (y + Real.exp y - x) * Real.exp y := by
  rfl

/-- Expanded form $D(x, y) = 2 + (4 + x - y) e^y + e^{2y}$ showing positivity and absence of
cancellation whenever $y - x \le 4$. -/
theorem halleyDenomLogW_eq (x y : ℝ) :
    halleyDenomLogW x y = 2 + (4 + x - y) * Real.exp y + Real.exp y ^ 2 := by
  rw [halleyDenomLogW_def]
  ring

/-- Whenever $y - x \le 4$, the Halley denominator satisfies $D(x, y) \ge 2 + e^{2y} > 0$. -/
theorem halleyDenomLogW_pos_of_sub_le_four {x y : ℝ} (h : y - x ≤ 4) :
    2 + Real.exp y ^ 2 ≤ halleyDenomLogW x y ∧ 0 < halleyDenomLogW x y := by
  rw [halleyDenomLogW_eq]
  have hcoeff : 0 ≤ 4 + x - y := by linarith
  have hterm : 0 ≤ (4 + x - y) * Real.exp y := mul_nonneg hcoeff (Real.exp_pos y).le
  have hsq : 0 ≤ Real.exp y ^ 2 := sq_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Whenever $y - x \le 2$, the first term $2(1 + e^y)^2$ in the Halley denominator strictly
exceeds the subtracted second term $(y + e^y - x) e^y$. -/
theorem second_term_lt_first_term_of_sub_le_two {x y : ℝ} (h : y - x ≤ 2) :
    (y + Real.exp y - x) * Real.exp y < 2 * (1 + Real.exp y) ^ 2 := by
  have hpos : 0 < halleyDenomLogW x y := (halleyDenomLogW_pos_of_sub_le_four (by linarith)).2
  rw [halleyDenomLogW_def] at hpos
  linarith

/-- Whenever $y \le g(x)$, the second term $(y + e^y - x) e^y$ is nonpositive, so subtracting it
adds a nonnegative quantity and $D(x, y) \ge 2(1 + e^y)^2 > 2$. -/
theorem halleyDenomLogW_ge_of_le_logLambertWExp {x y : ℝ} (hy : y ≤ logLambertWExp x) :
    2 * (1 + Real.exp y) ^ 2 ≤ halleyDenomLogW x y := by
  have hres : y + Real.exp y - x ≤ 0 := by
    have hexp : Real.exp y ≤ Real.exp (logLambertWExp x) := Real.exp_le_exp.mpr hy
    linarith [logLambertWExp_add_exp x]
  have hprod : (y + Real.exp y - x) * Real.exp y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hres (Real.exp_pos y).le
  rw [halleyDenomLogW_def]
  linarith

/-- Specialized Halley iteration step for solving $y + e^y = x$:
$y_{\mathrm{next}} = y - \frac{2 (y + e^y - x)(1 + e^y)}{2 (1 + e^y)^2 - (y + e^y - x) e^y}$. -/
def halleyStepLogW (x y : ℝ) : ℝ :=
  y - 2 * (y + Real.exp y - x) * (1 + Real.exp y) / halleyDenomLogW x y

/-- Definitional unfolding of `halleyStepLogW`. -/
theorem halleyStepLogW_def (x y : ℝ) :
    halleyStepLogW x y =
      y - 2 * (y + Real.exp y - x) * (1 + Real.exp y) / halleyDenomLogW x y := by
  rfl

/-- `halleyStepLogW` coincides with `halleyStep` applied to $h_x$, $h_x'$, and $h_x''$. -/
theorem halleyStepLogW_eq_halleyStep (x y : ℝ) :
    halleyStepLogW x y =
      halleyStep (residualLogW x y) (deriv (residualLogW x) y)
        (deriv (deriv (residualLogW x)) y) y := by
  rw [halleyStepLogW_def, halleyStep_def, residualLogW_def, deriv_residualLogW,
    second_deriv_residualLogW, halleyDenomLogW_def]

/-- Exact fixed-point property: $g(x)$ is a fixed point of `halleyStepLogW x`. -/
@[simp, grind =]
theorem halleyStepLogW_fixed_point (x : ℝ) :
    halleyStepLogW x (logLambertWExp x) = logLambertWExp x := by
  have hres : logLambertWExp x + Real.exp (logLambertWExp x) - x = 0 :=
    sub_eq_zero.mpr (logLambertWExp_add_exp x)
  rw [halleyStepLogW_def, hres]
  simp

/-- Exact algebraic error identity for one Halley step: writing $\delta = y - g(x)$ and
$u = e^{g(x)}$, whenever $D(x, y) \neq 0$,
$$y_{\mathrm{next}} - g(x) = \frac{u \bigl(u e^\delta ((\delta - 2) e^\delta + \delta + 2) +
((-\delta^2 + 2\delta - 2) e^\delta + 2)\bigr)}{D(x, y)}.$$ -/
theorem halleyStepLogW_sub_logLambertWExp_eq {x y : ℝ} (hden : halleyDenomLogW x y ≠ 0) :
    let yStar : ℝ := logLambertWExp x
    let δ : ℝ := y - yStar
    let u : ℝ := Real.exp yStar
    halleyStepLogW x y - yStar =
      (u * (u * Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) +
        ((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2))) /
        halleyDenomLogW x y := by
  intro yStar δ u
  have hx : x = yStar + u := (logLambertWExp_add_exp x).symm
  have hexp : Real.exp y = u * Real.exp δ := by
    have hy : y = yStar + δ := by ring
    rw [hy, Real.exp_add]
  rw [halleyStepLogW_def]
  field_simp [hden]
  rw [halleyDenomLogW_def, hx, hexp]
  dsimp [δ]
  ring

/-! ### Piecewise initial estimate `y₀(x)` -/

/-- Piecewise initial estimate $y_0(x)$ for $g(x) = \log(W_0(e^x))$:
$y_0(x) = x$ for $x \le -e$, $y_0(x) = \log x$ for $x \ge e$, and linear interpolation between
$-e$ and $1$ on $(-e, e)$. -/
def initialEstimate (x : ℝ) : ℝ :=
  if x ≤ -Real.exp 1 then x
  else if Real.exp 1 ≤ x then Real.log x
  else -Real.exp 1 + ((1 + Real.exp 1) / (2 * Real.exp 1)) * (x + Real.exp 1)

/-- Definitional unfolding of `initialEstimate`. -/
theorem initialEstimate_def (x : ℝ) :
    initialEstimate x =
      if x ≤ -Real.exp 1 then x
      else if Real.exp 1 ≤ x then Real.log x
      else -Real.exp 1 + ((1 + Real.exp 1) / (2 * Real.exp 1)) * (x + Real.exp 1) := by
  rfl

/-- Left asymptotic branch $y_0(x) = x$ for $x \le -e$. -/
theorem initialEstimate_of_le_neg_exp {x : ℝ} (hx : x ≤ -Real.exp 1) :
    initialEstimate x = x := by
  rw [initialEstimate_def]
  split_ifs; rfl

/-- Right asymptotic branch $y_0(x) = \log x$ for $x \ge e$. -/
theorem initialEstimate_of_ge_exp {x : ℝ} (hx : Real.exp 1 ≤ x) :
    initialEstimate x = Real.log x := by
  rw [initialEstimate_def]
  split_ifs <;> first | rfl | linarith [Real.exp_pos 1]

/-- Middle linear interpolation branch on $(-e, e)$. -/
theorem initialEstimate_of_mem_Ioo {x : ℝ} (hx₁ : -Real.exp 1 < x) (hx₂ : x < Real.exp 1) :
    initialEstimate x =
      -Real.exp 1 + ((1 + Real.exp 1) / (2 * Real.exp 1)) * (x + Real.exp 1) := by
  rw [initialEstimate_def]
  split_ifs <;> first | rfl | linarith

/-- Boundary value $y_0(-e) = -e$. -/
@[simp, grind =]
theorem initialEstimate_neg_exp : initialEstimate (-Real.exp 1) = -Real.exp 1 :=
  initialEstimate_of_le_neg_exp le_rfl

/-- Boundary value $y_0(e) = 1$. -/
@[simp, grind =]
theorem initialEstimate_exp : initialEstimate (Real.exp 1) = 1 := by
  rw [initialEstimate_of_ge_exp le_rfl, Real.log_exp]

private def midInterp (x : ℝ) : ℝ :=
  -Real.exp 1 + ((1 + Real.exp 1) / (2 * Real.exp 1)) * (x + Real.exp 1)

private lemma midInterp_neg_exp : midInterp (-Real.exp 1) = -Real.exp 1 := by
  simp only [midInterp]
  ring

private lemma midInterp_exp : midInterp (Real.exp 1) = 1 := by
  simp only [midInterp]
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp [he]
  ring

private lemma initialEstimate_piecewise_bounds {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ initialEstimate y - initialEstimate x ∧
      initialEstimate y - initialEstimate x ≤ y - x := by
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hleft : ∀ a b : ℝ, a ≤ b → b ≤ -Real.exp 1 →
      0 ≤ initialEstimate b - initialEstimate a ∧
        initialEstimate b - initialEstimate a ≤ b - a := by
    intro a b hab hb
    rw [initialEstimate_of_le_neg_exp (hab.trans hb), initialEstimate_of_le_neg_exp hb]
    exact ⟨sub_nonneg.mpr hab, le_rfl⟩
  have hmid : ∀ a b : ℝ, -Real.exp 1 ≤ a → a ≤ b → b ≤ Real.exp 1 →
      0 ≤ initialEstimate b - initialEstimate a ∧
        initialEstimate b - initialEstimate a ≤ b - a := by
    intro a b ha hab hb
    have hval : ∀ z : ℝ, -Real.exp 1 ≤ z → z ≤ Real.exp 1 → initialEstimate z = midInterp z := by
      intro z hz1 hz2
      rcases eq_or_lt_of_le hz1 with rfl | hz1'
      · rw [initialEstimate_neg_exp, midInterp_neg_exp]
      · rcases eq_or_lt_of_le hz2 with rfl | hz2'
        · rw [initialEstimate_exp, midInterp_exp]
        · rw [initialEstimate_of_mem_Ioo hz1' hz2']
          rfl
    rw [hval a ha (hab.trans hb), hval b (ha.trans hab) hb]
    have hdiff : midInterp b - midInterp a = ((1 + Real.exp 1) / (2 * Real.exp 1)) * (b - a) := by
      simp only [midInterp]
      ring
    rw [hdiff]
    have hs_pos : 0 < (1 + Real.exp 1) / (2 * Real.exp 1) := by positivity
    have hs_le : (1 + Real.exp 1) / (2 * Real.exp 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact ⟨mul_nonneg hs_pos.le (sub_nonneg.mpr hab),
      mul_le_of_le_one_left (sub_nonneg.mpr hab) hs_le⟩
  have hright : ∀ a b : ℝ, Real.exp 1 ≤ a → a ≤ b →
      0 ≤ initialEstimate b - initialEstimate a ∧
        initialEstimate b - initialEstimate a ≤ b - a := by
    intro a b ha hab
    rw [initialEstimate_of_ge_exp ha, initialEstimate_of_ge_exp (ha.trans hab)]
    have ha_pos : 0 < a := he_pos.trans_le ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    have hlog_sub : Real.log b - Real.log a = Real.log (b / a) :=
      (Real.log_div hb_pos.ne' ha_pos.ne').symm
    rw [hlog_sub]
    have hba_ge : 1 ≤ b / a := (one_le_div ha_pos).mpr hab
    refine ⟨Real.log_nonneg hba_ge, ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have h2 : b / a - 1 ≤ b - a := by
      rw [div_sub_one ha_pos.ne']
      exact div_le_self (sub_nonneg.mpr hab) (he_gt_one.le.trans ha)
    linarith
  rcases le_total y (-Real.exp 1) with hy1 | hy1
  · exact hleft x y hxy hy1
  rcases le_total x (-Real.exp 1) with hx1 | hx1
  · rcases le_total y (Real.exp 1) with hy2 | hy2
    · obtain ⟨h1a, h1b⟩ := hleft x (-Real.exp 1) hx1 le_rfl
      obtain ⟨h2a, h2b⟩ := hmid (-Real.exp 1) y le_rfl hy1 hy2
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h1a, h1b⟩ := hleft x (-Real.exp 1) hx1 le_rfl
      obtain ⟨h2a, h2b⟩ := hmid (-Real.exp 1) (Real.exp 1) le_rfl
        (by linarith [Real.exp_pos 1]) le_rfl
      obtain ⟨h3a, h3b⟩ := hright (Real.exp 1) y le_rfl hy2
      exact ⟨by linarith, by linarith⟩
  rcases le_total y (Real.exp 1) with hy2 | hy2
  · exact hmid x y hx1 hxy hy2
  rcases le_total x (Real.exp 1) with hx2 | hx2
  · obtain ⟨h1a, h1b⟩ := hmid x (Real.exp 1) hx1 hx2 le_rfl
    obtain ⟨h2a, h2b⟩ := hright (Real.exp 1) y le_rfl hy2
    exact ⟨by linarith, by linarith⟩
  · exact hright x y hx2 hxy

/-- The piecewise initial estimate $y_0 \colon \mathbb{R} \to \mathbb{R}$ is globally
1-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_initialEstimate : LipschitzWith 1 initialEstimate := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h1, h2⟩ := initialEstimate_piecewise_bounds hxy
    rw [abs_sub_comm x y, abs_sub_comm (initialEstimate x) (initialEstimate y),
      abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h2
  · obtain ⟨h1, h2⟩ := initialEstimate_piecewise_bounds hyx
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h2

/-- The piecewise initial estimate $y_0 \colon \mathbb{R} \to \mathbb{R}$ is continuous on all of
$\mathbb{R}$. -/
@[fun_prop]
theorem continuous_initialEstimate : Continuous initialEstimate :=
  lipschitzWith_one_initialEstimate.continuous

/-- For $x \le -e$, the initial estimate error satisfies
$0 < y_0(x) - g(x) < e^{-e}$. -/
theorem initialEstimate_sub_logLambertWExp_of_le_neg_exp {x : ℝ} (hx : x ≤ -Real.exp 1) :
    0 < initialEstimate x - logLambertWExp x ∧
      initialEstimate x - logLambertWExp x < Real.exp (-Real.exp 1) := by
  rw [initialEstimate_of_le_neg_exp hx]
  have hsub : x - logLambertWExp x = Real.exp (logLambertWExp x) := by
    linarith [logLambertWExp_add_exp x]
  rw [hsub]
  refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr ?_⟩
  exact (logLambertWExp_lt_self x).trans_le hx

/-- For $x \ge e$, the initial estimate error satisfies
$0 \le y_0(x) - g(x) \le \log(1 + e^{-1})$. -/
theorem initialEstimate_sub_logLambertWExp_of_ge_exp {x : ℝ} (hx : Real.exp 1 ≤ x) :
    0 ≤ initialEstimate x - logLambertWExp x ∧
      initialEstimate x - logLambertWExp x ≤ Real.log (1 + Real.exp (-1)) := by
  rw [initialEstimate_of_ge_exp hx]
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  set y : ℝ := logLambertWExp x
  have hy : 0 ≤ y := by
    rw [← logLambertWExp_one]
    exact strictMono_logLambertWExp.monotone hx1.le
  have hx_eq : x = Real.exp y * (1 + y * Real.exp (-y)) := by
    have he := logLambertWExp_add_exp x
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos y).ne']
    linarith
  have h1pos : 0 < 1 + y * Real.exp (-y) := by positivity
  have hlog : Real.log x = y + Real.log (1 + y * Real.exp (-y)) := by
    rw [hx_eq, Real.log_mul (Real.exp_ne_zero y) h1pos.ne', Real.log_exp]
  have hle : y * Real.exp (-y) ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one y
  refine ⟨sub_nonneg.mpr (logLambertWExp_lt_log hx1).le, ?_⟩
  rw [hlog, add_sub_cancel_left]
  exact Real.log_le_log h1pos (by linarith)

private lemma exp_neg_exp_one_lt : Real.exp (-Real.exp 1) < 8 / 25 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : -Real.exp 1 < -2 := by linarith
  have hexp2 : Real.exp (-2 : ℝ) < 1 / 4 := by
    have h2 : (2 : ℝ) < Real.exp 1 := he
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      nlinarith
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg, ← one_div,
      div_lt_div_iff₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  exact (Real.exp_lt_exp.mpr hlt).trans (hexp2.trans (by norm_num))

private lemma log_one_add_exp_neg_one_lt : Real.log (1 + Real.exp (-1)) < 8 / 25 := by
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_inv : Real.exp (-1) < 1000 / 2718 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hsum : (1 : ℝ) + (8 / 25 : ℝ) + (8 / 25 : ℝ) ^ 2 / 2 ≤ Real.exp (8 / 25) := by
    have h := Real.sum_le_exp_of_nonneg (x := (8 / 25 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  have hlt : 1 + Real.exp (-1) < Real.exp (8 / 25) := by linarith
  exact (Real.log_lt_log (by positivity) hlt).trans_eq (Real.log_exp _)

private lemma exp_three_quarters_bounds :
    (2116 / 1000 : ℝ) < Real.exp (3 / 4) ∧ Real.exp (3 / 4) < 212 / 100 := by
  have he_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    have : (3 : ℝ) = 1 + 1 + 1 := by norm_num
    rw [this, Real.exp_add, Real.exp_add]
    ring
  have hpow4 : Real.exp (3 / 4) ^ 4 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have h1 : Real.exp (3 / 4) ^ 4 ≤ (2116 / 1000 : ℝ) ^ 4 := by gcongr
    have h2 : (2116 / 1000 : ℝ) ^ 4 < (271828 / 100000 : ℝ) ^ 3 := by norm_num
    have h3 : (271828 / 100000 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    linarith
  · by_contra hge
    push Not at hge
    have h1 : (212 / 100 : ℝ) ^ 4 ≤ Real.exp (3 / 4) ^ 4 := by gcongr
    have h2 : Real.exp 1 ^ 3 < (271829 / 100000 : ℝ) ^ 3 := by gcongr
    have h3 : (271829 / 100000 : ℝ) ^ 3 < (212 / 100 : ℝ) ^ 4 := by norm_num
    linarith

private lemma logLambertWExp_le_tangent (y₀ x : ℝ) :
    logLambertWExp x ≤ y₀ + (x - (y₀ + Real.exp y₀)) / (1 + Real.exp y₀) := by
  set x₀ : ℝ := y₀ + Real.exp y₀
  have hg₀ : logLambertWExp x₀ = y₀ := logLambertWExp_add_exp_self y₀
  have hd₀ : deriv logLambertWExp x₀ = 1 / (1 + Real.exp y₀) := by
    rw [deriv_logLambertWExp, hg₀]
  have hanti : StrictAnti (deriv logLambertWExp) :=
    strictAnti_of_deriv_neg fun t ↦ second_deriv_logLambertWExp_neg t
  have hdiff : ∀ t : ℝ, HasDerivAt logLambertWExp (deriv logLambertWExp t) t := fun t ↦ by
    rw [deriv_logLambertWExp, one_div]
    exact hasDerivAt_logLambertWExp t
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope logLambertWExp (deriv logLambertWExp) hlt
      continuous_logLambertWExp.continuousOn fun t _ ↦ hdiff t
    have hdc : deriv logLambertWExp x₀ < deriv logLambertWExp c := hanti hc.2
    have hsub_neg : x₀ - x > 0 := sub_pos.mpr hlt
    rw [hg₀] at hslope
    have h1 : (y₀ - logLambertWExp x) / (x₀ - x) > 1 / (1 + Real.exp y₀) := by linarith
    rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) hsub_neg] at h1
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith
  · simp [hg₀]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope logLambertWExp (deriv logLambertWExp) hgt
      continuous_logLambertWExp.continuousOn fun t _ ↦ hdiff t
    have hdc : deriv logLambertWExp c < deriv logLambertWExp x₀ := hanti hc.1
    have hsub_pos : 0 < x - x₀ := sub_pos.mpr hgt
    rw [hg₀] at hslope
    have h1 : (logLambertWExp x - y₀) / (x - x₀) < 1 / (1 + Real.exp y₀) := by linarith
    rw [div_lt_div_iff₀ hsub_pos (by positivity)] at h1
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith

/-- Uniform global accuracy of the piecewise initial estimate: for every $x \in \mathbb{R}$,
$|y_0(x) - g(x)| \le \frac{8}{25} = 0.32$. -/
theorem abs_initialEstimate_sub_logLambertWExp_le (x : ℝ) :
    |initialEstimate x - logLambertWExp x| ≤ 8 / 25 := by
  rcases le_total x (-Real.exp 1) with hx_le | hx_ge1
  · obtain ⟨hpos, hlt⟩ := initialEstimate_sub_logLambertWExp_of_le_neg_exp hx_le
    rw [abs_of_pos hpos]
    exact (hlt.trans exp_neg_exp_one_lt).le
  rcases le_total (Real.exp 1) x with hx_ge2 | hx_le2
  · obtain ⟨hnonneg, hle⟩ := initialEstimate_sub_logLambertWExp_of_ge_exp hx_ge2
    rw [abs_of_nonneg hnonneg]
    exact hle.trans log_one_add_exp_neg_one_lt.le
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hy₀_eq : initialEstimate x = midInterp x := by
    rcases eq_or_lt_of_le hx_ge1 with rfl | hx₁
    · rw [initialEstimate_neg_exp, midInterp_neg_exp]
    · rcases eq_or_lt_of_le hx_le2 with rfl | hx₂
      · rw [initialEstimate_exp, midInterp_exp]
      · rw [initialEstimate_of_mem_Ioo hx₁ hx₂]
        rfl
  rw [hy₀_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have htan := logLambertWExp_le_tangent (-3 / 4 : ℝ) x
    obtain ⟨h34_lo, h34_hi⟩ := exp_three_quarters_bounds
    have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_hi : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
    have hexp_neg34 : Real.exp (-3 / 4 : ℝ) = (Real.exp (3 / 4))⁻¹ := by
      rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.exp_neg]
    have hinv_lo : (100 / 212 : ℝ) < Real.exp (-3 / 4 : ℝ) := by
      rw [hexp_neg34, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      norm_num at h34_hi ⊢
      exact h34_hi
    have hinv_hi : Real.exp (-3 / 4 : ℝ) < 1000 / 2116 := by
      rw [hexp_neg34, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at h34_lo ⊢
      exact h34_lo
    set u : ℝ := Real.exp (-3 / 4 : ℝ)
    have h1u_pos : 0 < 1 + u := by linarith
    set t : ℝ := (x + Real.exp 1) / (2 * Real.exp 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hx_comb : x = (1 - t) * (-Real.exp 1) + t * Real.exp 1 := by
      dsimp [t]
      field_simp [he_pos.ne']
      ring
    have hmid_comb : midInterp x = (1 - t) * (-Real.exp 1) + t * 1 := by
      simp only [midInterp]
      dsimp [t]
      ring
    have hend0 : (-3 / 4 + (-Real.exp 1 - (-3 / 4 + u)) / (1 + u)) - (-Real.exp 1) ≤ 8 / 25 := by
      by_contra h
      push Not at h
      field_simp [h1u_pos.ne'] at h
      nlinarith
    have hend1 : (-3 / 4 + (Real.exp 1 - (-3 / 4 + u)) / (1 + u)) - 1 ≤ 8 / 25 := by
      by_contra h
      push Not at h
      field_simp [h1u_pos.ne'] at h
      nlinarith
    have haff : (-3 / 4 + (x - (-3 / 4 + u)) / (1 + u)) - midInterp x =
        (1 - t) * ((-3 / 4 + (-Real.exp 1 - (-3 / 4 + u)) / (1 + u)) - (-Real.exp 1)) +
        t * ((-3 / 4 + (Real.exp 1 - (-3 / 4 + u)) / (1 + u)) - 1) := by
      rw [hmid_comb, hx_comb]
      field_simp [h1u_pos.ne']
      ring
    have hbound : (-3 / 4 + (x - (-3 / 4 + u)) / (1 + u)) - midInterp x ≤ 8 / 25 := by
      rw [haff]
      nlinarith
    linarith
  · set t : ℝ := (x + Real.exp 1) / (2 * Real.exp 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hx_comb : x = (1 - t) * (-Real.exp 1) + t * Real.exp 1 := by
      dsimp [t]
      field_simp [he_pos.ne']
      ring
    have hmid_comb : midInterp x = (1 - t) * (-Real.exp 1) + t * 1 := by
      simp only [midInterp]
      dsimp [t]
      ring
    have hg_conc : (1 - t) * logLambertWExp (-Real.exp 1) + t * logLambertWExp (Real.exp 1) ≤
        logLambertWExp x := by
      rw [hx_comb]
      exact strictConcaveOn_logLambertWExp.concaveOn.2 (mem_univ _) (mem_univ _)
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hleft : -Real.exp 1 - logLambertWExp (-Real.exp 1) ≤ 8 / 25 := by
      have h := (initialEstimate_sub_logLambertWExp_of_le_neg_exp (le_refl (-Real.exp 1))).2
      rw [initialEstimate_neg_exp] at h
      exact (h.trans exp_neg_exp_one_lt).le
    have hright : 1 - logLambertWExp (Real.exp 1) ≤ 8 / 25 := by
      have h := (initialEstimate_sub_logLambertWExp_of_ge_exp (le_refl (Real.exp 1))).2
      rw [initialEstimate_exp] at h
      exact h.trans log_one_add_exp_neg_one_lt.le
    rw [hmid_comb]
    nlinarith

end Papers.arxiv_1504_01964
