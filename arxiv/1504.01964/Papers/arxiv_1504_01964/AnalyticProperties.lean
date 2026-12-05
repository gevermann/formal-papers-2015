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

public import Papers.arxiv_1504_01964.ImplicitModel
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Calculus, Convexity, Contracting Property, and Asymptotics of $g(x) = \log(W_0(e^x))$

Formalizes the first and second derivatives, strict monotonicity, strict concavity, global
contraction (1-Lipschitz) bound $0 < g'(x) < 1$ and $|g(x_1) - g(x_2)| \le |x_1 - x_2|$, and
the asymptotic behaviors $g(x) - x \to 0$ as $x \to -\infty$ and $g(x) - \log x \to 0$ as
$x \to +\infty$, together with quantitative error enclosures for the coarse approximations.

## Main declarations

* `Papers.arxiv_1504_01964.hasStrictDerivAt_logLambertWExp`,
  `Papers.arxiv_1504_01964.hasDerivAt_logLambertWExp`,
  `Papers.arxiv_1504_01964.deriv_logLambertWExp`: first derivative formula
  $g'(x) = \frac{1}{1 + e^{g(x)}} > 0$.
* `Papers.arxiv_1504_01964.hasDerivAt_deriv_logLambertWExp`,
  `Papers.arxiv_1504_01964.second_deriv_logLambertWExp`: second derivative formula
  $g''(x) = -\frac{e^{g(x)} g'(x)}{(1 + e^{g(x)})^2} < 0$.
* `Papers.arxiv_1504_01964.strictMono_logLambertWExp`,
  `Papers.arxiv_1504_01964.strictConcaveOn_logLambertWExp`: strict monotonicity and strict
  concavity (curving downward) on $\mathbb{R}$.
* `Papers.arxiv_1504_01964.deriv_logLambertWExp_pos`,
  `Papers.arxiv_1504_01964.deriv_logLambertWExp_lt_one`,
  `Papers.arxiv_1504_01964.lipschitzWith_one_logLambertWExp`,
  `Papers.arxiv_1504_01964.abs_logLambertWExp_sub_le`,
  `Papers.arxiv_1504_01964.abs_logLambertWExp_sub_lt`: Kuki's global contraction property
  $|g'(x)| < 1$ and $|g(x_1) - g(x_2)| < |x_1 - x_2|$ (for $x_1 \neq x_2$).
* `Papers.arxiv_1504_01964.logLambertWExp_lt_self`,
  `Papers.arxiv_1504_01964.logLambertWExp_lt_log`,
  `Papers.arxiv_1504_01964.tendsto_logLambertWExp_sub_atBot`,
  `Papers.arxiv_1504_01964.tendsto_logLambertWExp_sub_log_atTop`,
  `Papers.arxiv_1504_01964.isEquivalent_logLambertWExp_id_atBot`,
  `Papers.arxiv_1504_01964.isEquivalent_logLambertWExp_log_atTop`: asymptotic behavior for
  $x \ll 0$ and $x \gg 0$.

## Source correspondence

* `robust-lamw-approx.tex` (`arXiv:1504.01964v1`):
  - Section 2 (derivatives, monotonicity, concavity): `hasDerivAt_logLambertWExp`,
    `deriv_logLambertWExp`, `hasDerivAt_deriv_logLambertWExp`, `second_deriv_logLambertWExp`,
    `strictMono_logLambertWExp`, `strictConcaveOn_logLambertWExp`.
  - Section 2 (asymptotics for $x \ll 0$ and $x \gg 0$, smooth corner):
    `tendsto_logLambertWExp_sub_atBot`, `tendsto_logLambertWExp_sub_log_atTop`,
    `isEquivalent_logLambertWExp_id_atBot`, `isEquivalent_logLambertWExp_log_atTop`,
    `tendsto_logLambertWExp_atBot`, `tendsto_logLambertWExp_atTop`, `logLambertWExp_lt_self`,
    `logLambertWExp_lt_log`.
  - Section 3 (Kuki contraction property $|\Delta g(x)| \le |\Delta x|$, $|g'(x)| \le 1$):
    `deriv_logLambertWExp_pos`, `deriv_logLambertWExp_lt_one`, `abs_deriv_logLambertWExp_lt_one`,
    `lipschitzWith_one_logLambertWExp`, `abs_logLambertWExp_sub_le`, `abs_logLambertWExp_sub_lt`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_1504_01964

/-! ### First and second derivatives -/

/-- Strict differentiability of $g(x) = \log(W_0(e^x))$ everywhere on $\mathbb{R}$ with
derivative $g'(x) = \frac{1}{1 + e^{g(x)}}$. -/
theorem hasStrictDerivAt_logLambertWExp (x : ℝ) :
    HasStrictDerivAt logLambertWExp ((1 + Real.exp (logLambertWExp x))⁻¹) x := by
  set y : ℝ := logLambertWExp x
  have h1 : Real.exp y > 0 := Real.exp_pos y
  have hden : 1 + Real.exp y ≠ 0 := by linarith
  have hadd : HasStrictDerivAt (fun t : ℝ ↦ t + Real.exp t) (1 + Real.exp y) y :=
    (hasStrictDerivAt_id y).add (Real.hasStrictDerivAt_exp y)
  have hfg : ∀ᶠ z in 𝓝 x, logLambertWExp z + Real.exp (logLambertWExp z) = z :=
    Eventually.of_forall logLambertWExp_add_exp
  exact hadd.of_local_left_inverse continuous_logLambertWExp.continuousAt hden hfg

/-- Differentiability of $g(x) = \log(W_0(e^x))$ everywhere on $\mathbb{R}$ with
derivative $g'(x) = \frac{1}{1 + e^{g(x)}}$. -/
theorem hasDerivAt_logLambertWExp (x : ℝ) :
    HasDerivAt logLambertWExp ((1 + Real.exp (logLambertWExp x))⁻¹) x :=
  (hasStrictDerivAt_logLambertWExp x).hasDerivAt

/-- First derivative formula $g'(x) = \frac{1}{1 + e^{g(x)}}$ for all $x \in \mathbb{R}$. -/
theorem deriv_logLambertWExp (x : ℝ) :
    deriv logLambertWExp x = 1 / (1 + Real.exp (logLambertWExp x)) := by
  rw [(hasDerivAt_logLambertWExp x).deriv, one_div]

/-- Positivity of the first derivative: $0 < g'(x)$ for all $x \in \mathbb{R}$. -/
theorem deriv_logLambertWExp_pos (x : ℝ) : 0 < deriv logLambertWExp x := by
  rw [deriv_logLambertWExp]
  have hexp : 0 < Real.exp (logLambertWExp x) := Real.exp_pos _
  positivity

/-- Upper bound on the first derivative: $g'(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem deriv_logLambertWExp_lt_one (x : ℝ) : deriv logLambertWExp x < 1 := by
  rw [deriv_logLambertWExp, div_lt_one (by linarith [Real.exp_pos (logLambertWExp x)])]
  linarith [Real.exp_pos (logLambertWExp x)]

/-- Kuki's derivative bound $|g'(x)| < 1$ (and hence $|g'(x)| \le 1$) for all $x \in \mathbb{R}$. -/
theorem abs_deriv_logLambertWExp_lt_one (x : ℝ) : |deriv logLambertWExp x| < 1 := by
  rw [abs_of_pos (deriv_logLambertWExp_pos x)]
  exact deriv_logLambertWExp_lt_one x

/-- Second derivative formula: $g'$ is differentiable on $\mathbb{R}$ with derivative
$g''(x) = -\frac{e^{g(x)} g'(x)}{(1 + e^{g(x)})^2} = -\frac{e^{g(x)}}{(1 + e^{g(x)})^3}$. -/
theorem hasDerivAt_deriv_logLambertWExp (x : ℝ) :
    HasDerivAt (deriv logLambertWExp)
      (-(Real.exp (logLambertWExp x) * deriv logLambertWExp x) /
        (1 + Real.exp (logLambertWExp x)) ^ 2) x := by
  have heq : deriv logLambertWExp = fun t ↦ (1 + Real.exp (logLambertWExp t))⁻¹ :=
    funext fun t ↦ by rw [deriv_logLambertWExp, one_div]
  rw [heq]
  have hden : 1 + Real.exp (logLambertWExp x) ≠ 0 := by
    linarith [Real.exp_pos (logLambertWExp x)]
  have hexp : HasDerivAt (fun t ↦ 1 + Real.exp (logLambertWExp t))
      (Real.exp (logLambertWExp x) * (1 + Real.exp (logLambertWExp x))⁻¹) x :=
    ((Real.hasDerivAt_exp (logLambertWExp x)).comp x (hasDerivAt_logLambertWExp x)).const_add 1
  exact hexp.inv hden

/-- Second derivative identity $g''(x) = -\frac{e^{g(x)} g'(x)}{(1 + e^{g(x)})^2}$ for all
$x \in \mathbb{R}$. -/
theorem second_deriv_logLambertWExp (x : ℝ) :
    deriv (deriv logLambertWExp) x =
      -(Real.exp (logLambertWExp x) * deriv logLambertWExp x) /
        (1 + Real.exp (logLambertWExp x)) ^ 2 :=
  (hasDerivAt_deriv_logLambertWExp x).deriv

/-- Strict negativity of the second derivative: $g''(x) < 0$ for all $x \in \mathbb{R}$. -/
theorem second_deriv_logLambertWExp_neg (x : ℝ) : deriv (deriv logLambertWExp) x < 0 := by
  rw [second_deriv_logLambertWExp]
  have h1 : 0 < Real.exp (logLambertWExp x) := Real.exp_pos _
  have h2 : 0 < deriv logLambertWExp x := deriv_logLambertWExp_pos x
  have h3 : 0 < (1 + Real.exp (logLambertWExp x)) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos h1 h2)) h3

/-! ### Monotonicity, concavity, and Kuki contraction property -/

/-- The function $g(x) = \log(W_0(e^x))$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_logLambertWExp : StrictMono logLambertWExp := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  exact deriv_logLambertWExp_pos x

/-- The function $g(x) = \log(W_0(e^x))$ is strictly concave on $\mathbb{R}$ (curves downward). -/
theorem strictConcaveOn_logLambertWExp : StrictConcaveOn ℝ univ logLambertWExp := by
  refine strictConcaveOn_of_deriv2_neg' convex_univ continuous_logLambertWExp.continuousOn ?_
  intro x _
  exact second_deriv_logLambertWExp_neg x

/-- Global 1-Lipschitz (contraction) property of $g$: `LipschitzWith 1 logLambertWExp`. -/
theorem lipschitzWith_one_logLambertWExp : LipschitzWith 1 logLambertWExp := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_logLambertWExp x).differentiableAt)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
  exact (abs_deriv_logLambertWExp_lt_one x).le

/-- Kuki's contraction inequality: $|g(x_1) - g(x_2)| \le |x_1 - x_2|$ for all
$x_1, x_2 \in \mathbb{R}$. -/
theorem abs_logLambertWExp_sub_le (x₁ x₂ : ℝ) :
    |logLambertWExp x₁ - logLambertWExp x₂| ≤ |x₁ - x₂| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    lipschitzWith_one_logLambertWExp.dist_le_mul x₁ x₂

/-- Strict contraction inequality: $|g(x_1) - g(x_2)| < |x_1 - x_2|$ whenever $x_1 \neq x_2$. -/
theorem abs_logLambertWExp_sub_lt {x₁ x₂ : ℝ} (h : x₁ ≠ x₂) :
    |logLambertWExp x₁ - logLambertWExp x₂| < |x₁ - x₂| := by
  wlog hlt : x₁ < x₂ generalizing x₁ x₂
  · have hlt' : x₂ < x₁ := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simpa only [abs_sub_comm] using this h.symm hlt'
  have hdiff : ∀ t ∈ Icc x₁ x₂, HasDerivAt logLambertWExp (deriv logLambertWExp t) t :=
    fun t _ ↦ by
      rw [deriv_logLambertWExp, one_div]
      exact hasDerivAt_logLambertWExp t
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope logLambertWExp (deriv logLambertWExp) hlt
    continuous_logLambertWExp.continuousOn fun t ht ↦ hdiff t (Ioo_subset_Icc_self ht)
  have hslope : (logLambertWExp x₂ - logLambertWExp x₁) / (x₂ - x₁) = deriv logLambertWExp c :=
    hc.symm
  have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
  have hderiv_pos := deriv_logLambertWExp_pos c
  have hderiv_lt := deriv_logLambertWExp_lt_one c
  have hg_lt : logLambertWExp x₁ < logLambertWExp x₂ := strictMono_logLambertWExp hlt
  rw [abs_sub_comm x₁ x₂, abs_sub_comm (logLambertWExp x₁) (logLambertWExp x₂),
    abs_of_pos (sub_pos.mpr hg_lt), abs_of_pos hpos, ← div_lt_one hpos, hslope]
  exact hderiv_lt

/-! ### Global bounds and asymptotic behaviors at `±∞` -/

/-- For every $x \in \mathbb{R}$, $g(x) < x$ (with $x - g(x) = e^{g(x)} > 0$). -/
theorem logLambertWExp_lt_self (x : ℝ) : logLambertWExp x < x := by
  linarith [logLambertWExp_add_exp x, Real.exp_pos (logLambertWExp x)]

/-- For every $x > 0$, $g(x) < \log x$ (with $\log x - g(x) = \log(1 + g(x) e^{-g(x)}) > 0$ for
$x > 1$). More generally, for $x \ge 1$, $0 \le g(x) < \log x$ for $x > 1$. -/
theorem logLambertWExp_lt_log {x : ℝ} (hx : 1 < x) : logLambertWExp x < Real.log x := by
  have hgpos : 0 < logLambertWExp x := by
    rw [← logLambertWExp_one]
    exact strictMono_logLambertWExp hx
  have hexp : Real.exp (logLambertWExp x) < x := by
    linarith [logLambertWExp_add_exp x]
  exact (Real.log_lt_log (Real.exp_pos _) hexp).trans_eq' (Real.log_exp (logLambertWExp x))

/-- For every $x \ge 1$, $g(x) \ge 0$ and $\log x - g(x) \le g(x) e^{-g(x)} \le e^{-1}$. -/
theorem log_sub_logLambertWExp_le_exp_neg_one {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - logLambertWExp x ≤ Real.exp (-1) := by
  set y : ℝ := logLambertWExp x
  have hy_nonneg : 0 ≤ y := by
    rw [← logLambertWExp_one]
    exact strictMono_logLambertWExp.monotone hx
  have hx_eq : x = Real.exp y * (1 + y * Real.exp (-y)) := by
    have he := logLambertWExp_add_exp x
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos y).ne']
    linarith
  have h1pos : 0 < 1 + y * Real.exp (-y) := by positivity
  have hlog : Real.log x = y + Real.log (1 + y * Real.exp (-y)) := by
    rw [hx_eq, Real.log_mul (Real.exp_ne_zero y) h1pos.ne', Real.log_exp]
  have hle1 : Real.log (1 + y * Real.exp (-y)) ≤ y * Real.exp (-y) := by
    linarith [Real.log_le_sub_one_of_pos h1pos]
  have hle2 : y * Real.exp (-y) ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one y
  linarith

/-- As $x \to -\infty$, $g(x) \to -\infty$. -/
theorem tendsto_logLambertWExp_atBot : Tendsto logLambertWExp atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro M
  exact ⟨M, fun x hx ↦ (logLambertWExp_lt_self x).le.trans hx⟩

/-- As $x \to +\infty$, $g(x) \to +\infty$. -/
theorem tendsto_logLambertWExp_atTop : Tendsto logLambertWExp atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M + Real.exp M, fun x hx ↦ ?_⟩
  rw [← logLambertWExp_add_exp_self M]
  exact strictMono_logLambertWExp.monotone hx

/-- As $x \to -\infty$, $g(x) - x = -e^{g(x)} \to 0$: $g(x)$ behaves like $x$ for $x \ll 0$. -/
theorem tendsto_logLambertWExp_sub_atBot :
    Tendsto (fun x : ℝ ↦ logLambertWExp x - x) atBot (𝓝 0) := by
  have heq : (fun x : ℝ ↦ logLambertWExp x - x) = fun x ↦ -Real.exp (logLambertWExp x) := by
    ext x
    linarith [logLambertWExp_add_exp x]
  rw [heq]
  simpa using (Real.tendsto_exp_atBot.comp tendsto_logLambertWExp_atBot).neg

/-- Asymptotic equivalence $g(x) \sim x$ as $x \to -\infty$. -/
theorem isEquivalent_logLambertWExp_id_atBot :
    logLambertWExp ~[atBot] id := by
  rw [isEquivalent_iff_exists_eq_mul]
  refine ⟨fun x ↦ if x = 0 then 1 else logLambertWExp x / x, ?_, ?_⟩
  · have hdiv : Tendsto (fun x : ℝ ↦ logLambertWExp x / x) atBot (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (logLambertWExp x - x) / x) atBot (𝓝 0) :=
        tendsto_logLambertWExp_sub_atBot.div_atBot tendsto_id
      have hadd : Tendsto (fun x : ℝ ↦ 1 + (logLambertWExp x - x) / x) atBot (𝓝 1) := by
        simpa using tendsto_const_nhds.add h1
      refine hadd.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      field_simp [hx.ne]
      ring
    refine hdiv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp [hx.ne]
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp [hx.ne]

/-- As $x \to +\infty$, $g(x) - \log x \to 0$: $g(x)$ behaves like $\log x$ for $x \gg 0$. -/
theorem tendsto_logLambertWExp_sub_log_atTop :
    Tendsto (fun x : ℝ ↦ logLambertWExp x - Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ logLambertWExp x * Real.exp (-logLambertWExp x)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun y : ℝ ↦ (4 : ℝ) / y) atTop (𝓝 0))
        ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        exact mul_nonneg hy.le (Real.exp_pos _).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hhalf : y / 2 ≤ Real.exp (y / 2) := by
          linarith [Real.add_one_le_exp (y / 2)]
        have hexp_ge : y ^ 2 / 4 ≤ Real.exp y := by
          have hsq : (y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := by nlinarith
          have hexp_sq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
            rw [sq, ← Real.exp_add]
            ring_nf
          linarith
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos y) hy]
        nlinarith
    exact hmul.comp tendsto_logLambertWExp_atTop
  have h2 : Tendsto (fun x : ℝ ↦ -Real.log (1 + logLambertWExp x * Real.exp (-logLambertWExp x)))
      atTop (𝓝 0) := by
    have hadd : Tendsto (fun x : ℝ ↦ 1 + logLambertWExp x * Real.exp (-logLambertWExp x))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add h1
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
    simpa [Function.comp_def, Real.log_one] using hlog.neg
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  set y : ℝ := logLambertWExp x
  have hy : 0 ≤ y := by
    rw [← logLambertWExp_one]
    exact strictMono_logLambertWExp.monotone hx
  have hx_eq : x = Real.exp y * (1 + y * Real.exp (-y)) := by
    have he := logLambertWExp_add_exp x
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos y).ne']
    linarith
  have h1pos : 0 < 1 + y * Real.exp (-y) := by positivity
  have hlog : Real.log x = y + Real.log (1 + y * Real.exp (-y)) := by
    rw [hx_eq, Real.log_mul (Real.exp_ne_zero y) h1pos.ne', Real.log_exp]
  linarith

/-- Asymptotic equivalence $g(x) \sim \log x$ as $x \to +\infty$. -/
theorem isEquivalent_logLambertWExp_log_atTop :
    logLambertWExp ~[atTop] Real.log := by
  rw [isEquivalent_iff_exists_eq_mul]
  refine ⟨fun x ↦ if Real.log x = 0 then 1 else logLambertWExp x / Real.log x, ?_, ?_⟩
  · have hdiv : Tendsto (fun x : ℝ ↦ logLambertWExp x / Real.log x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (logLambertWExp x - Real.log x) / Real.log x) atTop (𝓝 0) :=
        tendsto_logLambertWExp_sub_log_atTop.div_atTop Real.tendsto_log_atTop
      have hadd : Tendsto (fun x : ℝ ↦ 1 + (logLambertWExp x - Real.log x) / Real.log x)
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h1
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      field_simp [hlog]
      ring
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    split_ifs with hzero
    · exact absurd hzero hlog
    · rfl
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    dsimp [Pi.mul_apply]
    split_ifs with hzero
    · exact absurd hzero hlog
    · exact (div_mul_cancel₀ _ hlog).symm

/-- As $x \to -\infty$, the derivative $g'(x) = \frac{1}{1 + e^{g(x)}}$ tends to $1$. -/
theorem tendsto_deriv_logLambertWExp_atBot :
    Tendsto (deriv logLambertWExp) atBot (𝓝 1) := by
  have heq : deriv logLambertWExp = fun x : ℝ ↦ (1 + Real.exp (logLambertWExp x))⁻¹ := by
    ext x
    rw [deriv_logLambertWExp, one_div]
  rw [heq]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (logLambertWExp x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_logLambertWExp_atBot
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (logLambertWExp x)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp
  simpa using hden.inv₀ one_ne_zero

/-- As $x \to +\infty$, the derivative $g'(x) = \frac{1}{1 + e^{g(x)}}$ tends to $0$. -/
theorem tendsto_deriv_logLambertWExp_atTop :
    Tendsto (deriv logLambertWExp) atTop (𝓝 0) := by
  have heq : deriv logLambertWExp = fun x : ℝ ↦ (1 + Real.exp (logLambertWExp x))⁻¹ := by
    ext x
    rw [deriv_logLambertWExp, one_div]
  rw [heq]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (logLambertWExp x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_logLambertWExp_atTop
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (logLambertWExp x)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 hexp
  exact tendsto_inv_atTop_zero.comp hden

end Papers.arxiv_1504_01964
