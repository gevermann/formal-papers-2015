module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. El-Damcese, Abdelfattah Mustafa, B.
   S. El-Desouky, M. E. Mustafa, "The Odd Generalized Exponential Gompertz Distribution",
   arXiv:1507.06400, https://arxiv.org/abs/1507.06400. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1507_06400.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Odd Generalized Exponential Gompertz Distribution: Maximum Likelihood Estimation

This module formalizes maximum likelihood estimation for the Odd Generalized Exponential Gompertz
($\mathrm{OGE\text{-}G}$) distribution introduced by El-Damcese, Mustafa, El-Desouky, and Mustafa
(`arXiv:1507.06400`).

For a sample $x_1, \dots, x_n > 0$ (`x : Fin n → ℝ`) and positive parameters
$\alpha, \lambda, c, \beta > 0$, we define the sample likelihood $\mathcal{L}$, log-likelihood $L$,
score vector components, closed-form profile estimator $\hat{\beta}(\alpha, \lambda, c)$, and
reduced normal equation residuals.

## Main definitions

* `Papers.arxiv_1507_06400.ogeGLikelihood` and `Papers.arxiv_1507_06400.ogeGLogLikelihood` —
  sample likelihood and log-likelihood functions;
* `Papers.arxiv_1507_06400.ogeGTau`, `Papers.arxiv_1507_06400.ogeGScoreBeta`,
  `Papers.arxiv_1507_06400.ogeGScoreAlpha`, `Papers.arxiv_1507_06400.ogeGScoreLam`, and
  `Papers.arxiv_1507_06400.ogeGScoreC` — partial derivative score components of the
  log-likelihood with respect to $\beta, \alpha, \lambda, c$;
* `Papers.arxiv_1507_06400.ogeGBetaHat`, `Papers.arxiv_1507_06400.ogeGReducedAlphaEq`,
  `Papers.arxiv_1507_06400.ogeGReducedLamEq`, and `Papers.arxiv_1507_06400.ogeGReducedCEq` —
  closed-form profile MLE for $\beta$ and the reduced three-parameter normal equation residuals;
* `Papers.arxiv_1507_06400.ogeGScoreCPaper` and
  `Papers.arxiv_1507_06400.ogeGReducedLamEqPaper` — printed source expressions for the
  $c$-score and reduced $\lambda$-equation.

## Main results

* `Papers.arxiv_1507_06400.ogeGLikelihood_pos`,
  `Papers.arxiv_1507_06400.log_ogeGLikelihood_eq`, and
  `Papers.arxiv_1507_06400.exp_ogeGLogLikelihood_eq` — positivity of the likelihood and
  logarithm/exponential correspondence with `ogeGLogLikelihood`;
* `Papers.arxiv_1507_06400.hasDerivAt_ogeGLogLikelihood_beta`,
  `Papers.arxiv_1507_06400.hasDerivAt_ogeGLogLikelihood_alpha`,
  `Papers.arxiv_1507_06400.hasDerivAt_ogeGLogLikelihood_lam`, and
  `Papers.arxiv_1507_06400.hasDerivAt_ogeGLogLikelihood_c` (with `deriv_*` corollaries) —
  exact partial derivative identities across the positive parameter octant;
* `Papers.arxiv_1507_06400.ogeGBetaHat_pos`,
  `Papers.arxiv_1507_06400.ogeGScoreBeta_eq_zero_iff`, and
  `Papers.arxiv_1507_06400.ogeGNormalEqs_iff_reduced` — positivity of $\hat{\beta}$ and
  equivalence of the four normal equations with $\beta = \hat{\beta}$ and the reduced system;
* `Papers.arxiv_1507_06400.ogeGScoreCPaper_ne_deriv` and
  `Papers.arxiv_1507_06400.ogeGReducedLamEqPaper_ne` — counterexamples to two printed formulas.

## Source correspondence and errata

* Sample indexing: sums over the sample are indexed by `i : Fin n` with observation `x i` in every
  term, standardizing the source's inconsistent index limits and unindexed `x` in logarithmic and
  denominator terms.
* Printed $c$-score sign: differentiating $(\lambda / c) \sum_i (e^{c x_i} - 1)$ with respect to
  $c$ produces $+\sum_i \tau(x_i, \lambda, c)$ (`ogeGScoreC`), whereas the source prints
  $-\sum_i \tau(x_i, \lambda, c)$ (`ogeGScoreCPaper`). `ogeGScoreCPaper_ne_deriv` shows that the
  printed expression differs from $\partial L / \partial c$ at $n = 1, x_0 = 1$,
  $\alpha = \lambda = c = \beta = 1$.
* Printed reduced $\lambda$-equation: substituting $\beta = \hat{\beta}$ into the $\lambda$-score
  retains $(1/c) \sum_i (e^{c x_i} - 1)$ (`ogeGReducedLamEq`), whereas the source prints
  $(1/\hat{c}) \sum_i (e^{(\hat{\lambda}/\hat{c})(e^{\hat{c} x_i} - 1)} - 1)$
  (`ogeGReducedLamEqPaper`). `ogeGReducedLamEqPaper_ne` shows that the two expressions disagree at
  $n = 1, x_0 = 1, \alpha = 1, \lambda = 2, c = 1$.
-/

public section

noncomputable section

open Filter Real Set

namespace Papers.arxiv_1507_06400

variable {n : ℕ}

/-! ### Likelihood and Log-Likelihood -/

/-- Likelihood function of a sample `x : Fin n → ℝ` from the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGLikelihood (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  ∏ i : Fin n, ogeGPDFReal α lam c β (x i)

/-- Unfolding lemma for `ogeGLikelihood`. -/
theorem ogeGLikelihood_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGLikelihood x α lam c β = ∏ i : Fin n, ogeGPDFReal α lam c β (x i) := rfl

/-- Log-likelihood function of a sample `x : Fin n → ℝ` from the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGLogLikelihood (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  (n : ℝ) * Real.log α + (n : ℝ) * Real.log β + (n : ℝ) * Real.log lam + c * (∑ i, x i) +
    (lam / c) * (∑ i, (Real.exp (c * x i) - 1)) -
    α * (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) +
    (β - 1) * (∑ i, Real.log
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))))

/-- Unfolding lemma for `ogeGLogLikelihood`. -/
theorem ogeGLogLikelihood_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGLogLikelihood x α lam c β =
      (n : ℝ) * Real.log α + (n : ℝ) * Real.log β + (n : ℝ) * Real.log lam + c * (∑ i, x i) +
        (lam / c) * (∑ i, (Real.exp (c * x i) - 1)) -
        α * (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) +
        (β - 1) * (∑ i, Real.log
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))) :=
  rfl

private lemma exp_gompertz_sub_one_pos {lam c xi : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hxi : 0 < xi) :
    0 < Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1 := by
  have h1 : 0 < Real.exp (c * xi) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hxi))
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (div_pos hlam hc) h1))

private lemma one_sub_exp_ogeG_mem_Ioo_est {α lam c xi : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : 0 < c) (hxi : 0 < xi) :
    1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1)) ∈ Ioo 0 1 := by
  have hin : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1) :=
    mul_pos hα (exp_gompertz_sub_one_pos hlam hc hxi)
  have hexp : Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1)) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  exact ⟨sub_pos.mpr hexp.2, sub_lt_self 1 hexp.1⟩

/-- Everywhere, `ogeGLikelihood` is nonnegative. -/
theorem ogeGLikelihood_nonneg (x : Fin n → ℝ) (α lam c β : ℝ) :
    0 ≤ ogeGLikelihood x α lam c β := by
  rw [ogeGLikelihood_def]
  exact Finset.prod_nonneg fun i _ ↦ ogeGPDFReal_nonneg α lam c β (x i)

/-- At positive parameters and positive sample observations, `ogeGLikelihood` is strictly
positive. -/
theorem ogeGLikelihood_pos {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    0 < ogeGLikelihood x α lam c β := by
  rw [ogeGLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ ogeGPDFReal_pos hα hlam hc hβ (hx i)

private lemma log_ogeGPDFReal_eq {α lam c β xi : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hxi : 0 < xi) :
    Real.log (ogeGPDFReal α lam c β xi) =
      Real.log α + Real.log β + Real.log lam + c * xi +
        (lam / c) * (Real.exp (c * xi) - 1) -
        α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1) +
        (β - 1) * Real.log
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1))) := by
  rw [ogeGPDFReal_of_pos hα hlam hc hβ hxi]
  set E1 := Real.exp (c * xi)
  set E2 := Real.exp ((lam / c) * (E1 - 1))
  set E3 := Real.exp (-α * (E2 - 1))
  set D := 1 - E3
  have hD : 0 < D := (one_sub_exp_ogeG_mem_Ioo_est hα hlam hc hxi).1
  have h1 : α * β ≠ 0 := (mul_pos hα hβ).ne'
  have h2 : α * β * lam ≠ 0 := (mul_pos (mul_pos hα hβ) hlam).ne'
  have h3 : α * β * lam * E1 ≠ 0 := (mul_pos (mul_pos (mul_pos hα hβ) hlam) (Real.exp_pos _)).ne'
  have h4 : α * β * lam * E1 * E2 ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (mul_pos hα hβ) hlam) (Real.exp_pos _)) (Real.exp_pos _)).ne'
  have h5 : α * β * lam * E1 * E2 * E3 ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hα hβ) hlam) (Real.exp_pos _))
      (Real.exp_pos _)) (Real.exp_pos _)).ne'
  have h6 : D ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  rw [Real.log_mul h5 h6, Real.log_mul h4 (Real.exp_pos _).ne',
    Real.log_mul h3 (Real.exp_pos _).ne', Real.log_mul h2 (Real.exp_pos _).ne',
    Real.log_mul h1 hlam.ne', Real.log_mul hα.ne' hβ.ne',
    Real.log_exp, Real.log_exp, Real.log_exp, Real.log_rpow hD]
  ring

/-- At positive parameters and positive sample observations, the logarithm of `ogeGLikelihood`
equals `ogeGLogLikelihood`. -/
theorem log_ogeGLikelihood_eq {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    Real.log (ogeGLikelihood x α lam c β) = ogeGLogLikelihood x α lam c β := by
  rw [ogeGLikelihood_def, Real.log_prod fun i _ ↦ (ogeGPDFReal_pos hα hlam hc hβ (hx i)).ne',
    ogeGLogLikelihood_def]
  simp_rw [log_ogeGPDFReal_eq hα hlam hc hβ (hx _)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

/-- At positive parameters and positive sample observations, the exponential of `ogeGLogLikelihood`
recovers `ogeGLikelihood`. -/
theorem exp_ogeGLogLikelihood_eq {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    Real.exp (ogeGLogLikelihood x α lam c β) = ogeGLikelihood x α lam c β := by
  rw [← log_ogeGLikelihood_eq hα hlam hc hβ hx,
    Real.exp_log (ogeGLikelihood_pos hα hlam hc hβ hx)]

/-! ### Score Vector Components and Partial Derivatives -/

/-- Auxiliary sensitivity term $\tau(x_i, \lambda, c)$ appearing in the $c$-score equation. -/
@[expose] def ogeGTau (xi lam c : ℝ) : ℝ :=
  -(lam / c ^ 2) * (Real.exp (c * xi) - 1) + (lam / c) * xi * Real.exp (c * xi)

/-- Unfolding lemma for `ogeGTau`. -/
theorem ogeGTau_def (xi lam c : ℝ) :
    ogeGTau xi lam c =
      -(lam / c ^ 2) * (Real.exp (c * xi) - 1) + (lam / c) * xi * Real.exp (c * xi) := rfl

/-- Score component $\partial L / \partial \beta$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGScoreBeta (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  (n : ℝ) / β + ∑ i, Real.log
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))

/-- Unfolding lemma for `ogeGScoreBeta`. -/
theorem ogeGScoreBeta_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGScoreBeta x α lam c β = (n : ℝ) / β + ∑ i, Real.log
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) := rfl

/-- Score component $\partial L / \partial \alpha$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGScoreAlpha (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  (n : ℝ) / α - (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) -
    (β - 1) * ∑ i, (1 - Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
      (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGScoreAlpha`. -/
theorem ogeGScoreAlpha_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGScoreAlpha x α lam c β =
      (n : ℝ) / α - (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) -
        (β - 1) * ∑ i, (1 - Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

/-- Score component $\partial L / \partial \lambda$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGScoreLam (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  (n : ℝ) / lam + (1 / c) * (∑ i, (Real.exp (c * x i) - 1)) -
    (α / c) * (∑ i, (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
    (α * (β - 1) / c) * ∑ i,
      ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGScoreLam`. -/
theorem ogeGScoreLam_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGScoreLam x α lam c β =
      (n : ℝ) / lam + (1 / c) * (∑ i, (Real.exp (c * x i) - 1)) -
        (α / c) * (∑ i, (Real.exp (c * x i) - 1) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
        (α * (β - 1) / c) * ∑ i,
          ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
            (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

/-- Corrected score component $\partial L / \partial c$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGScoreC (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  (∑ i, x i) + (∑ i, ogeGTau (x i) lam c) -
    α * (∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
    (β - 1) * α * ∑ i,
      (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGScoreC`. -/
theorem ogeGScoreC_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGScoreC x α lam c β =
      (∑ i, x i) + (∑ i, ogeGTau (x i) lam c) -
        α * (∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
        (β - 1) * α * ∑ i,
          (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
            (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

/-- Printed $c$-score expression from the source paper, which carries a minus sign in front of
$\sum_i \tau(x_i, \lambda, c)$ instead of a plus sign. -/
@[expose] def ogeGScoreCPaper (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  (∑ i, x i) - (∑ i, ogeGTau (x i) lam c) -
    α * (∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
    (β - 1) * α * ∑ i,
      (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGScoreCPaper`. -/
theorem ogeGScoreCPaper_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGScoreCPaper x α lam c β =
      (∑ i, x i) - (∑ i, ogeGTau (x i) lam c) -
        α * (∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
        (β - 1) * α * ∑ i,
          (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
            (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

private lemma hasDerivAt_fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ :=
  (HasDerivAt.sum h).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (Finset.sum_apply t s f).symm)

private lemma hasDerivAt_log_one_sub_exp_neg {u : ℝ → ℝ} {u' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hpos : 0 < u t₀) :
    HasDerivAt (fun t ↦ Real.log (1 - Real.exp (-u t))) (u' / (Real.exp (u t₀) - 1)) t₀ := by
  have hexp_lt : Real.exp (-u t₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  have hne1 : 1 - Real.exp (-u t₀) ≠ 0 := (sub_pos.mpr hexp_lt).ne'
  have hne2 : Real.exp (u t₀) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
  refine ((hu.neg.exp.const_sub 1).log hne1).congr_deriv ?_
  change -(Real.exp (-u t₀) * -u') / (1 - Real.exp (-u t₀)) = u' / (Real.exp (u t₀) - 1)
  rw [Real.exp_neg]
  field_simp

/-- Partial derivative of `ogeGLogLikelihood` with respect to $\beta$ equals `ogeGScoreBeta`. -/
theorem hasDerivAt_ogeGLogLikelihood_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (_hα : 0 < α) (_hlam : 0 < lam) (_hc : 0 < c) (hβ : 0 < β) (_hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGLogLikelihood x α lam c t) (ogeGScoreBeta x α lam c β) β := by
  simp only [ogeGLogLikelihood_def]
  set C := (n : ℝ) * Real.log α
  set D := (n : ℝ) * Real.log lam
  set S1 := c * ∑ i, x i
  set S2 := (lam / c) * ∑ i, (Real.exp (c * x i) - 1)
  set S3 := α * ∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)
  set S4 := ∑ i, Real.log
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))
  have hlog : HasDerivAt (fun t ↦ (n : ℝ) * Real.log t) ((n : ℝ) * β⁻¹) β :=
    (Real.hasDerivAt_log hβ.ne').const_mul (n : ℝ)
  have hterm : HasDerivAt (fun t ↦ (t - 1) * S4) (1 * S4) β :=
    ((hasDerivAt_id β).sub_const 1).mul_const S4
  have htot := ((((((hasDerivAt_const β C).add hlog).add_const D).add_const S1).add_const
    S2).sub_const S3).add hterm
  refine htot.congr_deriv ?_
  rw [ogeGScoreBeta_def]
  ring

/-- `deriv` form of `hasDerivAt_ogeGLogLikelihood_beta`. -/
theorem deriv_ogeGLogLikelihood_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGLogLikelihood x α lam c t) β = ogeGScoreBeta x α lam c β :=
  (hasDerivAt_ogeGLogLikelihood_beta hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGLogLikelihood` with respect to $\alpha$ equals `ogeGScoreAlpha`. -/
theorem hasDerivAt_ogeGLogLikelihood_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGLogLikelihood x t lam c β) (ogeGScoreAlpha x α lam c β) α := by
  simp only [ogeGLogLikelihood_def]
  set w : Fin n → ℝ := fun i ↦ Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1
  have hw_pos : ∀ i, 0 < w i := fun i ↦ exp_gompertz_sub_one_pos hlam hc (hx i)
  have hlog : HasDerivAt (fun t ↦ (n : ℝ) * Real.log t) ((n : ℝ) * α⁻¹) α :=
    (Real.hasDerivAt_log hα.ne').const_mul (n : ℝ)
  have hlin : HasDerivAt (fun t ↦ t * ∑ i, w i) (1 * ∑ i, w i) α :=
    (hasDerivAt_id α).mul_const _
  have hsum_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t ↦ Real.log (1 - Real.exp (-t * w i)))
        (w i / (Real.exp (α * w i) - 1)) α := by
    intro i _
    have hu : HasDerivAt (fun t ↦ t * w i) (1 * w i) α := (hasDerivAt_id α).mul_const (w i)
    simpa [neg_mul, one_mul] using hasDerivAt_log_one_sub_exp_neg hu (mul_pos hα (hw_pos i))
  have hsum : HasDerivAt
      (fun t ↦ (β - 1) * ∑ i, Real.log (1 - Real.exp (-t * w i)))
      ((β - 1) * ∑ i, w i / (Real.exp (α * w i) - 1)) α :=
    (hasDerivAt_fun_sum hsum_terms).const_mul (β - 1)
  have htot := ((((((hlog.add_const ((n : ℝ) * Real.log β)).add_const
    ((n : ℝ) * Real.log lam)).add_const (c * ∑ i, x i)).add_const
    ((lam / c) * ∑ i, (Real.exp (c * x i) - 1))).sub hlin).add hsum)
  refine htot.congr_deriv ?_
  rw [ogeGScoreAlpha_def]
  have hneg : (∑ i, w i / (Real.exp (α * w i) - 1)) =
      -∑ i, (1 - (w i + 1)) / (Real.exp (α * w i) - 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [w, sub_add_cancel] at hneg ⊢
  rw [hneg]
  ring

/-- `deriv` form of `hasDerivAt_ogeGLogLikelihood_alpha`. -/
theorem deriv_ogeGLogLikelihood_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGLogLikelihood x t lam c β) α = ogeGScoreAlpha x α lam c β :=
  (hasDerivAt_ogeGLogLikelihood_alpha hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGLogLikelihood` with respect to $\lambda$ equals `ogeGScoreLam`. -/
theorem hasDerivAt_ogeGLogLikelihood_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGLogLikelihood x α t c β) (ogeGScoreLam x α lam c β) lam := by
  simp only [ogeGLogLikelihood_def]
  set u : Fin n → ℝ := fun i ↦ Real.exp (c * x i) - 1
  have hlog : HasDerivAt (fun t ↦ (n : ℝ) * Real.log t) ((n : ℝ) * lam⁻¹) lam :=
    (Real.hasDerivAt_log hlam.ne').const_mul (n : ℝ)
  have hlin : HasDerivAt (fun t ↦ (t / c) * ∑ i, u i) ((1 / c) * ∑ i, u i) lam := by
    simpa using ((hasDerivAt_id lam).div_const c).mul_const (∑ i, u i)
  have hw : ∀ i, HasDerivAt (fun t ↦ Real.exp ((t / c) * u i) - 1)
      (Real.exp ((lam / c) * u i) * ((1 / c) * u i)) lam := by
    intro i
    have harg : HasDerivAt (fun t ↦ (t / c) * u i) ((1 / c) * u i) lam := by
      simpa using ((hasDerivAt_id lam).div_const c).mul_const (u i)
    exact harg.exp.sub_const 1
  have hsum1 : HasDerivAt (fun t ↦ α * ∑ i, (Real.exp ((t / c) * u i) - 1))
      (α * ∑ i, Real.exp ((lam / c) * u i) * ((1 / c) * u i)) lam :=
    (hasDerivAt_fun_sum fun i _ ↦ hw i).const_mul α
  have hsum2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t ↦ Real.log (1 - Real.exp (-α * (Real.exp ((t / c) * u i) - 1))))
        ((α * (Real.exp ((lam / c) * u i) * ((1 / c) * u i))) /
          (Real.exp (α * (Real.exp ((lam / c) * u i) - 1)) - 1)) lam := by
    intro i _
    have hpos : 0 < α * (Real.exp ((lam / c) * u i) - 1) :=
      mul_pos hα (exp_gompertz_sub_one_pos hlam hc (hx i))
    simpa only [neg_mul] using hasDerivAt_log_one_sub_exp_neg ((hw i).const_mul α) hpos
  have hsum2 : HasDerivAt
      (fun t ↦ (β - 1) * ∑ i, Real.log (1 - Real.exp (-α * (Real.exp ((t / c) * u i) - 1))))
      ((β - 1) * ∑ i, (α * (Real.exp ((lam / c) * u i) * ((1 / c) * u i))) /
        (Real.exp (α * (Real.exp ((lam / c) * u i) - 1)) - 1)) lam :=
    (hasDerivAt_fun_sum hsum2_terms).const_mul (β - 1)
  have htot := ((((((hasDerivAt_const lam ((n : ℝ) * Real.log α)).add_const
    ((n : ℝ) * Real.log β)).add hlog).add_const (c * ∑ i, x i)).add hlin).sub hsum1).add hsum2
  refine htot.congr_deriv ?_
  rw [ogeGScoreLam_def]
  have hs1 : (∑ i, Real.exp ((lam / c) * u i) * ((1 / c) * u i)) =
      (1 / c) * ∑ i, u i * Real.exp ((lam / c) * u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hs2 : (∑ i, (α * (Real.exp ((lam / c) * u i) * ((1 / c) * u i))) /
      (Real.exp (α * (Real.exp ((lam / c) * u i) - 1)) - 1)) =
      (α / c) * ∑ i, (u i * Real.exp ((lam / c) * u i)) /
        (Real.exp (α * (Real.exp ((lam / c) * u i) - 1)) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hs1, hs2]
  dsimp only [u]
  ring

/-- `deriv` form of `hasDerivAt_ogeGLogLikelihood_lam`. -/
theorem deriv_ogeGLogLikelihood_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGLogLikelihood x α t c β) lam = ogeGScoreLam x α lam c β :=
  (hasDerivAt_ogeGLogLikelihood_lam hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGLogLikelihood` with respect to $c$ equals `ogeGScoreC`. -/
theorem hasDerivAt_ogeGLogLikelihood_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGLogLikelihood x α lam t β) (ogeGScoreC x α lam c β) c := by
  have hv : ∀ i : Fin n,
      HasDerivAt (fun t ↦ (lam / t) * (Real.exp (t * x i) - 1)) (ogeGTau (x i) lam c) c := by
    intro i
    have h1 : HasDerivAt (fun t ↦ lam / t) (lam * (-c⁻¹ ^ 2)) c := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hc.ne').const_mul lam
    have h2 : HasDerivAt (fun t ↦ Real.exp (t * x i) - 1) (Real.exp (c * x i) * x i) c := by
      simpa using ((hasDerivAt_id c).mul_const (x i)).exp.sub_const 1
    refine (h1.mul h2).congr_deriv ?_
    rw [ogeGTau_def]
    ring
  have hsum_v : HasDerivAt (fun t ↦ (lam / t) * ∑ i, (Real.exp (t * x i) - 1))
      (∑ i, ogeGTau (x i) lam c) c := by
    have heq : (fun t ↦ (lam / t) * ∑ i, (Real.exp (t * x i) - 1)) =
        (fun t ↦ ∑ i, (lam / t) * (Real.exp (t * x i) - 1)) :=
      funext fun t ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact hasDerivAt_fun_sum fun i _ ↦ hv i
  have hsum1 : HasDerivAt
      (fun t ↦ α * ∑ i, (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1))
      (α * ∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) c := by
    refine (hasDerivAt_fun_sum fun i _ ↦ ?_).const_mul α
    refine ((hv i).exp.sub_const 1).congr_deriv ?_
    ring
  have hsum2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t ↦ Real.log
        (1 - Real.exp (-α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1))))
        ((α * (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)))) /
          (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)) c := by
    intro i _
    have hpos : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) :=
      mul_pos hα (exp_gompertz_sub_one_pos hlam hc (hx i))
    have hinner : HasDerivAt (fun t ↦ α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1))
        (α * (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)))) c := by
      refine ((hv i).exp.sub_const 1).const_mul α |>.congr_deriv ?_
      ring
    simpa only [neg_mul] using hasDerivAt_log_one_sub_exp_neg hinner hpos
  have hsum2 : HasDerivAt
      (fun t ↦ (β - 1) * ∑ i, Real.log
        (1 - Real.exp (-α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1))))
      ((β - 1) * ∑ i,
        (α * (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)))) /
          (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)) c :=
    (hasDerivAt_fun_sum hsum2_terms).const_mul (β - 1)
  have hcx : HasDerivAt (fun t ↦ t * ∑ i, x i) (1 * ∑ i, x i) c :=
    (hasDerivAt_id c).mul_const (∑ i, x i)
  have htot := (((hasDerivAt_const c
    ((n : ℝ) * Real.log α + (n : ℝ) * Real.log β + (n : ℝ) * Real.log lam)).add hcx).add
    hsum_v).sub hsum1 |>.add hsum2
  refine htot.congr_deriv ?_
  rw [ogeGScoreC_def]
  have hs2 : (∑ i,
      (α * (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)) =
      α * ∑ i, (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hs2]
  ring

/-- `deriv` form of `hasDerivAt_ogeGLogLikelihood_c`. -/
theorem deriv_ogeGLogLikelihood_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGLogLikelihood x α lam t β) c = ogeGScoreC x α lam c β :=
  (hasDerivAt_ogeGLogLikelihood_c hα hlam hc hβ hx).deriv

/-- Counterexample showing that the printed $c$-score `ogeGScoreCPaper` disagrees with the
partial derivative $\partial L / \partial c$ at $n = 1$, $x_0 = 1$,
$\alpha = \lambda = c = \beta = 1$. -/
theorem ogeGScoreCPaper_ne_deriv :
    ogeGScoreCPaper (fun _ : Fin 1 ↦ (1 : ℝ)) 1 1 1 1 ≠
      deriv (fun t : ℝ ↦ ogeGLogLikelihood (fun _ : Fin 1 ↦ (1 : ℝ)) 1 1 t 1) 1 := by
  have hx : ∀ _ : Fin 1, (0 : ℝ) < 1 := fun _ ↦ one_pos
  rw [deriv_ogeGLogLikelihood_c one_pos one_pos one_pos one_pos hx,
    ogeGScoreCPaper_def, ogeGScoreC_def]
  have htau : ogeGTau 1 1 1 = 1 := by
    rw [ogeGTau_def]
    ring
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, htau]
  intro h
  linarith

/-! ### Profile MLE and Reduced Normal Equations -/

/-- Profile maximum likelihood estimator $\hat{\beta}(\alpha, \lambda, c)$ solving the
$\beta$-normal equation in closed form. -/
@[expose] def ogeGBetaHat (x : Fin n → ℝ) (α lam c : ℝ) : ℝ :=
  -(n : ℝ) / ∑ i, Real.log
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))

/-- Unfolding lemma for `ogeGBetaHat`. -/
theorem ogeGBetaHat_def (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGBetaHat x α lam c = -(n : ℝ) / ∑ i, Real.log
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) := rfl

/-- Reduced normal equation residual for $\alpha$ obtained by substituting
$\beta = \hat{\beta}(\alpha, \lambda, c)$ into `ogeGScoreAlpha`. -/
@[expose] def ogeGReducedAlphaEq (x : Fin n → ℝ) (α lam c : ℝ) : ℝ :=
  (n : ℝ) / α - (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) -
    (ogeGBetaHat x α lam c - 1) *
      ∑ i, (1 - Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGReducedAlphaEq`. -/
theorem ogeGReducedAlphaEq_def (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGReducedAlphaEq x α lam c =
      (n : ℝ) / α - (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) -
        (ogeGBetaHat x α lam c - 1) *
          ∑ i, (1 - Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
            (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

/-- Corrected reduced normal equation residual for $\lambda$ obtained by substituting
$\beta = \hat{\beta}(\alpha, \lambda, c)$ into `ogeGScoreLam`. -/
@[expose] def ogeGReducedLamEq (x : Fin n → ℝ) (α lam c : ℝ) : ℝ :=
  (n : ℝ) / lam + (1 / c) * (∑ i, (Real.exp (c * x i) - 1)) -
    (α / c) * (∑ i, (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
    (α * (ogeGBetaHat x α lam c - 1) / c) * ∑ i,
      ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGReducedLamEq`. -/
theorem ogeGReducedLamEq_def (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGReducedLamEq x α lam c =
      (n : ℝ) / lam + (1 / c) * (∑ i, (Real.exp (c * x i) - 1)) -
        (α / c) * (∑ i, (Real.exp (c * x i) - 1) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
        (α * (ogeGBetaHat x α lam c - 1) / c) * ∑ i,
          ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
            (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

/-- Corrected reduced normal equation residual for $c$ obtained by substituting
$\beta = \hat{\beta}(\alpha, \lambda, c)$ into `ogeGScoreC`. -/
@[expose] def ogeGReducedCEq (x : Fin n → ℝ) (α lam c : ℝ) : ℝ :=
  (∑ i, x i) + (∑ i, ogeGTau (x i) lam c) -
    α * (∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
    (ogeGBetaHat x α lam c - 1) * α * ∑ i,
      (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGReducedCEq`. -/
theorem ogeGReducedCEq_def (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGReducedCEq x α lam c =
      (∑ i, x i) + (∑ i, ogeGTau (x i) lam c) -
        α * (∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
        (ogeGBetaHat x α lam c - 1) * α * ∑ i,
          (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
            (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

/-- Printed reduced normal equation residual for $\lambda$ from the source paper, which replaces
$\exp(c x_i) - 1$ by $\exp((\lambda / c)(\exp(c x_i) - 1)) - 1$ in the second term. -/
@[expose] def ogeGReducedLamEqPaper (x : Fin n → ℝ) (α lam c : ℝ) : ℝ :=
  (n : ℝ) / lam + (1 / c) * (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) -
    (α / c) * (∑ i, (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
    (α * (ogeGBetaHat x α lam c - 1) / c) * ∑ i,
      ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)

/-- Unfolding lemma for `ogeGReducedLamEqPaper`. -/
theorem ogeGReducedLamEqPaper_def (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGReducedLamEqPaper x α lam c =
      (n : ℝ) / lam + (1 / c) * (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) -
        (α / c) * (∑ i, (Real.exp (c * x i) - 1) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) +
        (α * (ogeGBetaHat x α lam c - 1) / c) * ∑ i,
          ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
            (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1) := rfl

private lemma sum_log_one_sub_exp_ogeG_neg {x : Fin n → ℝ} {α lam c : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hx : ∀ i, 0 < x i) :
    ∑ i, Real.log
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) < 0 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun i _ ↦ neg_pos.mpr ?_) hne
  have hm := one_sub_exp_ogeG_mem_Ioo_est hα hlam hc (hx i)
  exact Real.log_neg hm.1 hm.2

/-- For a nonempty positive sample and positive parameters $\alpha, \lambda, c$, the profile MLE
`ogeGBetaHat` is strictly positive. -/
theorem ogeGBetaHat_pos {x : Fin n → ℝ} {α lam c : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hx : ∀ i, 0 < x i) :
    0 < ogeGBetaHat x α lam c := by
  rw [ogeGBetaHat_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_neg := sum_log_one_sub_exp_ogeG_neg hn hα hlam hc hx
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hn_pos) hsum_neg

/-- For a nonempty positive sample and positive parameters, the $\beta$-score vanishes if and
only if $\beta = \hat{\beta}(\alpha, \lambda, c)$. -/
theorem ogeGScoreBeta_eq_zero_iff {x : Fin n → ℝ} {α lam c β : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    ogeGScoreBeta x α lam c β = 0 ↔ β = ogeGBetaHat x α lam c := by
  rw [ogeGScoreBeta_def, ogeGBetaHat_def]
  set S := ∑ i, Real.log
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))
  have hS_ne : S ≠ 0 := (sum_log_one_sub_exp_ogeG_neg hn hα hlam hc hx).ne
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdiv : (n : ℝ) / β = -S := eq_neg_of_add_eq_zero_left h
    have hmul : (n : ℝ) = -S * β := (div_eq_iff hβ.ne').mp hdiv
    rw [eq_div_iff hS_ne]
    linarith
  · rw [h]
    field_simp [hn_ne, hS_ne]
    ring

/-- For a nonempty positive sample and positive parameters, the full system of four normal
equations holds if and only if $\beta = \hat{\beta}(\alpha, \lambda, c)$ and the three reduced
normal equations hold. -/
theorem ogeGNormalEqs_iff_reduced {x : Fin n → ℝ} {α lam c β : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    (ogeGScoreAlpha x α lam c β = 0 ∧ ogeGScoreLam x α lam c β = 0 ∧
        ogeGScoreC x α lam c β = 0 ∧ ogeGScoreBeta x α lam c β = 0) ↔
      (β = ogeGBetaHat x α lam c ∧ ogeGReducedAlphaEq x α lam c = 0 ∧
        ogeGReducedLamEq x α lam c = 0 ∧ ogeGReducedCEq x α lam c = 0) := by
  have hbeta := ogeGScoreBeta_eq_zero_iff hn hα hlam hc hβ hx
  refine ⟨fun ⟨ha, hl, hcEq, hb⟩ ↦ ?_, fun ⟨hb, ha, hl, hcEq⟩ ↦ ?_⟩
  · have hβhat : β = ogeGBetaHat x α lam c := hbeta.mp hb
    subst hβhat
    exact ⟨rfl, ha, hl, hcEq⟩
  · have hb0 : ogeGScoreBeta x α lam c β = 0 := hbeta.mpr hb
    subst hb
    exact ⟨ha, hl, hcEq, hb0⟩

/-- Whenever $n > 0$, $0 < c \le \lambda$, and all sample points are positive, the corrected
reduced $\lambda$-residual `ogeGReducedLamEq` is strictly smaller than the printed expression
`ogeGReducedLamEqPaper`. -/
theorem ogeGReducedLamEq_lt_ogeGReducedLamEqPaper {x : Fin n → ℝ} {α lam c : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hcle : c ≤ lam) (hx : ∀ i, 0 < x i) :
    ogeGReducedLamEq x α lam c < ogeGReducedLamEqPaper x α lam c := by
  rw [ogeGReducedLamEq_def, ogeGReducedLamEqPaper_def]
  have hsum : (∑ i, (Real.exp (c * x i) - 1)) <
      ∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
    set u := Real.exp (c * x i) - 1
    have hu : 0 < u := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc (hx i)))
    have h1 : u < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hu.ne']
    have h2 : u ≤ (lam / c) * u := by
      have hone : 1 ≤ lam / c := (one_le_div hc).mpr hcle
      exact le_mul_of_one_le_left hu.le hone
    exact h1.trans_le (sub_le_sub_right (Real.exp_le_exp.mpr h2) 1)
  have hmul : (1 / c) * (∑ i, (Real.exp (c * x i) - 1)) <
      (1 / c) * (∑ i, (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) :=
    mul_lt_mul_of_pos_left hsum (one_div_pos.mpr hc)
  linarith

/-- Counterexample showing that the printed reduced $\lambda$-equation residual
`ogeGReducedLamEqPaper` disagrees with `ogeGReducedLamEq` (and with `ogeGScoreLam` evaluated at
`ogeGBetaHat`) at $n = 1$, $x_0 = 1$, $\alpha = 1$, $\lambda = 2$, $c = 1$. -/
theorem ogeGReducedLamEqPaper_ne :
    ogeGReducedLamEqPaper (fun _ : Fin 1 ↦ (1 : ℝ)) 1 2 1 ≠
      ogeGReducedLamEq (fun _ : Fin 1 ↦ (1 : ℝ)) 1 2 1 :=
  (ogeGReducedLamEq_lt_ogeGReducedLamEqPaper one_pos one_pos one_le_two
    (fun _ ↦ one_pos)).ne'

/-- Substituting $\beta = \hat{\beta}(\alpha, \lambda, c)$ into `ogeGScoreAlpha` yields
`ogeGReducedAlphaEq`. -/
@[simp] theorem ogeGScoreAlpha_betaHat (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGScoreAlpha x α lam c (ogeGBetaHat x α lam c) = ogeGReducedAlphaEq x α lam c := rfl

/-- Substituting $\beta = \hat{\beta}(\alpha, \lambda, c)$ into `ogeGScoreLam` yields
`ogeGReducedLamEq`. -/
@[simp] theorem ogeGScoreLam_betaHat (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGScoreLam x α lam c (ogeGBetaHat x α lam c) = ogeGReducedLamEq x α lam c := rfl

/-- Substituting $\beta = \hat{\beta}(\alpha, \lambda, c)$ into `ogeGScoreC` yields
`ogeGReducedCEq`. -/
@[simp] theorem ogeGScoreC_betaHat (x : Fin n → ℝ) (α lam c : ℝ) :
    ogeGScoreC x α lam c (ogeGBetaHat x α lam c) = ogeGReducedCEq x α lam c := rfl

/-- Variant of `ogeGNormalEqs_iff_reduced` where positivity `0 < β` is part of the left-hand
side and inferred on the right-hand side from `ogeGBetaHat_pos`. -/
theorem ogeGNormalEqs_pos_iff_reduced {x : Fin n → ℝ} {α lam c β : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hx : ∀ i, 0 < x i) :
    (0 < β ∧ ogeGScoreAlpha x α lam c β = 0 ∧ ogeGScoreLam x α lam c β = 0 ∧
        ogeGScoreC x α lam c β = 0 ∧ ogeGScoreBeta x α lam c β = 0) ↔
      (β = ogeGBetaHat x α lam c ∧ ogeGReducedAlphaEq x α lam c = 0 ∧
        ogeGReducedLamEq x α lam c = 0 ∧ ogeGReducedCEq x α lam c = 0) := by
  refine ⟨fun ⟨hβ, h⟩ ↦ (ogeGNormalEqs_iff_reduced hn hα hlam hc hβ hx).mp h, fun h ↦ ?_⟩
  have hβ : 0 < β := h.1 ▸ ogeGBetaHat_pos hn hα hlam hc hx
  exact ⟨hβ, (ogeGNormalEqs_iff_reduced hn hα hlam hc hβ hx).mpr h⟩

/-- Counterexample showing that `ogeGScoreLam` evaluated at `ogeGBetaHat` disagrees with the
printed reduced $\lambda$-equation residual `ogeGReducedLamEqPaper` at $n = 1$, $x_0 = 1$,
$\alpha = 1$, $\lambda = 2$, $c = 1$. -/
theorem ogeGScoreLam_betaHat_ne_paper :
    ogeGScoreLam (fun _ : Fin 1 ↦ (1 : ℝ)) 1 2 1
        (ogeGBetaHat (fun _ : Fin 1 ↦ (1 : ℝ)) 1 2 1) ≠
      ogeGReducedLamEqPaper (fun _ : Fin 1 ↦ (1 : ℝ)) 1 2 1 := by
  rw [ogeGScoreLam_betaHat]
  exact ogeGReducedLamEqPaper_ne.symm

end Papers.arxiv_1507_06400
