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

public import Papers.arxiv_1507_06400.Estimation
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# The Odd Generalized Exponential Gompertz Distribution: Observed Fisher Information and Data

This module formalizes the second-order partial derivatives of the log-likelihood, the observed
Fisher information matrix, asymptotic two-sided confidence intervals, and the Aarset (1987)
50-device lifetime dataset application for the Odd Generalized Exponential Gompertz
($\mathrm{OGE\text{-}G}$) distribution (`arXiv:1507.06400`).

## Main definitions

* `Papers.arxiv_1507_06400.ogeGAuxA`, `Papers.arxiv_1507_06400.ogeGAuxB`,
  `Papers.arxiv_1507_06400.ogeGAuxC`, `Papers.arxiv_1507_06400.ogeGAuxD`, and
  `Papers.arxiv_1507_06400.ogeGAuxE` — auxiliary second-order sensitivity terms;
* `Papers.arxiv_1507_06400.ogeGHessBetaBeta`, `Papers.arxiv_1507_06400.ogeGHessAlphaBeta`,
  `Papers.arxiv_1507_06400.ogeGHessLamBeta`, `Papers.arxiv_1507_06400.ogeGHessCBeta`,
  `Papers.arxiv_1507_06400.ogeGHessAlphaAlpha`, `Papers.arxiv_1507_06400.ogeGHessLamAlpha`,
  `Papers.arxiv_1507_06400.ogeGHessCAlpha`, `Papers.arxiv_1507_06400.ogeGHessLamLam`,
  `Papers.arxiv_1507_06400.ogeGHessCLam`, and `Papers.arxiv_1507_06400.ogeGHessCC` — all
  ten second partial derivatives of `ogeGLogLikelihood`;
* `Papers.arxiv_1507_06400.ogeGObservedInfoMatrix` — the $4 \times 4$ symmetric observed
  Fisher information matrix in parameter order $(\alpha, \lambda, c, \beta)$;
* `Papers.arxiv_1507_06400.ogeGConfidenceInterval` — symmetric two-sided asymptotic normal
  confidence interval;
* `Papers.arxiv_1507_06400.aarsetData` — the 50 device failure times from Aarset (1987).

## Main results

* `hasDerivAt_ogeGScoreBeta_beta` through `hasDerivAt_ogeGScoreC_c` (with `deriv_*` corollaries) —
  rigorous differentiation of all four first-order score components with respect to all four
  parameters across the positive parameter octant;
* `deriv_ogeGScoreAlpha_beta_eq_deriv_ogeGScoreBeta_alpha` and five companion mixed-partial
  symmetries — equality of all six pairs of mixed second partial derivatives;
* `ogeGObservedInfoMatrix_transpose` and `ogeGObservedInfoMatrix_isSymm` — symmetry of the
  observed Fisher information matrix;
* `mem_ogeGConfidenceInterval_iff` and `ogeGConfidenceInterval_width` — membership and width
  characterizations for `ogeGConfidenceInterval`;
* `aarsetData_pos`, `aarsetData_monotone`, and `ogeGLikelihood_aarsetData_pos` — strict
  positivity and monotonicity of `aarsetData` and strict positivity of the sample likelihood at
  the reported $\mathrm{OGE\text{-}G}$ parameter estimates.
-/

public section

noncomputable section

open Filter Matrix Real Set

namespace Papers.arxiv_1507_06400

variable {n : ℕ}

/-! ### Auxiliary Second-Order Terms -/

/-- Auxiliary exponential product term $A_i$ appearing in the second partial derivatives of the
$\mathrm{OGE\text{-}G}$ log-likelihood. -/
@[expose] def ogeGAuxA (xi α lam c : ℝ) : ℝ :=
  Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) *
    Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1))

/-- Unfolding lemma for `ogeGAuxA`. -/
theorem ogeGAuxA_def (xi α lam c : ℝ) :
    ogeGAuxA xi α lam c = Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) *
      Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1)) := rfl

/-- Auxiliary sensitivity term $B_i = \tau(x_i, \lambda, c)$ appearing in the second partial
derivatives of the $\mathrm{OGE\text{-}G}$ log-likelihood. -/
@[expose] def ogeGAuxB (xi lam c : ℝ) : ℝ := ogeGTau xi lam c

/-- Identification of `ogeGAuxB` with `ogeGTau`. -/
theorem ogeGAuxB_eq_ogeGTau (xi lam c : ℝ) : ogeGAuxB xi lam c = ogeGTau xi lam c := rfl

/-- Unfolding lemma for `ogeGAuxB`. -/
theorem ogeGAuxB_def (xi lam c : ℝ) :
    ogeGAuxB xi lam c =
      -(lam / c ^ 2) * (Real.exp (c * xi) - 1) + (lam / c) * xi * Real.exp (c * xi) :=
  ogeGTau_def xi lam c

/-- Auxiliary term $C_i$ appearing in mixed $\alpha$-derivatives of the
$\mathrm{OGE\text{-}G}$ log-likelihood. -/
@[expose] def ogeGAuxC (xi α lam c : ℝ) : ℝ :=
  1 - α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1) -
    Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1))

/-- Unfolding lemma for `ogeGAuxC`. -/
theorem ogeGAuxC_def (xi α lam c : ℝ) :
    ogeGAuxC xi α lam c =
      1 - α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1) -
        Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1)) := rfl

/-- Auxiliary term $D_i$ appearing in second derivatives of the $\mathrm{OGE\text{-}G}$
log-likelihood with respect to $\lambda$ and $c$. -/
@[expose] def ogeGAuxD (xi α lam c : ℝ) : ℝ :=
  1 - α * Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) -
    Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1))

/-- Unfolding lemma for `ogeGAuxD`. -/
theorem ogeGAuxD_def (xi α lam c : ℝ) :
    ogeGAuxD xi α lam c =
      1 - α * Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) -
        Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) - 1)) := rfl

/-- Auxiliary second-order $c$-derivative term $E_i = \partial \tau(x_i, \lambda, c) / \partial c$
appearing in the second partial derivative with respect to $c$. -/
@[expose] def ogeGAuxE (xi lam c : ℝ) : ℝ :=
  (2 * lam / c ^ 3) * (Real.exp (c * xi) - 1) - (2 * lam / c ^ 2) * xi * Real.exp (c * xi) +
    (lam / c) * xi ^ 2 * Real.exp (c * xi)

/-- Unfolding lemma for `ogeGAuxE`. -/
theorem ogeGAuxE_def (xi lam c : ℝ) :
    ogeGAuxE xi lam c =
      (2 * lam / c ^ 3) * (Real.exp (c * xi) - 1) - (2 * lam / c ^ 2) * xi * Real.exp (c * xi) +
        (lam / c) * xi ^ 2 * Real.exp (c * xi) := rfl

/-! ### Second Partial Derivatives of the Log-Likelihood -/

/-- Second partial derivative $\partial^2 L / \partial \beta^2$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessBetaBeta (_x : Fin n → ℝ) (_α _lam _c β : ℝ) : ℝ :=
  -(n : ℝ) / β ^ 2

/-- Unfolding lemma for `ogeGHessBetaBeta`. -/
theorem ogeGHessBetaBeta_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessBetaBeta x α lam c β = -(n : ℝ) / β ^ 2 := rfl

/-- Mixed second partial derivative $\partial^2 L / \partial \alpha \partial \beta$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessAlphaBeta (x : Fin n → ℝ) (α lam c _β : ℝ) : ℝ :=
  ∑ i, ((Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) *
      Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) /
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))

/-- Unfolding lemma for `ogeGHessAlphaBeta`. -/
theorem ogeGHessAlphaBeta_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessAlphaBeta x α lam c β =
      ∑ i, ((Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) *
          Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) := rfl

/-- Mixed second partial derivative $\partial^2 L / \partial \lambda \partial \beta$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessLamBeta (x : Fin n → ℝ) (α lam c _β : ℝ) : ℝ :=
  (α / c) * ∑ i, ((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c) /
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))

/-- Unfolding lemma for `ogeGHessLamBeta`. -/
theorem ogeGHessLamBeta_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessLamBeta x α lam c β =
      (α / c) * ∑ i, ((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) := rfl

/-- Mixed second partial derivative $\partial^2 L / \partial c \partial \beta$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessCBeta (x : Fin n → ℝ) (α lam c _β : ℝ) : ℝ :=
  α * ∑ i, (ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))

/-- Unfolding lemma for `ogeGHessCBeta`. -/
theorem ogeGHessCBeta_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessCBeta x α lam c β =
      α * ∑ i, (ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) := rfl

/-- Second partial derivative $\partial^2 L / \partial \alpha^2$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessAlphaAlpha (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  -(n : ℝ) / α ^ 2 - (β - 1) * ∑ i,
    ((Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) ^ 2 *
      Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) /
    (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2

/-- Unfolding lemma for `ogeGHessAlphaAlpha`. -/
theorem ogeGHessAlphaAlpha_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessAlphaAlpha x α lam c β =
      -(n : ℝ) / α ^ 2 - (β - 1) * ∑ i,
        ((Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) ^ 2 *
          Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2 := rfl

/-- Mixed second partial derivative $\partial^2 L / \partial \lambda \partial \alpha$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessLamAlpha (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  -(1 / c) * ∑ i, (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
    ((β - 1) / c) * ∑ i,
      ((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c * ogeGAuxC (x i) α lam c) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2

/-- Unfolding lemma for `ogeGHessLamAlpha`. -/
theorem ogeGHessLamAlpha_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessLamAlpha x α lam c β =
      -(1 / c) * ∑ i, (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
        ((β - 1) / c) * ∑ i,
          ((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c * ogeGAuxC (x i) α lam c) /
            (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2 := rfl

/-- Mixed second partial derivative $\partial^2 L / \partial c \partial \alpha$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessCAlpha (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  -∑ i, ogeGAuxB (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
    (β - 1) * ∑ i, (ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c * ogeGAuxC (x i) α lam c) /
      (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2

/-- Unfolding lemma for `ogeGHessCAlpha`. -/
theorem ogeGHessCAlpha_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessCAlpha x α lam c β =
      -∑ i, ogeGAuxB (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
        (β - 1) * ∑ i, (ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c * ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2 := rfl

/-- Second partial derivative $\partial^2 L / \partial \lambda^2$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessLamLam (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  -(n : ℝ) / lam ^ 2 -
    (α / c ^ 2) * ∑ i,
      (Real.exp (c * x i) - 1) ^ 2 * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
    (α * (β - 1) / c ^ 2) * ∑ i,
      ((Real.exp (c * x i) - 1) ^ 2 * ogeGAuxA (x i) α lam c * ogeGAuxD (x i) α lam c) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2

/-- Unfolding lemma for `ogeGHessLamLam`. -/
theorem ogeGHessLamLam_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessLamLam x α lam c β =
      -(n : ℝ) / lam ^ 2 -
        (α / c ^ 2) * ∑ i,
          (Real.exp (c * x i) - 1) ^ 2 * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
        (α * (β - 1) / c ^ 2) * ∑ i,
          ((Real.exp (c * x i) - 1) ^ 2 * ogeGAuxA (x i) α lam c * ogeGAuxD (x i) α lam c) /
            (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2 := rfl

/-- Mixed second partial derivative $\partial^2 L / \partial c \partial \lambda$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessCLam (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  (1 / lam) * ∑ i, ogeGAuxB (x i) lam c -
    (α / c) * ∑ i,
      (-(1 / c) * (Real.exp (c * x i) - 1) + x i * Real.exp (c * x i) +
        ogeGAuxB (x i) lam c * (Real.exp (c * x i) - 1)) *
        Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
    ((β - 1) * α / lam) * ∑ i,
      (((1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) +
          (lam / c) * (Real.exp (c * x i) - 1) * ogeGAuxD (x i) α lam c) *
        ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2

/-- Unfolding lemma for `ogeGHessCLam`. -/
theorem ogeGHessCLam_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessCLam x α lam c β =
      (1 / lam) * ∑ i, ogeGAuxB (x i) lam c -
        (α / c) * ∑ i,
          (-(1 / c) * (Real.exp (c * x i) - 1) + x i * Real.exp (c * x i) +
            ogeGAuxB (x i) lam c * (Real.exp (c * x i) - 1)) *
            Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
        ((β - 1) * α / lam) * ∑ i,
          (((1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) +
              (lam / c) * (Real.exp (c * x i) - 1) * ogeGAuxD (x i) α lam c) *
            ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
            (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2 :=
  rfl

/-- Second partial derivative $\partial^2 L / \partial c^2$ of the
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ log-likelihood. -/
@[expose] def ogeGHessCC (x : Fin n → ℝ) (α lam c β : ℝ) : ℝ :=
  ∑ i, ogeGAuxE (x i) lam c -
    α * ∑ i, (ogeGAuxE (x i) lam c + ogeGAuxB (x i) lam c ^ 2) *
      Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
    (β - 1) * α * ∑ i,
      ((ogeGAuxB (x i) lam c ^ 2 * ogeGAuxD (x i) α lam c +
          ogeGAuxE (x i) lam c *
            (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))) *
        ogeGAuxA (x i) α lam c) /
        (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2

/-- Unfolding lemma for `ogeGHessCC`. -/
theorem ogeGHessCC_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGHessCC x α lam c β =
      ∑ i, ogeGAuxE (x i) lam c -
        α * ∑ i, (ogeGAuxE (x i) lam c + ogeGAuxB (x i) lam c ^ 2) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) +
        (β - 1) * α * ∑ i,
          ((ogeGAuxB (x i) lam c ^ 2 * ogeGAuxD (x i) α lam c +
              ogeGAuxE (x i) lam c *
                (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))) *
            ogeGAuxA (x i) α lam c) /
            (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2 :=
  rfl

/-! ### Calculus Helpers for Second Partial Derivatives -/

private lemma hasDerivAt_fun_sum_hess {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {t₀ : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ :=
  (HasDerivAt.sum h).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (Finset.sum_apply t s f).symm)

private lemma hasDerivAt_log_one_sub_exp_neg_hess {u : ℝ → ℝ} {u' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hpos : 0 < u t₀) :
    HasDerivAt (fun t ↦ Real.log (1 - Real.exp (-u t))) (u' / (Real.exp (u t₀) - 1)) t₀ := by
  have hexp_lt : Real.exp (-u t₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  have hne1 : 1 - Real.exp (-u t₀) ≠ 0 := (sub_pos.mpr hexp_lt).ne'
  have hne2 : Real.exp (u t₀) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
  refine ((hu.neg.exp.const_sub 1).log hne1).congr_deriv ?_
  change -(Real.exp (-u t₀) * -u') / (1 - Real.exp (-u t₀)) = u' / (Real.exp (u t₀) - 1)
  rw [Real.exp_neg]
  field_simp

private lemma gompertz_gt_one {lam c xi : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hxi : 0 < xi) :
    1 < Real.exp ((lam / c) * (Real.exp (c * xi) - 1)) :=
  Real.one_lt_exp_iff.mpr
    (mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hxi))))

private lemma hasDerivAt_inv_exp_sub_one {y : ℝ → ℝ} {y' t₀ : ℝ}
    (hy : HasDerivAt y y' t₀) (hpos : 0 < y t₀) :
    HasDerivAt (fun t ↦ (Real.exp (y t) - 1)⁻¹)
      (-(Real.exp (y t₀) * y') / (Real.exp (y t₀) - 1) ^ 2) t₀ := by
  have hne : Real.exp (y t₀) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
  refine (hy.exp.sub_const 1).inv hne |>.congr_deriv ?_
  ring

private lemma hasDerivAt_alpha_div_exp_sub_one {u : ℝ} (hu : 0 < u) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun t ↦ t / (Real.exp (t * u) - 1))
      ((Real.exp (α * u) - 1 - α * u * Real.exp (α * u)) / (Real.exp (α * u) - 1) ^ 2) α := by
  have hy : HasDerivAt (fun t ↦ t * u) (1 * u) α := (hasDerivAt_id α).mul_const u
  have hinv := hasDerivAt_inv_exp_sub_one hy (mul_pos hα hu)
  have hne : Real.exp (α * u) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα hu))).ne'
  refine ((hasDerivAt_id α).mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ div_eq_mul_inv t _) |>.congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

private lemma hasDerivAt_one_sub_add_one_div_exp {u : ℝ} (hu : 0 < u) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun t ↦ (1 - (u + 1)) / (Real.exp (t * u) - 1))
      ((u ^ 2 * Real.exp (-α * u)) / (1 - Real.exp (-α * u)) ^ 2) α := by
  have hpos : 0 < α * u := mul_pos hα hu
  have hE_ne : Real.exp (α * u) ≠ 0 := (Real.exp_pos _).ne'
  have h1_ne : Real.exp (α * u) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
  have h2_ne : 1 - Real.exp (-α * u) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have hinv := hasDerivAt_inv_exp_sub_one ((hasDerivAt_id α).mul_const u) hpos
  refine (hinv.const_mul (1 - (u + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm) |>.congr_deriv ?_
  simp only [id_eq]
  rw [show -α * u = -(α * u) by ring, Real.exp_neg]
  field_simp
  ring

private lemma hasDerivAt_one_sub_G_div_exp {G : ℝ → ℝ} {G' t₀ α : ℝ}
    (hG : HasDerivAt G G' t₀) (hG1 : 1 < G t₀) (hα : 0 < α) :
    HasDerivAt (fun t ↦ (1 - G t) / (Real.exp (α * (G t - 1)) - 1))
      (-G' * ((Real.exp (α * (G t₀ - 1)) - 1 - α * (G t₀ - 1) * Real.exp (α * (G t₀ - 1))) /
        (Real.exp (α * (G t₀ - 1)) - 1) ^ 2)) t₀ := by
  have hpos : 0 < α * (G t₀ - 1) := mul_pos hα (sub_pos.mpr hG1)
  have hne : Real.exp (α * (G t₀ - 1)) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
  have hinv := hasDerivAt_inv_exp_sub_one ((hG.sub_const 1).const_mul α) hpos
  refine ((hG.const_sub 1).mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ div_eq_mul_inv (1 - G t) _) |>.congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_G_div_exp {G : ℝ → ℝ} {G' t₀ α : ℝ}
    (hG : HasDerivAt G G' t₀) (hG1 : 1 < G t₀) (hα : 0 < α) :
    HasDerivAt (fun t ↦ G t / (Real.exp (α * (G t - 1)) - 1))
      (G' * ((Real.exp (α * (G t₀ - 1)) - 1 - α * G t₀ * Real.exp (α * (G t₀ - 1))) /
        (Real.exp (α * (G t₀ - 1)) - 1) ^ 2)) t₀ := by
  have hpos : 0 < α * (G t₀ - 1) := mul_pos hα (sub_pos.mpr hG1)
  have hne : Real.exp (α * (G t₀ - 1)) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
  have hinv := hasDerivAt_inv_exp_sub_one ((hG.sub_const 1).const_mul α) hpos
  refine (hG.mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ div_eq_mul_inv (G t) _) |>.congr_deriv ?_
  field_simp
  ring

private lemma exp_frac_setup {u : ℝ} (hpos : 0 < u) :
    Real.exp u ≠ 0 ∧ Real.exp u - 1 ≠ 0 ∧ 1 - (Real.exp u)⁻¹ ≠ 0 := by
  refine ⟨(Real.exp_pos u).ne', (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne', ?_⟩
  rw [← Real.exp_neg]
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))).ne'

private lemma exp_frac_sub_one_eq {α G : ℝ} (hpos : 0 < α * (G - 1)) :
    (G - 1) / (Real.exp (α * (G - 1)) - 1) =
      ((G - 1) * Real.exp (-α * (G - 1))) / (1 - Real.exp (-α * (G - 1))) := by
  obtain ⟨_, h1, h2⟩ := exp_frac_setup hpos
  rw [show -α * (G - 1) = -(α * (G - 1)) by ring, Real.exp_neg]
  field_simp

private lemma exp_frac_G_eq {α G : ℝ} (hpos : 0 < α * (G - 1)) :
    G / (Real.exp (α * (G - 1)) - 1) =
      (G * Real.exp (-α * (G - 1))) / (1 - Real.exp (-α * (G - 1))) := by
  obtain ⟨_, h1, h2⟩ := exp_frac_setup hpos
  rw [show -α * (G - 1) = -(α * (G - 1)) by ring, Real.exp_neg]
  field_simp

private lemma exp_frac_C_eq {α G : ℝ} (hpos : 0 < α * (G - 1)) :
    G * ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
        (Real.exp (α * (G - 1)) - 1) ^ 2) =
      (G * Real.exp (-α * (G - 1)) * (1 - α * (G - 1) - Real.exp (-α * (G - 1)))) /
        (1 - Real.exp (-α * (G - 1))) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := exp_frac_setup hpos
  rw [show -α * (G - 1) = -(α * (G - 1)) by ring, Real.exp_neg]
  field_simp
  ring

private lemma exp_frac_D_eq {α G : ℝ} (hpos : 0 < α * (G - 1)) :
    G * ((Real.exp (α * (G - 1)) - 1 - α * G * Real.exp (α * (G - 1))) /
        (Real.exp (α * (G - 1)) - 1) ^ 2) =
      (G * Real.exp (-α * (G - 1)) * (1 - α * G - Real.exp (-α * (G - 1)))) /
        (1 - Real.exp (-α * (G - 1))) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := exp_frac_setup hpos
  rw [show -α * (G - 1) = -(α * (G - 1)) by ring, Real.exp_neg]
  field_simp
  ring

private lemma hasDerivAt_gompertz_lam (xi lam c : ℝ) :
    HasDerivAt (fun t ↦ Real.exp ((t / c) * (Real.exp (c * xi) - 1)))
      ((1 / c) * (Real.exp (c * xi) - 1) * Real.exp ((lam / c) * (Real.exp (c * xi) - 1))) lam := by
  have harg : HasDerivAt (fun t ↦ (t / c) * (Real.exp (c * xi) - 1))
      ((1 / c) * (Real.exp (c * xi) - 1)) lam := by
    simpa using ((hasDerivAt_id lam).div_const c).mul_const (Real.exp (c * xi) - 1)
  exact harg.exp.congr_deriv (by ring)

private lemma hasDerivAt_inv_c_mul_exp_sub_one {xi c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t ↦ (1 / t) * (Real.exp (t * xi) - 1))
      ((1 / c) * (-(1 / c) * (Real.exp (c * xi) - 1) + xi * Real.exp (c * xi))) c := by
  have h1 : HasDerivAt (fun t ↦ 1 / t) (-c⁻¹ ^ 2) c := by
    simpa [one_div] using hasDerivAt_inv hc.ne'
  have h2 : HasDerivAt (fun t ↦ Real.exp (t * xi) - 1) (Real.exp (c * xi) * xi) c := by
    simpa using ((hasDerivAt_id c).mul_const xi).exp.sub_const 1
  refine (h1.mul h2).congr_deriv ?_
  field_simp

private lemma hasDerivAt_gompertz_c {xi lam c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t ↦ Real.exp ((lam / t) * (Real.exp (t * xi) - 1)))
      (ogeGAuxB xi lam c * Real.exp ((lam / c) * (Real.exp (c * xi) - 1))) c := by
  have h1 : HasDerivAt (fun t ↦ lam / t) (lam * (-c⁻¹ ^ 2)) c := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hc.ne').const_mul lam
  have h2 : HasDerivAt (fun t ↦ Real.exp (t * xi) - 1) (Real.exp (c * xi) * xi) c := by
    simpa using ((hasDerivAt_id c).mul_const xi).exp.sub_const 1
  have harg : HasDerivAt (fun t ↦ (lam / t) * (Real.exp (t * xi) - 1)) (ogeGAuxB xi lam c) c := by
    refine (h1.mul h2).congr_deriv ?_
    rw [ogeGAuxB_def]
    ring
  exact harg.exp.congr_deriv (by ring)

private lemma hasDerivAt_auxB_lam (xi lam c : ℝ) :
    HasDerivAt (fun t ↦ ogeGAuxB xi t c)
      ((1 / c) * (-(1 / c) * (Real.exp (c * xi) - 1) + xi * Real.exp (c * xi))) lam := by
  simp_rw [ogeGAuxB_def]
  have h1 : HasDerivAt (fun t ↦ -(t / c ^ 2) * (Real.exp (c * xi) - 1))
      (-(1 / c ^ 2) * (Real.exp (c * xi) - 1)) lam := by
    simpa using (((hasDerivAt_id lam).div_const (c ^ 2)).neg).mul_const (Real.exp (c * xi) - 1)
  have h2 : HasDerivAt (fun t ↦ (t / c) * xi * Real.exp (c * xi))
      ((1 / c) * xi * Real.exp (c * xi)) lam := by
    simpa using (((hasDerivAt_id lam).div_const c).mul_const xi).mul_const (Real.exp (c * xi))
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma hasDerivAt_auxB_c (xi lam c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t ↦ ogeGAuxB xi lam t) (ogeGAuxE xi lam c) c := by
  simp_rw [ogeGAuxB_def]
  have hc2 : (c ^ 2) ≠ 0 := pow_ne_zero 2 hc.ne'
  have hinv1 : HasDerivAt (fun t ↦ -(lam / t ^ 2)) (lam * ((2 * c) / (c ^ 2) ^ 2)) c := by
    have hp : HasDerivAt (fun t ↦ t ^ 2) (2 * c) c := by
      simpa using hasDerivAt_pow 2 c
    exact ((hp.inv hc2).const_mul lam).neg.congr_deriv (by ring)
  have he1 : HasDerivAt (fun t ↦ Real.exp (t * xi) - 1) (Real.exp (c * xi) * xi) c := by
    simpa using ((hasDerivAt_id c).mul_const xi).exp.sub_const 1
  have hterm1 := hinv1.mul he1
  have hinv2 : HasDerivAt (fun t ↦ lam / t) (lam * (-c⁻¹ ^ 2)) c := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hc.ne').const_mul lam
  have he2 : HasDerivAt (fun t ↦ xi * Real.exp (t * xi)) (xi * (Real.exp (c * xi) * xi)) c := by
    simpa using (((hasDerivAt_id c).mul_const xi).exp).const_mul xi
  have hterm2 : HasDerivAt (fun t ↦ (lam / t) * xi * Real.exp (t * xi))
      (lam * (-c⁻¹ ^ 2) * (xi * Real.exp (c * xi)) + (lam / c) * (xi * (Real.exp (c * xi) * xi)))
      c :=
    (hinv2.mul he2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ mul_assoc _ _ _)
  refine (hterm1.add hterm2).congr_deriv ?_
  rw [ogeGAuxE_def]
  field_simp
  ring

private lemma hasDerivAt_curve_prod_G {f G : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hG : HasDerivAt G (g' * G t₀) t₀) :
    HasDerivAt (fun t ↦ f t * G t) ((f' + f t₀ * g') * G t₀) t₀ := by
  refine (hf.mul hG).congr_deriv ?_
  ring

private lemma hasDerivAt_curve_frac_G {f G : ℝ → ℝ} {f' g' t₀ α : ℝ}
    (hf : HasDerivAt f f' t₀) (hG : HasDerivAt G (g' * G t₀) t₀)
    (hG1 : 1 < G t₀) (hα : 0 < α) :
    HasDerivAt (fun t ↦ f t * (G t / (Real.exp (α * (G t - 1)) - 1)))
      (((f' * (1 - Real.exp (-α * (G t₀ - 1))) +
          f t₀ * g' * (1 - α * G t₀ - Real.exp (-α * (G t₀ - 1)))) *
          (G t₀ * Real.exp (-α * (G t₀ - 1)))) /
        (1 - Real.exp (-α * (G t₀ - 1))) ^ 2) t₀ := by
  have hpos : 0 < α * (G t₀ - 1) := mul_pos hα (sub_pos.mpr hG1)
  have h2_ne : 1 - Real.exp (-α * (G t₀ - 1)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have hdiv := hasDerivAt_G_div_exp hG hG1 hα
  refine (hf.mul hdiv).congr_deriv ?_
  rw [mul_assoc g' (G t₀) _, exp_frac_G_eq hpos, exp_frac_D_eq hpos]
  field_simp

/-! ### Differentiating the First-Order Score Functions -/

/-- Partial derivative of `ogeGScoreBeta` with respect to $\beta$ equals `ogeGHessBetaBeta`. -/
theorem hasDerivAt_ogeGScoreBeta_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (_hα : 0 < α) (_hlam : 0 < lam) (_hc : 0 < c) (hβ : 0 < β) (_hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreBeta x α lam c t) (ogeGHessBetaBeta x α lam c β) β := by
  simp only [ogeGScoreBeta_def]
  have hdiv : HasDerivAt (fun t ↦ (n : ℝ) / t) (-(n : ℝ) / β ^ 2) β := by
    have hinv := (hasDerivAt_inv hβ.ne').const_mul (n : ℝ)
    simpa [div_eq_mul_inv] using hinv.congr_deriv (by field_simp)
  refine (hdiv.add_const _).congr_deriv ?_
  rw [ogeGHessBetaBeta_def]

/-- `deriv` form of `hasDerivAt_ogeGScoreBeta_beta`. -/
theorem deriv_ogeGScoreBeta_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreBeta x α lam c t) β = ogeGHessBetaBeta x α lam c β :=
  (hasDerivAt_ogeGScoreBeta_beta hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreBeta` with respect to $\alpha$ equals `ogeGHessAlphaBeta`. -/
theorem hasDerivAt_ogeGScoreBeta_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreBeta x t lam c β) (ogeGHessAlphaBeta x α lam c β) α := by
  simp only [ogeGScoreBeta_def]
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ Real.log
          (1 - Real.exp (-t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))))
        (((Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) *
            Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))) α := by
    intro i _
    set u := Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1
    have hu_pos : 0 < u := sub_pos.mpr (gompertz_gt_one hlam hc (hx i))
    have hu : HasDerivAt (fun t ↦ t * u) (1 * u) α := (hasDerivAt_id α).mul_const u
    have hlog := hasDerivAt_log_one_sub_exp_neg_hess hu (mul_pos hα hu_pos)
    refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by rw [neg_mul])).congr_deriv
      ?_
    rw [one_mul, exp_frac_sub_one_eq (mul_pos hα hu_pos)]
  refine ((hasDerivAt_fun_sum_hess hterms).const_add ((n : ℝ) / β)).congr_deriv ?_
  rw [ogeGHessAlphaBeta_def]

/-- `deriv` form of `hasDerivAt_ogeGScoreBeta_alpha`. -/
theorem deriv_ogeGScoreBeta_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreBeta x t lam c β) α = ogeGHessAlphaBeta x α lam c β :=
  (hasDerivAt_ogeGScoreBeta_alpha hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreBeta` with respect to $\lambda$ equals `ogeGHessLamBeta`. -/
theorem hasDerivAt_ogeGScoreBeta_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreBeta x α t c β) (ogeGHessLamBeta x α lam c β) lam := by
  simp only [ogeGScoreBeta_def]
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ Real.log
          (1 - Real.exp (-α * (Real.exp ((t / c) * (Real.exp (c * x i) - 1)) - 1))))
        ((α / c) * (((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))))) lam := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hpos : 0 < α * (G - 1) := mul_pos hα (sub_pos.mpr hG1)
    have hu := ((hasDerivAt_gompertz_lam (x i) lam c).sub_const 1).const_mul α
    refine ((hasDerivAt_log_one_sub_exp_neg_hess hu hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [neg_mul])).congr_deriv ?_
    rw [ogeGAuxA_def, show α * ((1 / c) * (Real.exp (c * x i) - 1) * G) =
        (α / c) * (Real.exp (c * x i) - 1) * G by ring,
      mul_div_assoc, exp_frac_G_eq hpos]
    ring
  refine ((hasDerivAt_fun_sum_hess hterms).const_add ((n : ℝ) / β)).congr_deriv ?_
  rw [ogeGHessLamBeta_def, Finset.mul_sum]

/-- `deriv` form of `hasDerivAt_ogeGScoreBeta_lam`. -/
theorem deriv_ogeGScoreBeta_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreBeta x α t c β) lam = ogeGHessLamBeta x α lam c β :=
  (hasDerivAt_ogeGScoreBeta_lam hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreBeta` with respect to $c$ equals `ogeGHessCBeta`. -/
theorem hasDerivAt_ogeGScoreBeta_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreBeta x α lam t β) (ogeGHessCBeta x α lam c β) c := by
  simp only [ogeGScoreBeta_def]
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ Real.log
          (1 - Real.exp (-α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1))))
        (α * ((ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))))) c := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hpos : 0 < α * (G - 1) := mul_pos hα (sub_pos.mpr hG1)
    have hu := ((hasDerivAt_gompertz_c (xi := x i) (lam := lam) hc).sub_const 1).const_mul α
    refine ((hasDerivAt_log_one_sub_exp_neg_hess hu hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [neg_mul])).congr_deriv ?_
    rw [ogeGAuxA_def, show α * (ogeGAuxB (x i) lam c * G) =
        α * ogeGAuxB (x i) lam c * G by ring,
      mul_div_assoc, exp_frac_G_eq hpos]
    ring
  refine ((hasDerivAt_fun_sum_hess hterms).const_add ((n : ℝ) / β)).congr_deriv ?_
  rw [ogeGHessCBeta_def, Finset.mul_sum]

/-- `deriv` form of `hasDerivAt_ogeGScoreBeta_c`. -/
theorem deriv_ogeGScoreBeta_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreBeta x α lam t β) c = ogeGHessCBeta x α lam c β :=
  (hasDerivAt_ogeGScoreBeta_c hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreAlpha` with respect to $\beta$ equals `ogeGHessAlphaBeta`. -/
theorem hasDerivAt_ogeGScoreAlpha_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreAlpha x α lam c t) (ogeGHessAlphaBeta x α lam c β) β := by
  simp only [ogeGScoreAlpha_def]
  set S := ∑ i, (1 - Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
    (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)
  have hlin : HasDerivAt (fun t ↦ (t - 1) * S) (1 * S) β :=
    ((hasDerivAt_id β).sub_const 1).mul_const S
  refine (hlin.const_sub _).congr_deriv ?_
  rw [ogeGHessAlphaBeta_def, one_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) :=
    mul_pos hα (sub_pos.mpr (gompertz_gt_one hlam hc (hx i)))
  rw [← neg_div, neg_sub, exp_frac_sub_one_eq hpos]

/-- `deriv` form of `hasDerivAt_ogeGScoreAlpha_beta`. -/
theorem deriv_ogeGScoreAlpha_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreAlpha x α lam c t) β = ogeGHessAlphaBeta x α lam c β :=
  (hasDerivAt_ogeGScoreAlpha_beta hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreAlpha` with respect to $\alpha$ equals
`ogeGHessAlphaAlpha`. -/
theorem hasDerivAt_ogeGScoreAlpha_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreAlpha x t lam c β) (ogeGHessAlphaAlpha x α lam c β) α := by
  simp only [ogeGScoreAlpha_def]
  have hdiv : HasDerivAt (fun t ↦ (n : ℝ) / t) (-(n : ℝ) / α ^ 2) α := by
    have hinv := (hasDerivAt_inv hα.ne').const_mul (n : ℝ)
    simpa [div_eq_mul_inv] using hinv.congr_deriv (by field_simp)
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ (1 - Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
        (((Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) ^ 2 *
            Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) α := by
    intro i _
    have hu_pos : 0 < Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1 :=
      sub_pos.mpr (gompertz_gt_one hlam hc (hx i))
    simpa only [sub_add_cancel] using hasDerivAt_one_sub_add_one_div_exp hu_pos hα
  have hsum := (hasDerivAt_fun_sum_hess hterms).const_mul (β - 1)
  refine ((hdiv.sub_const _).sub hsum).congr_deriv ?_
  rw [ogeGHessAlphaAlpha_def]

/-- `deriv` form of `hasDerivAt_ogeGScoreAlpha_alpha`. -/
theorem deriv_ogeGScoreAlpha_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreAlpha x t lam c β) α = ogeGHessAlphaAlpha x α lam c β :=
  (hasDerivAt_ogeGScoreAlpha_alpha hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreAlpha` with respect to $\lambda$ equals
`ogeGHessLamAlpha`. -/
theorem hasDerivAt_ogeGScoreAlpha_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreAlpha x α t c β) (ogeGHessLamAlpha x α lam c β) lam := by
  simp only [ogeGScoreAlpha_def]
  have h1 : HasDerivAt (fun t ↦ ∑ i, (Real.exp ((t / c) * (Real.exp (c * x i) - 1)) - 1))
      ((1 / c) * ∑ i, (Real.exp (c * x i) - 1) *
        Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) lam := by
    rw [Finset.mul_sum]
    exact hasDerivAt_fun_sum_hess fun i _ ↦
      ((hasDerivAt_gompertz_lam (x i) lam c).sub_const 1).congr_deriv (by ring)
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ (1 - Real.exp ((t / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (α * (Real.exp ((t / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
        (-(1 / c) * (((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c *
            ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2))
        lam := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hpos : 0 < α * (G - 1) := mul_pos hα (sub_pos.mpr hG1)
    have hd := hasDerivAt_one_sub_G_div_exp (hasDerivAt_gompertz_lam (x i) lam c) hG1 hα
    refine hd.congr_deriv ?_
    rw [ogeGAuxA_def, ogeGAuxC_def,
      show -((1 / c) * (Real.exp (c * x i) - 1) * G) *
          ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2) =
        -(1 / c) * ((Real.exp (c * x i) - 1) *
          (G * ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2))) by ring,
      exp_frac_C_eq hpos]
    ring
  have h2 : HasDerivAt
      (fun t ↦ (β - 1) * ∑ i, (1 - Real.exp ((t / c) * (Real.exp (c * x i) - 1))) /
        (Real.exp (α * (Real.exp ((t / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
      (((β - 1) * -(1 / c)) * ∑ i,
        ((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c * ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) lam := by
    refine ((hasDerivAt_fun_sum_hess h2_terms).const_mul (β - 1)).congr_deriv ?_
    simp only [← Finset.mul_sum]
    ring
  refine (((hasDerivAt_const lam ((n : ℝ) / α)).sub h1).sub h2).congr_deriv ?_
  rw [ogeGHessLamAlpha_def]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreAlpha_lam`. -/
theorem deriv_ogeGScoreAlpha_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreAlpha x α t c β) lam = ogeGHessLamAlpha x α lam c β :=
  (hasDerivAt_ogeGScoreAlpha_lam hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreAlpha` with respect to $c$ equals `ogeGHessCAlpha`. -/
theorem hasDerivAt_ogeGScoreAlpha_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreAlpha x α lam t β) (ogeGHessCAlpha x α lam c β) c := by
  simp only [ogeGScoreAlpha_def]
  have h1 : HasDerivAt (fun t ↦ ∑ i, (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1))
      (∑ i, ogeGAuxB (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) c :=
    hasDerivAt_fun_sum_hess fun i _ ↦ (hasDerivAt_gompertz_c (xi := x i) hc).sub_const 1
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ (1 - Real.exp ((lam / t) * (Real.exp (t * x i) - 1))) /
          (Real.exp (α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1)) - 1))
        (-((ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c * ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2))
        c := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hpos : 0 < α * (G - 1) := mul_pos hα (sub_pos.mpr hG1)
    have hd := hasDerivAt_one_sub_G_div_exp (hasDerivAt_gompertz_c (xi := x i) hc) hG1 hα
    refine hd.congr_deriv ?_
    rw [ogeGAuxA_def, ogeGAuxC_def,
      show -(ogeGAuxB (x i) lam c * G) *
          ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2) =
        -(ogeGAuxB (x i) lam c *
          (G * ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2))) by ring,
      exp_frac_C_eq hpos]
    ring
  have h2 := (hasDerivAt_fun_sum_hess h2_terms).const_mul (β - 1)
  refine (((hasDerivAt_const c ((n : ℝ) / α)).sub h1).sub h2).congr_deriv ?_
  rw [ogeGHessCAlpha_def, Finset.sum_neg_distrib]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreAlpha_c`. -/
theorem deriv_ogeGScoreAlpha_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreAlpha x α lam t β) c = ogeGHessCAlpha x α lam c β :=
  (hasDerivAt_ogeGScoreAlpha_c hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreLam` with respect to $\beta$ equals `ogeGHessLamBeta`. -/
theorem hasDerivAt_ogeGScoreLam_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreLam x α lam c t) (ogeGHessLamBeta x α lam c β) β := by
  simp only [ogeGScoreLam_def]
  set S := ∑ i, ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
    (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)
  have hlin : HasDerivAt (fun t ↦ (α * (t - 1) / c) * S) ((α / c) * S) β := by
    have hcoeff : HasDerivAt (fun t ↦ α * (t - 1) / c) (α * 1 / c) β :=
      (((hasDerivAt_id β).sub_const 1).const_mul α).div_const c
    simpa using hcoeff.mul_const S
  refine (hlin.const_add _).congr_deriv ?_
  rw [ogeGHessLamBeta_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) :=
    mul_pos hα (sub_pos.mpr (gompertz_gt_one hlam hc (hx i)))
  rw [mul_div_assoc, exp_frac_G_eq hpos, ogeGAuxA_def]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreLam_beta`. -/
theorem deriv_ogeGScoreLam_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreLam x α lam c t) β = ogeGHessLamBeta x α lam c β :=
  (hasDerivAt_ogeGScoreLam_beta hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreLam` with respect to $\alpha$ equals `ogeGHessLamAlpha`. -/
theorem hasDerivAt_ogeGScoreLam_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreLam x t lam c β) (ogeGHessLamAlpha x α lam c β) α := by
  simp only [ogeGScoreLam_def]
  set S1 := ∑ i, (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
  have h1 : HasDerivAt (fun t ↦ (t / c) * S1) ((1 / c) * S1) α := by
    simpa using ((hasDerivAt_id α).div_const c).mul_const S1
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) *
          (t / (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)))
        (((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c * ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) α := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hpos : 0 < α * (G - 1) := mul_pos hα (sub_pos.mpr hG1)
    have hd := (hasDerivAt_alpha_div_exp_sub_one (sub_pos.mpr hG1) hα).const_mul
      ((Real.exp (c * x i) - 1) * G)
    refine hd.congr_deriv ?_
    rw [ogeGAuxA_def, ogeGAuxC_def,
      show (Real.exp (c * x i) - 1) * G *
          ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2) =
        (Real.exp (c * x i) - 1) *
          (G * ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2)) by ring,
      exp_frac_C_eq hpos]
    ring
  have h2 : HasDerivAt
      (fun t ↦ (t * (β - 1) / c) * ∑ i,
        ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
      (((β - 1) / c) * ∑ i,
        ((Real.exp (c * x i) - 1) * ogeGAuxA (x i) α lam c * ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) α := by
    have heq : (fun t ↦ (t * (β - 1) / c) * ∑ i,
        ((Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)) =
        (fun t ↦ ((β - 1) / c) * ∑ i,
          (Real.exp (c * x i) - 1) * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) *
            (t / (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))) := by
      ext t
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    exact (hasDerivAt_fun_sum_hess h2_terms).const_mul ((β - 1) / c)
  refine (((hasDerivAt_const α _).sub h1).add h2).congr_deriv ?_
  rw [ogeGHessLamAlpha_def]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreLam_alpha`. -/
theorem deriv_ogeGScoreLam_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreLam x t lam c β) α = ogeGHessLamAlpha x α lam c β :=
  (hasDerivAt_ogeGScoreLam_alpha hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreLam` with respect to $\lambda$ equals `ogeGHessLamLam`. -/
theorem hasDerivAt_ogeGScoreLam_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreLam x α t c β) (ogeGHessLamLam x α lam c β) lam := by
  simp only [ogeGScoreLam_def]
  have hdiv : HasDerivAt (fun t ↦ (n : ℝ) / t) (-(n : ℝ) / lam ^ 2) lam := by
    have hinv := (hasDerivAt_inv hlam.ne').const_mul (n : ℝ)
    simpa [div_eq_mul_inv] using hinv.congr_deriv (by field_simp)
  have h1_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ (Real.exp (c * x i) - 1) * Real.exp ((t / c) * (Real.exp (c * x i) - 1)))
        ((1 / c) * ((Real.exp (c * x i) - 1) ^ 2 *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1)))) lam := by
    intro i _
    refine ((hasDerivAt_gompertz_lam (x i) lam c).const_mul (Real.exp (c * x i) - 1)).congr_deriv ?_
    ring
  have h1 := (hasDerivAt_fun_sum_hess h1_terms).const_mul (α / c)
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ ((Real.exp (c * x i) - 1) * Real.exp ((t / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (α * (Real.exp ((t / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
        ((1 / c) * (((Real.exp (c * x i) - 1) ^ 2 * ogeGAuxA (x i) α lam c *
            ogeGAuxD (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2))
        lam := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hpos : 0 < α * (G - 1) := mul_pos hα (sub_pos.mpr hG1)
    have hd := (hasDerivAt_G_div_exp (hasDerivAt_gompertz_lam (x i) lam c) hG1 hα).const_mul
      (Real.exp (c * x i) - 1)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp only [mul_div_assoc])
      |>.congr_deriv ?_
    rw [ogeGAuxA_def, ogeGAuxD_def,
      show (Real.exp (c * x i) - 1) * ((1 / c) * (Real.exp (c * x i) - 1) * G *
          ((Real.exp (α * (G - 1)) - 1 - α * G * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2)) =
        (1 / c) * (Real.exp (c * x i) - 1) ^ 2 *
          (G * ((Real.exp (α * (G - 1)) - 1 - α * G * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2)) by ring,
      exp_frac_D_eq hpos]
    ring
  have h2 := (hasDerivAt_fun_sum_hess h2_terms).const_mul (α * (β - 1) / c)
  refine (((hdiv.add_const _).sub h1).add h2).congr_deriv ?_
  rw [ogeGHessLamLam_def, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreLam_lam`. -/
theorem deriv_ogeGScoreLam_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreLam x α t c β) lam = ogeGHessLamLam x α lam c β :=
  (hasDerivAt_ogeGScoreLam_lam hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreLam` with respect to $c$ equals `ogeGHessCLam`. -/
theorem hasDerivAt_ogeGScoreLam_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreLam x α lam t β) (ogeGHessCLam x α lam c β) c := by
  simp only [ogeGScoreLam_def]
  have hlin_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t ↦ (1 / t) * (Real.exp (t * x i) - 1))
        ((1 / lam) * ogeGAuxB (x i) lam c) c := by
    intro i _
    refine (hasDerivAt_inv_c_mul_exp_sub_one (xi := x i) hc).congr_deriv ?_
    rw [ogeGAuxB_def]
    field_simp
  have hlin : HasDerivAt (fun t ↦ (1 / t) * ∑ i, (Real.exp (t * x i) - 1))
      ((1 / lam) * ∑ i, ogeGAuxB (x i) lam c) c := by
    have heq : (fun t ↦ (1 / t) * ∑ i, (Real.exp (t * x i) - 1)) =
        (fun t ↦ ∑ i, (1 / t) * (Real.exp (t * x i) - 1)) :=
      funext fun t ↦ Finset.mul_sum _ _ _
    rw [heq, Finset.mul_sum]
    exact hasDerivAt_fun_sum_hess hlin_terms
  have h1_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ ((1 / t) * (Real.exp (t * x i) - 1)) *
          Real.exp ((lam / t) * (Real.exp (t * x i) - 1)))
        ((1 / c) * (-(1 / c) * (Real.exp (c * x i) - 1) + x i * Real.exp (c * x i) +
            ogeGAuxB (x i) lam c * (Real.exp (c * x i) - 1)) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) c := by
    intro i _
    have hp := hasDerivAt_curve_prod_G
      (hasDerivAt_inv_c_mul_exp_sub_one (xi := x i) hc)
      (hasDerivAt_gompertz_c (xi := x i) (lam := lam) hc)
    refine hp.congr_deriv ?_
    ring
  have h1 : HasDerivAt
      (fun t ↦ (α / t) * ∑ i,
        (Real.exp (t * x i) - 1) * Real.exp ((lam / t) * (Real.exp (t * x i) - 1)))
      ((α / c) * ∑ i,
        (-(1 / c) * (Real.exp (c * x i) - 1) + x i * Real.exp (c * x i) +
          ogeGAuxB (x i) lam c * (Real.exp (c * x i) - 1)) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) c := by
    have heq : (fun t ↦ (α / t) * ∑ i,
        (Real.exp (t * x i) - 1) * Real.exp ((lam / t) * (Real.exp (t * x i) - 1))) =
        (fun t ↦ α * ∑ i, ((1 / t) * (Real.exp (t * x i) - 1)) *
          Real.exp ((lam / t) * (Real.exp (t * x i) - 1))) := by
      ext t
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    refine ((hasDerivAt_fun_sum_hess h1_terms).const_mul α).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ ((1 / t) * (Real.exp (t * x i) - 1)) *
          (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) /
            (Real.exp (α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1)) - 1)))
        ((1 / lam) *
          ((((1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) +
              (lam / c) * (Real.exp (c * x i) - 1) * ogeGAuxD (x i) α lam c) *
            ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
            (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2))
        c := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hf : HasDerivAt (fun t ↦ (1 / t) * (Real.exp (t * x i) - 1))
        ((1 / lam) * ogeGAuxB (x i) lam c) c := hlin_terms i (Finset.mem_univ i)
    have hc_curve := hasDerivAt_curve_frac_G hf (hasDerivAt_gompertz_c (xi := x i) hc) hG1 hα
    refine hc_curve.congr_deriv ?_
    dsimp only [G]
    rw [ogeGAuxA_def, ogeGAuxD_def]
    field_simp
  have h2 : HasDerivAt
      (fun t ↦ (α * (β - 1) / t) * ∑ i,
        ((Real.exp (t * x i) - 1) * Real.exp ((lam / t) * (Real.exp (t * x i) - 1))) /
          (Real.exp (α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1)) - 1))
      (((β - 1) * α / lam) * ∑ i,
        (((1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) +
            (lam / c) * (Real.exp (c * x i) - 1) * ogeGAuxD (x i) α lam c) *
          ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) c := by
    have heq : (fun t ↦ (α * (β - 1) / t) * ∑ i,
        ((Real.exp (t * x i) - 1) * Real.exp ((lam / t) * (Real.exp (t * x i) - 1))) /
          (Real.exp (α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1)) - 1)) =
        (fun t ↦ ((β - 1) * α) * ∑ i, ((1 / t) * (Real.exp (t * x i) - 1)) *
          (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) /
            (Real.exp (α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1)) - 1))) := by
      ext t
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    refine ((hasDerivAt_fun_sum_hess h2_terms).const_mul ((β - 1) * α)).congr_deriv ?_
    rw [← Finset.mul_sum]
    ring
  refine (((hasDerivAt_const c _).add hlin).sub h1).add h2 |>.congr_deriv ?_
  rw [ogeGHessCLam_def]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreLam_c`. -/
theorem deriv_ogeGScoreLam_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreLam x α lam t β) c = ogeGHessCLam x α lam c β :=
  (hasDerivAt_ogeGScoreLam_c hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreC` with respect to $\beta$ equals `ogeGHessCBeta`. -/
theorem hasDerivAt_ogeGScoreC_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreC x α lam c t) (ogeGHessCBeta x α lam c β) β := by
  simp only [ogeGScoreC_def]
  set S := ∑ i, (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
    (Real.exp (α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)
  have hlin : HasDerivAt (fun t ↦ (t - 1) * α * S) (α * S) β := by
    have hcoeff : HasDerivAt (fun t ↦ (t - 1) * α) (1 * α) β :=
      ((hasDerivAt_id β).sub_const 1).mul_const α
    simpa using hcoeff.mul_const S
  refine (hlin.const_add _).congr_deriv ?_
  rw [ogeGHessCBeta_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1) :=
    mul_pos hα (sub_pos.mpr (gompertz_gt_one hlam hc (hx i)))
  rw [mul_div_assoc, exp_frac_G_eq hpos, ogeGAuxA_def, ogeGAuxB_eq_ogeGTau]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreC_beta`. -/
theorem deriv_ogeGScoreC_beta {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreC x α lam c t) β = ogeGHessCBeta x α lam c β :=
  (hasDerivAt_ogeGScoreC_beta hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreC` with respect to $\alpha$ equals `ogeGHessCAlpha`. -/
theorem hasDerivAt_ogeGScoreC_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreC x t lam c β) (ogeGHessCAlpha x α lam c β) α := by
  simp only [ogeGScoreC_def]
  set S1 := ∑ i, ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
  have h1 : HasDerivAt (fun t ↦ t * S1) (1 * S1) α := (hasDerivAt_id α).mul_const S1
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) *
          (t / (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)))
        ((ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c * ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) α := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hpos : 0 < α * (G - 1) := mul_pos hα (sub_pos.mpr hG1)
    have hd := (hasDerivAt_alpha_div_exp_sub_one (sub_pos.mpr hG1) hα).const_mul
      (ogeGTau (x i) lam c * G)
    refine hd.congr_deriv ?_
    rw [ogeGAuxA_def, ogeGAuxB_eq_ogeGTau, ogeGAuxC_def,
      show ogeGTau (x i) lam c * G *
          ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2) =
        ogeGTau (x i) lam c *
          (G * ((Real.exp (α * (G - 1)) - 1 - α * (G - 1) * Real.exp (α * (G - 1))) /
            (Real.exp (α * (G - 1)) - 1) ^ 2)) by ring,
      exp_frac_C_eq hpos]
    ring
  have h2 : HasDerivAt
      (fun t ↦ (β - 1) * t * ∑ i,
        (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
      ((β - 1) * ∑ i,
        (ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c * ogeGAuxC (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) α := by
    have heq : (fun t ↦ (β - 1) * t * ∑ i,
        (ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1)) =
        (fun t ↦ (β - 1) * ∑ i,
          ogeGTau (x i) lam c * Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) *
            (t / (Real.exp (t * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))) := by
      ext t
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    exact (hasDerivAt_fun_sum_hess h2_terms).const_mul (β - 1)
  refine (((hasDerivAt_const α _).sub h1).add h2).congr_deriv ?_
  rw [ogeGHessCAlpha_def]
  simp only [ogeGAuxB_eq_ogeGTau, one_mul, S1]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreC_alpha`. -/
theorem deriv_ogeGScoreC_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreC x t lam c β) α = ogeGHessCAlpha x α lam c β :=
  (hasDerivAt_ogeGScoreC_alpha hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreC` with respect to $\lambda$ equals `ogeGHessCLam`. -/
theorem hasDerivAt_ogeGScoreC_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreC x α t c β) (ogeGHessCLam x α lam c β) lam := by
  simp only [ogeGScoreC_def, ← ogeGAuxB_eq_ogeGTau]
  have hB : HasDerivAt (fun t ↦ ∑ i, ogeGAuxB (x i) t c)
      ((1 / lam) * ∑ i, ogeGAuxB (x i) lam c) lam := by
    have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t ↦ ogeGAuxB (x i) t c) ((1 / lam) * ogeGAuxB (x i) lam c) lam := by
      intro i _
      refine (hasDerivAt_auxB_lam (x i) lam c).congr_deriv ?_
      rw [ogeGAuxB_def]
      field_simp
    rw [Finset.mul_sum]
    exact hasDerivAt_fun_sum_hess hterms
  have h1_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ ogeGAuxB (x i) t c * Real.exp ((t / c) * (Real.exp (c * x i) - 1)))
        ((1 / c) * ((-(1 / c) * (Real.exp (c * x i) - 1) + x i * Real.exp (c * x i) +
            ogeGAuxB (x i) lam c * (Real.exp (c * x i) - 1)) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1)))) lam := by
    intro i _
    have hp := hasDerivAt_curve_prod_G
      (hasDerivAt_auxB_lam (x i) lam c)
      (hasDerivAt_gompertz_lam (x i) lam c)
    refine hp.congr_deriv ?_
    ring
  have h1 : HasDerivAt
      (fun t ↦ α * ∑ i, ogeGAuxB (x i) t c * Real.exp ((t / c) * (Real.exp (c * x i) - 1)))
      ((α / c) * ∑ i,
        (-(1 / c) * (Real.exp (c * x i) - 1) + x i * Real.exp (c * x i) +
          ogeGAuxB (x i) lam c * (Real.exp (c * x i) - 1)) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) lam := by
    refine ((hasDerivAt_fun_sum_hess h1_terms).const_mul α).congr_deriv ?_
    simp only [← Finset.mul_sum]
    ring
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ (ogeGAuxB (x i) t c * Real.exp ((t / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (α * (Real.exp ((t / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
        ((1 / lam) *
          ((((1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) +
              (lam / c) * (Real.exp (c * x i) - 1) * ogeGAuxD (x i) α lam c) *
            ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
            (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2))
        lam := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hf : HasDerivAt (fun t ↦ ogeGAuxB (x i) t c)
        ((1 / lam) * ogeGAuxB (x i) lam c) lam := by
      refine (hasDerivAt_auxB_lam (x i) lam c).congr_deriv ?_
      rw [ogeGAuxB_def]
      field_simp
    have hc_curve := hasDerivAt_curve_frac_G hf (hasDerivAt_gompertz_lam (x i) lam c) hG1 hα
    refine (hc_curve.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [mul_div_assoc])).congr_deriv ?_
    dsimp only [G]
    rw [ogeGAuxA_def, ogeGAuxD_def]
    field_simp
  have h2 : HasDerivAt
      (fun t ↦ (β - 1) * α * ∑ i,
        (ogeGAuxB (x i) t c * Real.exp ((t / c) * (Real.exp (c * x i) - 1))) /
          (Real.exp (α * (Real.exp ((t / c) * (Real.exp (c * x i) - 1)) - 1)) - 1))
      (((β - 1) * α / lam) * ∑ i,
        (((1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) +
            (lam / c) * (Real.exp (c * x i) - 1) * ogeGAuxD (x i) α lam c) *
          ogeGAuxA (x i) α lam c * ogeGAuxB (x i) lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) lam := by
    refine ((hasDerivAt_fun_sum_hess h2_terms).const_mul ((β - 1) * α)).congr_deriv ?_
    simp only [← Finset.mul_sum]
    ring
  refine (((hasDerivAt_const lam _).add hB).sub h1).add h2 |>.congr_deriv ?_
  rw [ogeGHessCLam_def]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreC_lam`. -/
theorem deriv_ogeGScoreC_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreC x α t c β) lam = ogeGHessCLam x α lam c β :=
  (hasDerivAt_ogeGScoreC_lam hα hlam hc hβ hx).deriv

/-- Partial derivative of `ogeGScoreC` with respect to $c$ equals `ogeGHessCC`. -/
theorem hasDerivAt_ogeGScoreC_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (_hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    HasDerivAt (fun t ↦ ogeGScoreC x α lam t β) (ogeGHessCC x α lam c β) c := by
  simp only [ogeGScoreC_def, ← ogeGAuxB_eq_ogeGTau]
  have hB : HasDerivAt (fun t ↦ ∑ i, ogeGAuxB (x i) lam t) (∑ i, ogeGAuxE (x i) lam c) c :=
    hasDerivAt_fun_sum_hess fun i _ ↦ hasDerivAt_auxB_c (x i) lam c hc
  have h1_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ ogeGAuxB (x i) lam t * Real.exp ((lam / t) * (Real.exp (t * x i) - 1)))
        ((ogeGAuxE (x i) lam c + ogeGAuxB (x i) lam c ^ 2) *
          Real.exp ((lam / c) * (Real.exp (c * x i) - 1))) c := by
    intro i _
    have hp := hasDerivAt_curve_prod_G
      (hasDerivAt_auxB_c (x i) lam c hc)
      (hasDerivAt_gompertz_c (xi := x i) (lam := lam) hc)
    refine hp.congr_deriv ?_
    ring
  have h1 := (hasDerivAt_fun_sum_hess h1_terms).const_mul α
  have h2_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun t ↦ (ogeGAuxB (x i) lam t * Real.exp ((lam / t) * (Real.exp (t * x i) - 1))) /
          (Real.exp (α * (Real.exp ((lam / t) * (Real.exp (t * x i) - 1)) - 1)) - 1))
        (((ogeGAuxB (x i) lam c ^ 2 * ogeGAuxD (x i) α lam c +
            ogeGAuxE (x i) lam c *
              (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1)))) *
          ogeGAuxA (x i) α lam c) /
          (1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x i) - 1)) - 1))) ^ 2) c := by
    intro i _
    set G := Real.exp ((lam / c) * (Real.exp (c * x i) - 1))
    have hG1 : 1 < G := gompertz_gt_one hlam hc (hx i)
    have hc_curve := hasDerivAt_curve_frac_G
      (hasDerivAt_auxB_c (x i) lam c hc) (hasDerivAt_gompertz_c (xi := x i) hc) hG1 hα
    refine (hc_curve.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [mul_div_assoc])).congr_deriv ?_
    rw [ogeGAuxA_def, ogeGAuxD_def]
    ring
  have h2 := (hasDerivAt_fun_sum_hess h2_terms).const_mul ((β - 1) * α)
  refine (((hasDerivAt_const c _).add hB).sub h1).add h2 |>.congr_deriv ?_
  rw [ogeGHessCC_def]
  ring

/-- `deriv` form of `hasDerivAt_ogeGScoreC_c`. -/
theorem deriv_ogeGScoreC_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreC x α lam t β) c = ogeGHessCC x α lam c β :=
  (hasDerivAt_ogeGScoreC_c hα hlam hc hβ hx).deriv

/-! ### Equality of Mixed Second Partial Derivatives -/

/-- Equality of mixed partial derivatives $\partial^2 L / \partial \beta \partial \alpha =
\partial^2 L / \partial \alpha \partial \beta$. -/
theorem deriv_ogeGScoreAlpha_beta_eq_deriv_ogeGScoreBeta_alpha {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreAlpha x α lam c t) β =
      deriv (fun t ↦ ogeGScoreBeta x t lam c β) α := by
  rw [deriv_ogeGScoreAlpha_beta hα hlam hc hβ hx, deriv_ogeGScoreBeta_alpha hα hlam hc hβ hx]

/-- Equality of mixed partial derivatives $\partial^2 L / \partial \beta \partial \lambda =
\partial^2 L / \partial \lambda \partial \beta$. -/
theorem deriv_ogeGScoreLam_beta_eq_deriv_ogeGScoreBeta_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreLam x α lam c t) β =
      deriv (fun t ↦ ogeGScoreBeta x α t c β) lam := by
  rw [deriv_ogeGScoreLam_beta hα hlam hc hβ hx, deriv_ogeGScoreBeta_lam hα hlam hc hβ hx]

/-- Equality of mixed partial derivatives $\partial^2 L / \partial \beta \partial c =
\partial^2 L / \partial c \partial \beta$. -/
theorem deriv_ogeGScoreC_beta_eq_deriv_ogeGScoreBeta_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreC x α lam c t) β =
      deriv (fun t ↦ ogeGScoreBeta x α lam t β) c := by
  rw [deriv_ogeGScoreC_beta hα hlam hc hβ hx, deriv_ogeGScoreBeta_c hα hlam hc hβ hx]

/-- Equality of mixed partial derivatives $\partial^2 L / \partial \alpha \partial \lambda =
\partial^2 L / \partial \lambda \partial \alpha$. -/
theorem deriv_ogeGScoreLam_alpha_eq_deriv_ogeGScoreAlpha_lam {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreLam x t lam c β) α =
      deriv (fun t ↦ ogeGScoreAlpha x α t c β) lam := by
  rw [deriv_ogeGScoreLam_alpha hα hlam hc hβ hx, deriv_ogeGScoreAlpha_lam hα hlam hc hβ hx]

/-- Equality of mixed partial derivatives $\partial^2 L / \partial \alpha \partial c =
\partial^2 L / \partial c \partial \alpha$. -/
theorem deriv_ogeGScoreC_alpha_eq_deriv_ogeGScoreAlpha_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreC x t lam c β) α =
      deriv (fun t ↦ ogeGScoreAlpha x α lam t β) c := by
  rw [deriv_ogeGScoreC_alpha hα hlam hc hβ hx, deriv_ogeGScoreAlpha_c hα hlam hc hβ hx]

/-- Equality of mixed partial derivatives $\partial^2 L / \partial \lambda \partial c =
\partial^2 L / \partial c \partial \lambda$. -/
theorem deriv_ogeGScoreC_lam_eq_deriv_ogeGScoreLam_c {x : Fin n → ℝ} {α lam c β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hx : ∀ i, 0 < x i) :
    deriv (fun t ↦ ogeGScoreC x α t c β) lam =
      deriv (fun t ↦ ogeGScoreLam x α lam t β) c := by
  rw [deriv_ogeGScoreC_lam hα hlam hc hβ hx, deriv_ogeGScoreLam_c hα hlam hc hβ hx]

/-! ### Observed Fisher Information Matrix and Confidence Intervals -/

/-- Observed Fisher information matrix $I_0(\alpha, \lambda, c, \beta)$ of the
$\mathrm{OGE\text{-}G}$ distribution, given by the negative Hessian of the log-likelihood in
parameter order $(\alpha, \lambda, c, \beta)$ indexed by `0, 1, 2, 3 : Fin 4`. -/
@[expose] def ogeGObservedInfoMatrix (x : Fin n → ℝ) (α lam c β : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => -ogeGHessAlphaAlpha x α lam c β
    | ⟨0, _⟩, ⟨1, _⟩ => -ogeGHessLamAlpha x α lam c β
    | ⟨0, _⟩, ⟨2, _⟩ => -ogeGHessCAlpha x α lam c β
    | ⟨0, _⟩, ⟨3, _⟩ => -ogeGHessAlphaBeta x α lam c β
    | ⟨1, _⟩, ⟨0, _⟩ => -ogeGHessLamAlpha x α lam c β
    | ⟨1, _⟩, ⟨1, _⟩ => -ogeGHessLamLam x α lam c β
    | ⟨1, _⟩, ⟨2, _⟩ => -ogeGHessCLam x α lam c β
    | ⟨1, _⟩, ⟨3, _⟩ => -ogeGHessLamBeta x α lam c β
    | ⟨2, _⟩, ⟨0, _⟩ => -ogeGHessCAlpha x α lam c β
    | ⟨2, _⟩, ⟨1, _⟩ => -ogeGHessCLam x α lam c β
    | ⟨2, _⟩, ⟨2, _⟩ => -ogeGHessCC x α lam c β
    | ⟨2, _⟩, ⟨3, _⟩ => -ogeGHessCBeta x α lam c β
    | ⟨3, _⟩, ⟨0, _⟩ => -ogeGHessAlphaBeta x α lam c β
    | ⟨3, _⟩, ⟨1, _⟩ => -ogeGHessLamBeta x α lam c β
    | ⟨3, _⟩, ⟨2, _⟩ => -ogeGHessCBeta x α lam c β
    | ⟨3, _⟩, ⟨3, _⟩ => -ogeGHessBetaBeta x α lam c β

/-- Unfolding lemma for `ogeGObservedInfoMatrix`. -/
theorem ogeGObservedInfoMatrix_def (x : Fin n → ℝ) (α lam c β : ℝ) :
    ogeGObservedInfoMatrix x α lam c β =
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => -ogeGHessAlphaAlpha x α lam c β
        | ⟨0, _⟩, ⟨1, _⟩ => -ogeGHessLamAlpha x α lam c β
        | ⟨0, _⟩, ⟨2, _⟩ => -ogeGHessCAlpha x α lam c β
        | ⟨0, _⟩, ⟨3, _⟩ => -ogeGHessAlphaBeta x α lam c β
        | ⟨1, _⟩, ⟨0, _⟩ => -ogeGHessLamAlpha x α lam c β
        | ⟨1, _⟩, ⟨1, _⟩ => -ogeGHessLamLam x α lam c β
        | ⟨1, _⟩, ⟨2, _⟩ => -ogeGHessCLam x α lam c β
        | ⟨1, _⟩, ⟨3, _⟩ => -ogeGHessLamBeta x α lam c β
        | ⟨2, _⟩, ⟨0, _⟩ => -ogeGHessCAlpha x α lam c β
        | ⟨2, _⟩, ⟨1, _⟩ => -ogeGHessCLam x α lam c β
        | ⟨2, _⟩, ⟨2, _⟩ => -ogeGHessCC x α lam c β
        | ⟨2, _⟩, ⟨3, _⟩ => -ogeGHessCBeta x α lam c β
        | ⟨3, _⟩, ⟨0, _⟩ => -ogeGHessAlphaBeta x α lam c β
        | ⟨3, _⟩, ⟨1, _⟩ => -ogeGHessLamBeta x α lam c β
        | ⟨3, _⟩, ⟨2, _⟩ => -ogeGHessCBeta x α lam c β
        | ⟨3, _⟩, ⟨3, _⟩ => -ogeGHessBetaBeta x α lam c β := rfl

/-- The observed Fisher information matrix is symmetric (`Mᵀ = M`). -/
theorem ogeGObservedInfoMatrix_transpose (x : Fin n → ℝ) (α lam c β : ℝ) :
    (ogeGObservedInfoMatrix x α lam c β)ᵀ = ogeGObservedInfoMatrix x α lam c β := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The observed Fisher information matrix satisfies `Matrix.IsSymm`. -/
theorem ogeGObservedInfoMatrix_isSymm (x : Fin n → ℝ) (α lam c β : ℝ) :
    (ogeGObservedInfoMatrix x α lam c β).IsSymm :=
  ogeGObservedInfoMatrix_transpose x α lam c β

/-- Symmetric two-sided asymptotic normal confidence interval
`[est - z * √var, est + z * √var]`. -/
@[expose] def ogeGConfidenceInterval (est var z : ℝ) : Set ℝ :=
  Set.Icc (est - z * Real.sqrt var) (est + z * Real.sqrt var)

/-- Unfolding lemma for `ogeGConfidenceInterval`. -/
theorem ogeGConfidenceInterval_def (est var z : ℝ) :
    ogeGConfidenceInterval est var z =
      Set.Icc (est - z * Real.sqrt var) (est + z * Real.sqrt var) := rfl

/-- Membership characterization for `ogeGConfidenceInterval`. -/
theorem mem_ogeGConfidenceInterval_iff (θ est var z : ℝ) :
    θ ∈ ogeGConfidenceInterval est var z ↔ |θ - est| ≤ z * Real.sqrt var := by
  rw [ogeGConfidenceInterval_def, Set.mem_Icc, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Width of the asymptotic confidence interval `ogeGConfidenceInterval est var z`. -/
theorem ogeGConfidenceInterval_width (est var z : ℝ) :
    (est + z * Real.sqrt var) - (est - z * Real.sqrt var) = 2 * z * Real.sqrt var := by
  ring

/-- Nonemptiness characterization for `ogeGConfidenceInterval`. -/
theorem ogeGConfidenceInterval_nonempty_iff (est var z : ℝ) :
    (ogeGConfidenceInterval est var z).Nonempty ↔ 0 ≤ z * Real.sqrt var := by
  rw [ogeGConfidenceInterval_def, Set.nonempty_Icc]
  constructor <;> intro h <;> linarith

/-- Lebesgue measure of `ogeGConfidenceInterval est var z`. -/
theorem volume_ogeGConfidenceInterval (est var z : ℝ) :
    MeasureTheory.volume (ogeGConfidenceInterval est var z) =
      ENNReal.ofReal (2 * z * Real.sqrt var) := by
  rw [ogeGConfidenceInterval_def, Real.volume_Icc, ogeGConfidenceInterval_width]

/-- Diameter `sSup - sInf` of a nonempty `ogeGConfidenceInterval est var z`. -/
theorem sSup_sub_sInf_ogeGConfidenceInterval {est var z : ℝ} (hz : 0 ≤ z * Real.sqrt var) :
    sSup (ogeGConfidenceInterval est var z) - sInf (ogeGConfidenceInterval est var z) =
      2 * z * Real.sqrt var := by
  have hle : est - z * Real.sqrt var ≤ est + z * Real.sqrt var := by linarith
  rw [ogeGConfidenceInterval_def, csSup_Icc hle, csInf_Icc hle]
  ring

/-! ### Aarset (1987) Real Data Application -/

/-- The 50 device failure times (in cycles/units) from Aarset (1987) analyzed in Section 6 of
`arXiv:1507.06400`. -/
@[expose] def aarsetData (i : Fin 50) : ℝ :=
  (#[0.1, 0.2, 1, 1, 1, 1, 1, 2, 3, 6, 7, 11, 12, 18, 18, 18, 18, 18, 21, 32, 36, 40, 45, 46,
    47, 50, 55, 60, 63, 63, 67, 67, 67, 67, 72, 75, 79, 82, 82, 83, 84, 84, 84, 85, 85, 85, 85,
    85, 86, 86] : Array ℝ)[i.1]

/-- Every observation in `aarsetData` is strictly positive. -/
theorem aarsetData_pos : ∀ i : Fin 50, 0 < aarsetData i := by
  intro i
  fin_cases i <;> norm_num [aarsetData]

/-- The 50 observations in `aarsetData` are ordered monotonically (nondecreasingly). -/
theorem aarsetData_monotone : Monotone aarsetData := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  fin_cases i <;> norm_num [aarsetData]

/-- The $\mathrm{OGE\text{-}G}$ sample likelihood on `aarsetData` is strictly positive at the
reported maximum likelihood estimates $\hat{\alpha} = 0.04$, $\hat{\lambda} = 0.000345$,
$\hat{c} = 0.078$, and $\hat{\beta} = 0.194$. -/
theorem ogeGLikelihood_aarsetData_pos :
    0 < ogeGLikelihood aarsetData (4 / 100) (345 / 1000000) (78 / 1000) (194 / 1000) :=
  ogeGLikelihood_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) aarsetData_pos

/-- Log-likelihood identity on `aarsetData` at the reported maximum likelihood estimates. -/
theorem ogeGLogLikelihood_aarsetData_eq :
    Real.log (ogeGLikelihood aarsetData (4 / 100) (345 / 1000000) (78 / 1000) (194 / 1000)) =
      ogeGLogLikelihood aarsetData (4 / 100) (345 / 1000000) (78 / 1000) (194 / 1000) :=
  log_ogeGLikelihood_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) aarsetData_pos

/-- The observed Fisher information matrix on `aarsetData` at the reported maximum likelihood
estimates is symmetric. -/
theorem ogeGObservedInfoMatrix_aarsetData_transpose :
    (ogeGObservedInfoMatrix aarsetData (4 / 100) (345 / 1000000) (78 / 1000) (194 / 1000))ᵀ =
      ogeGObservedInfoMatrix aarsetData (4 / 100) (345 / 1000000) (78 / 1000) (194 / 1000) :=
  ogeGObservedInfoMatrix_transpose aarsetData _ _ _ _

end Papers.arxiv_1507_06400
