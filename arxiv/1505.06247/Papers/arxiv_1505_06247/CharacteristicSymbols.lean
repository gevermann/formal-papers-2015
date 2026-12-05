module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze, "On a linear non-homogeneous ordinary
differential equation of the higher order whose coefficients are real-valued simple step
functions", arXiv:1505.06247 (v1), https://arxiv.org/abs/1505.06247. Original paper copyright (c)
2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CantorUniqueness.Basic
public import PaperLib.Analysis.Fourier.CantorUniqueness.Uniqueness
public import Papers.arxiv_1505_06247.StepPartitions

import Mathlib.Algebra.Polynomial.Roots

/-!
# Characteristic Symbols, Resolved Harmonic Series, and Step-Coefficient ODE Data

Even- and odd-order trigonometric characteristic symbols $\sigma_k, \omega_k$, resolved harmonic
coefficients, partial-sum differential operator identities, active differentiation order bounds,
polynomial symbol injectivity, and concrete step-coefficient benchmark data on $[-\pi, \pi[$:

1. Characteristic symbols `Papers.arxiv_1505_06247.sigmaConst`,
   `Papers.arxiv_1505_06247.omegaConst`, `Papers.arxiv_1505_06247.sigmaVar`, and
   `Papers.arxiv_1505_06247.omegaVar`, with mode-$0$ values, congruence, and scalar scaling laws.
2. Resolved harmonic coefficients `Papers.arxiv_1505_06247.resolvedCosCoeff` and
   `Papers.arxiv_1505_06247.resolvedSinCoeff`, and particular partial sums, limits, and series
   `Papers.arxiv_1505_06247.constCoeffParticularPartialSum`,
   `Papers.arxiv_1505_06247.constCoeffParticularLimit`,
   `Papers.arxiv_1505_06247.constCoeffParticularSeries`,
   `Papers.arxiv_1505_06247.varParticularSeries`, and
   `Papers.arxiv_1505_06247.varParticularSeriesUnitA0`.
3. Exact partial-sum differential operator identity
   `Papers.arxiv_1505_06247.sum_iteratedDeriv_constCoeffParticularPartialSum` when $A_0 \ne 0$ and
   $\sigma_k^2 + \omega_k^2 \ne 0$ for $k \ge 1$.
4. Active differentiation order `Papers.arxiv_1505_06247.activeOrder`, asymptotic symbol growth
   bound `Papers.arxiv_1505_06247.exists_pow_activeOrder_mul_resolvedCoeff_le`, weighted $\ell^1$
   summability, and limit agreement
   `Papers.arxiv_1505_06247.constCoeffParticularLimit_eq_constCoeffParticularSeries`.
5. Polynomial symbol injectivity `Papers.arxiv_1505_06247.eq_of_sigmaConst_eq_and_omegaConst_eq`
   and quadratic-Hölder constancy rigidity
   `Papers.arxiv_1505_06247.coeff_eq_at_neg_left_of_quadratic_holder`.
6. Concrete 22nd-order step-coefficient data `Papers.arxiv_1505_06247.ode41Val`,
   `Papers.arxiv_1505_06247.ode41Coeff`, `Papers.arxiv_1505_06247.ode41Branch` and 2nd-order
   constant data `Papers.arxiv_1505_06247.ode44Coeff`.

## Main declarations

- `Papers.arxiv_1505_06247.sigmaConst`, `Papers.arxiv_1505_06247.omegaConst`,
  `Papers.arxiv_1505_06247.sigmaVar`, `Papers.arxiv_1505_06247.omegaVar`: even and odd
  trigonometric characteristic symbols.
- `Papers.arxiv_1505_06247.resolvedCosCoeff`, `Papers.arxiv_1505_06247.resolvedSinCoeff`,
  `Papers.arxiv_1505_06247.constCoeffParticularPartialSum`,
  `Papers.arxiv_1505_06247.constCoeffParticularLimit`,
  `Papers.arxiv_1505_06247.constCoeffParticularSeries`,
  `Papers.arxiv_1505_06247.varParticularSeries`,
  `Papers.arxiv_1505_06247.varParticularSeriesUnitA0`: resolved harmonic coefficients and
  particular series.
- `Papers.arxiv_1505_06247.sum_iteratedDeriv_constCoeffParticularPartialSum`: exact differential
  operator identity on trigonometric partial sums.
- `Papers.arxiv_1505_06247.activeOrder`,
  `Papers.arxiv_1505_06247.exists_pow_activeOrder_mul_resolvedCoeff_le`,
  `Papers.arxiv_1505_06247.summable_pow_activeOrder_mul_resolvedCoeff`,
  `Papers.arxiv_1505_06247.summable_resolvedCoeff`,
  `Papers.arxiv_1505_06247.constCoeffParticularLimit_eq_constCoeffParticularSeries`: active order
  and weighted $\ell^1$ convergence.
- `Papers.arxiv_1505_06247.eq_of_sigmaConst_eq_and_omegaConst_eq`,
  `Papers.arxiv_1505_06247.coeff_eq_at_neg_left_of_quadratic_holder`:
  polynomial injectivity of symbols and constancy under quadratic-Hölder bounds.
- `Papers.arxiv_1505_06247.ode41Val`, `Papers.arxiv_1505_06247.ode41Coeff`,
  `Papers.arxiv_1505_06247.ode41Branch`,
  `Papers.arxiv_1505_06247.ode44Coeff`: concrete Section 4 benchmark data on $[-\pi, \pi[$.

## Source correspondence

- `arXiv:1505.06247v1` (`PanGioCharg.tex`), Section 2:
  characteristic symbols (2.1)--(2.2) (lines 174--177) and constant-coefficient particular series
  (2.5), (2.7) (lines 180--232, Theorems 2.1--2.2).
- `arXiv:1505.06247v1`, Section 3: variable-coefficient symbols (3.3)--(3.4), quadratic-Hölder
  hypotheses, and particular series (3.5), (3.7) (lines 274--505, Theorems 3.2 and 3.4).
- `arXiv:1505.06247v1`, Section 4: 22nd-order step-coefficient equation (4.1) and branch
  decomposition (4.2) (lines 516--682), and 2nd-order equation (4.4) (lines 719--743).

## Formalization notes

In Section 4's MATLAB listings, the nonvanishing guard on line 670 repeats `O3(i)^2+S3(i)^2~=0` in
place of `O4(i)^2+S4(i)^2~=0`, and lines 739--741 interchange the cosine and sine arrays `C` and
`D` relative to equation (4.4) ($\Psi - \Psi'' = 1/2 + \cos x$, which has $c_0 = 1$, $c_1 = 1$,
$d_1 = 0$). Here `ode41Coeff` and `ode44Coeff` formalize equations (4.1) and (4.4) directly, and
`sigmaVar_sq_add_omegaVar_sq_ode41Coeff_pos` proves $\sigma_k(x)^2 + \omega_k(x)^2 > 0$ for all
$k \ge 1$ and $x \in [-\pi, \pi[$.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace Papers.arxiv_1505_06247

/-! ### 1. Characteristic symbols `σ_k` and `ω_k` -/

/-- Even-order constant-coefficient characteristic symbol
$\sigma_k = \sum_{n=0}^{m} (-1)^n A_{2n} (k\pi / l)^{2n}$. -/
noncomputable def sigmaConst (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ n * A (2 * n) * ((k : ℝ) * Real.pi / l) ^ (2 * n)

/-- Odd-order constant-coefficient characteristic symbol
$\omega_k = \sum_{n=0}^{m-1} (-1)^n A_{2n+1} (k\pi / l)^{2n+1}$. -/
noncomputable def omegaConst (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * A (2 * n + 1) * ((k : ℝ) * Real.pi / l) ^ (2 * n + 1)

/-- Even-order variable-coefficient characteristic symbol $\sigma_k(x)$. -/
noncomputable def sigmaVar (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  sigmaConst l m (fun n ↦ A n x) k

/-- Odd-order variable-coefficient characteristic symbol $\omega_k(x)$. -/
noncomputable def omegaVar (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  omegaConst l m (fun n ↦ A n x) k

/-- Definitional unfolding of `sigmaConst`. -/
theorem sigmaConst_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (k : ℕ) :
    sigmaConst l m A k =
      ∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ n * A (2 * n) * ((k : ℝ) * Real.pi / l) ^ (2 * n) := by
  rfl

/-- Definitional unfolding of `omegaConst`. -/
theorem omegaConst_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (k : ℕ) :
    omegaConst l m A k =
      ∑ n ∈ Finset.range m,
        (-1 : ℝ) ^ n * A (2 * n + 1) * ((k : ℝ) * Real.pi / l) ^ (2 * n + 1) := by rfl

/-- Definitional unfolding of `sigmaVar`. -/
theorem sigmaVar_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) :
    sigmaVar l m A k x = sigmaConst l m (fun n ↦ A n x) k := by rfl

/-- Definitional unfolding of `omegaVar`. -/
theorem omegaVar_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) :
    omegaVar l m A k x = omegaConst l m (fun n ↦ A n x) k := by rfl

/-- At harmonic index $k = 0$, `sigmaConst l m A 0` evaluates to $A_0$. -/
@[simp, grind =]
theorem sigmaConst_zero (l : ℝ) (m : ℕ) (A : ℕ → ℝ) : sigmaConst l m A 0 = A 0 := by
  rw [sigmaConst_def, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn0; simp [zero_pow (show 2 * n ≠ 0 by omega)]
  · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

/-- At harmonic index $k = 0$, `omegaConst l m A 0` vanishes. -/
@[simp, grind =]
theorem omegaConst_zero (l : ℝ) (m : ℕ) (A : ℕ → ℝ) : omegaConst l m A 0 = 0 := by
  rw [omegaConst_def]
  exact Finset.sum_eq_zero fun n _ ↦ by simp [zero_pow (show 2 * n + 1 ≠ 0 by omega)]

/-- At harmonic index $k = 0$, `sigmaVar l m A 0 x` evaluates to $A_0(x)$. -/
@[simp, grind =]
theorem sigmaVar_zero (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (x : ℝ) : sigmaVar l m A 0 x = A 0 x :=
  sigmaConst_zero l m (fun n ↦ A n x)

/-- At harmonic index $k = 0$, `omegaVar l m A 0 x` vanishes. -/
@[simp, grind =]
theorem omegaVar_zero (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (x : ℝ) : omegaVar l m A 0 x = 0 :=
  omegaConst_zero l m (fun n ↦ A n x)

/-- `sigmaConst l m A k` depends only on the coefficients $A_n$ with $n \le 2m$. -/
theorem sigmaConst_congr (l : ℝ) (m : ℕ) {A B : ℕ → ℝ} (h : ∀ n ≤ 2 * m, A n = B n) (k : ℕ) :
    sigmaConst l m A k = sigmaConst l m B k := by
  rw [sigmaConst_def, sigmaConst_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : n < m + 1 := Finset.mem_range.mp hn
  rw [h (2 * n) (by omega)]

/-- `omegaConst l m A k` depends only on the coefficients $A_n$ with $n \le 2m$. -/
theorem omegaConst_congr (l : ℝ) (m : ℕ) {A B : ℕ → ℝ} (h : ∀ n ≤ 2 * m, A n = B n) (k : ℕ) :
    omegaConst l m A k = omegaConst l m B k := by
  rw [omegaConst_def, omegaConst_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : n < m := Finset.mem_range.mp hn
  rw [h (2 * n + 1) (by omega)]

/-- Dividing every coefficient $A_n$ by $r$ divides `sigmaConst l m A k` by $r$. -/
theorem sigmaConst_div_const (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (r : ℝ) (k : ℕ) :
    sigmaConst l m (fun n ↦ A n / r) k = sigmaConst l m A k / r := by
  rw [sigmaConst_def, sigmaConst_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dividing every coefficient $A_n$ by $r$ divides `omegaConst l m A k` by $r$. -/
theorem omegaConst_div_const (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (r : ℝ) (k : ℕ) :
    omegaConst l m (fun n ↦ A n / r) k = omegaConst l m A k / r := by
  rw [omegaConst_def, omegaConst_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. Resolved harmonic coefficients and particular-solution series -/

/-- Resolved $k$-th cosine coefficient $(c_k \sigma_k - d_k \omega_k)/(\sigma_k^2 + \omega_k^2)$. -/
noncomputable def resolvedCosCoeff (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c d : ℕ → ℝ) (k : ℕ) : ℝ :=
  (c k * sigmaConst l m A k - d k * omegaConst l m A k) /
    (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2)

/-- Resolved $k$-th sine coefficient $(c_k \omega_k + d_k \sigma_k)/(\sigma_k^2 + \omega_k^2)$. -/
noncomputable def resolvedSinCoeff (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c d : ℕ → ℝ) (k : ℕ) : ℝ :=
  (c k * omegaConst l m A k + d k * sigmaConst l m A k) /
    (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2)

/-- The $N$-th trigonometric partial sum of the constant-coefficient particular solution series. -/
noncomputable def constCoeffParticularPartialSum (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Fourier.trigPartialSum l (c₀ / A 0) (resolvedCosCoeff l m A c d) (resolvedSinCoeff l m A c d) N x

/-- Pointwise limit as $N \to \infty$ of `constCoeffParticularPartialSum`. -/
noncomputable def constCoeffParticularLimit (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) : ℝ :=
  limUnder Filter.atTop (fun N ↦ constCoeffParticularPartialSum l m A c₀ c d N x)

/-- Shifted infinite trigonometric series for the constant-coefficient particular solution. -/
noncomputable def constCoeffParticularSeries (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) : ℝ :=
  Fourier.trigSeries l (c₀ / A 0) (resolvedCosCoeff l m A c d) (resolvedSinCoeff l m A c d) x

/-- Pointwise variable-coefficient particular series obtained by freezing $n \mapsto A_n(x)$. -/
noncomputable def varParticularSeries (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) : ℝ :=
  constCoeffParticularSeries l m (fun n ↦ A n x) c₀ c d x

/-- Variable-coefficient particular series specialized to normalized $A_0(x) = 1$. -/
noncomputable def varParticularSeriesUnitA0 (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) : ℝ :=
  Fourier.trigSeries l c₀ (fun k ↦ resolvedCosCoeff l m (fun n ↦ A n x) c d k)
    (fun k ↦ resolvedSinCoeff l m (fun n ↦ A n x) c d k) x

/-- Definitional unfolding of `resolvedCosCoeff`. -/
theorem resolvedCosCoeff_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c d : ℕ → ℝ) (k : ℕ) :
    resolvedCosCoeff l m A c d k =
      (c k * sigmaConst l m A k - d k * omegaConst l m A k) /
        (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) := by rfl

/-- Definitional unfolding of `resolvedSinCoeff`. -/
theorem resolvedSinCoeff_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c d : ℕ → ℝ) (k : ℕ) :
    resolvedSinCoeff l m A c d k =
      (c k * omegaConst l m A k + d k * sigmaConst l m A k) /
        (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) := by rfl

/-- Definitional unfolding of `constCoeffParticularPartialSum`. -/
theorem constCoeffParticularPartialSum_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    constCoeffParticularPartialSum l m A c₀ c d N x =
      Fourier.trigPartialSum l (c₀ / A 0) (resolvedCosCoeff l m A c d)
        (resolvedSinCoeff l m A c d) N x := by rfl

/-- Definitional unfolding of `constCoeffParticularLimit`. -/
theorem constCoeffParticularLimit_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) :
    constCoeffParticularLimit l m A c₀ c d x =
      limUnder Filter.atTop (fun N ↦ constCoeffParticularPartialSum l m A c₀ c d N x) := by rfl

/-- Definitional unfolding of `constCoeffParticularSeries`. -/
theorem constCoeffParticularSeries_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) :
    constCoeffParticularSeries l m A c₀ c d x =
      Fourier.trigSeries l (c₀ / A 0) (resolvedCosCoeff l m A c d)
        (resolvedSinCoeff l m A c d) x := by rfl

/-- Definitional unfolding of `varParticularSeries`. -/
theorem varParticularSeries_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) :
    varParticularSeries l m A c₀ c d x =
      constCoeffParticularSeries l m (fun n ↦ A n x) c₀ c d x := by rfl

/-- Definitional unfolding of `varParticularSeriesUnitA0`. -/
theorem varParticularSeriesUnitA0_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (x : ℝ) :
    varParticularSeriesUnitA0 l m A c₀ c d x =
      Fourier.trigSeries l c₀ (fun k ↦ resolvedCosCoeff l m (fun n ↦ A n x) c d k)
        (fun k ↦ resolvedSinCoeff l m (fun n ↦ A n x) c d k) x := by rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `constCoeffParticularPartialSum`. -/
@[fun_prop]
theorem contDiff_constCoeffParticularPartialSum (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (constCoeffParticularPartialSum l m A c₀ c d N) :=
  Fourier.contDiff_trigPartialSum l (c₀ / A 0) (resolvedCosCoeff l m A c d)
    (resolvedSinCoeff l m A c d) N

/-- When $A_0(x) = 1$, `varParticularSeriesUnitA0` agrees with `varParticularSeries` at $x$. -/
theorem varParticularSeriesUnitA0_eq_varParticularSeries (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ)
    (c₀ : ℝ) (c d : ℕ → ℝ) {x : ℝ} (hA0 : A 0 x = 1) :
    varParticularSeriesUnitA0 l m A c₀ c d x = varParticularSeries l m A c₀ c d x := by
  rw [varParticularSeriesUnitA0_def, varParticularSeries_def, constCoeffParticularSeries_def,
    hA0, div_one]

/-- Congruence of `resolvedCosCoeff` when $A_n = B_n$ for all $n \le 2m$. -/
theorem resolvedCosCoeff_congr (l : ℝ) (m : ℕ) {A B : ℕ → ℝ}
    (h : ∀ n ≤ 2 * m, A n = B n) (c d : ℕ → ℝ) (k : ℕ) :
    resolvedCosCoeff l m A c d k = resolvedCosCoeff l m B c d k := by
  rw [resolvedCosCoeff_def, resolvedCosCoeff_def, sigmaConst_congr l m h k,
    omegaConst_congr l m h k]

/-- Congruence of `resolvedSinCoeff` when $A_n = B_n$ for all $n \le 2m$. -/
theorem resolvedSinCoeff_congr (l : ℝ) (m : ℕ) {A B : ℕ → ℝ}
    (h : ∀ n ≤ 2 * m, A n = B n) (c d : ℕ → ℝ) (k : ℕ) :
    resolvedSinCoeff l m A c d k = resolvedSinCoeff l m B c d k := by
  rw [resolvedSinCoeff_def, resolvedSinCoeff_def, sigmaConst_congr l m h k,
    omegaConst_congr l m h k]

/-- Congruence of `constCoeffParticularSeries` when $A_n = B_n$ for all $n \le 2m$. -/
theorem constCoeffParticularSeries_congr (l : ℝ) (m : ℕ) {A B : ℕ → ℝ}
    (h : ∀ n ≤ 2 * m, A n = B n) (c₀ : ℝ) (c d : ℕ → ℝ) (x : ℝ) :
    constCoeffParticularSeries l m A c₀ c d x = constCoeffParticularSeries l m B c₀ c d x := by
  rw [constCoeffParticularSeries_def, constCoeffParticularSeries_def, h 0 (Nat.zero_le _),
    funext (resolvedCosCoeff_congr l m h c d), funext (resolvedSinCoeff_congr l m h c d)]

/-- Invariance of `resolvedCosCoeff` under simultaneous division of $(A, c, d)$ by $r \ne 0$. -/
theorem resolvedCosCoeff_div_const (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c d : ℕ → ℝ) {r : ℝ}
    (hr : r ≠ 0) (k : ℕ) :
    resolvedCosCoeff l m (fun n ↦ A n / r) (fun j ↦ c j / r) (fun j ↦ d j / r) k =
      resolvedCosCoeff l m A c d k := by
  rw [resolvedCosCoeff_def, resolvedCosCoeff_def, sigmaConst_div_const, omegaConst_div_const,
    show c k / r * (sigmaConst l m A k / r) - d k / r * (omegaConst l m A k / r) =
      (c k * sigmaConst l m A k - d k * omegaConst l m A k) / r ^ 2 by ring,
    show (sigmaConst l m A k / r) ^ 2 + (omegaConst l m A k / r) ^ 2 =
      (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) / r ^ 2 by ring,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hr)]

/-- Invariance of `resolvedSinCoeff` under simultaneous division of $(A, c, d)$ by $r \ne 0$. -/
theorem resolvedSinCoeff_div_const (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c d : ℕ → ℝ) {r : ℝ}
    (hr : r ≠ 0) (k : ℕ) :
    resolvedSinCoeff l m (fun n ↦ A n / r) (fun j ↦ c j / r) (fun j ↦ d j / r) k =
      resolvedSinCoeff l m A c d k := by
  rw [resolvedSinCoeff_def, resolvedSinCoeff_def, sigmaConst_div_const, omegaConst_div_const,
    show c k / r * (omegaConst l m A k / r) + d k / r * (sigmaConst l m A k / r) =
      (c k * omegaConst l m A k + d k * sigmaConst l m A k) / r ^ 2 by ring,
    show (sigmaConst l m A k / r) ^ 2 + (omegaConst l m A k / r) ^ 2 =
      (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) / r ^ 2 by ring,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hr)]

/-- Invariance of `constCoeffParticularSeries` under simultaneous division of $(A, c_0, c, d)$ by
$r \ne 0$. -/
theorem constCoeffParticularSeries_div_const (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    (c d : ℕ → ℝ) {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    constCoeffParticularSeries l m (fun n ↦ A n / r) (c₀ / r) (fun j ↦ c j / r)
        (fun j ↦ d j / r) x =
      constCoeffParticularSeries l m A c₀ c d x := by
  rw [constCoeffParticularSeries_def, constCoeffParticularSeries_def,
    div_div_div_cancel_right₀ hr, funext (resolvedCosCoeff_div_const l m A c d hr),
    funext (resolvedSinCoeff_div_const l m A c d hr)]

/-- When all forcing harmonics above order $N$ vanish, `constCoeffParticularSeries` reduces to
`constCoeffParticularPartialSum` of order $N$. -/
theorem constCoeffParticularSeries_eq_partialSum (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    {c d : ℕ → ℝ} {N : ℕ} (hcd : ∀ k > N, c k = 0 ∧ d k = 0) (x : ℝ) :
    constCoeffParticularSeries l m A c₀ c d x =
      constCoeffParticularPartialSum l m A c₀ c d N x := by
  rw [constCoeffParticularSeries_def, constCoeffParticularPartialSum_def,
    Fourier.trigSeries_def, Fourier.trigPartialSum_eq_sum_range]
  congr 1
  refine tsum_eq_sum fun k hk ↦ ?_
  have hkN : k + 1 > N := by simp only [Finset.mem_range, not_lt] at hk; omega
  obtain ⟨hck, hdk⟩ := hcd (k + 1) hkN
  simp [resolvedCosCoeff_def, resolvedSinCoeff_def, hck, hdk]

/-! ### 3. Exact partial-sum differential operator identity -/

private lemma sum_range_two_mul_add_one (m : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.range (2 * m + 1), g n =
      (∑ j ∈ Finset.range (m + 1), g (2 * j)) + ∑ j ∈ Finset.range m, g (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j ↦ g (2 * j)) (m + 1),
      Finset.sum_range_succ (fun j ↦ g (2 * j + 1)) m,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    ring

private lemma resolvedCoeff_algebraic_identities {l : ℝ} {m : ℕ} {A : ℕ → ℝ} {k : ℕ}
    (hden : sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0) (c d : ℕ → ℝ) :
    resolvedCosCoeff l m A c d k * sigmaConst l m A k +
        resolvedSinCoeff l m A c d k * omegaConst l m A k = c k ∧
      resolvedSinCoeff l m A c d k * sigmaConst l m A k -
        resolvedCosCoeff l m A c d k * omegaConst l m A k = d k := by
  rw [resolvedCosCoeff_def, resolvedSinCoeff_def]
  exact ⟨by
    rw [show (c k * sigmaConst l m A k - d k * omegaConst l m A k) /
          (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) * sigmaConst l m A k +
        (c k * omegaConst l m A k + d k * sigmaConst l m A k) /
          (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) * omegaConst l m A k =
      c k * (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) /
        (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) by ring]
    exact mul_div_cancel_right₀ (c k) hden, by
    rw [show (c k * omegaConst l m A k + d k * sigmaConst l m A k) /
          (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) * sigmaConst l m A k -
        (c k * sigmaConst l m A k - d k * omegaConst l m A k) /
          (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) * omegaConst l m A k =
      d k * (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) /
        (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) by ring]
    exact mul_div_cancel_right₀ (d k) hden⟩

private lemma sum_iteratedDeriv_single_mode {l : ℝ} {m : ℕ} {A : ℕ → ℝ} {k : ℕ}
    (hden : sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0) (c d : ℕ → ℝ) (x : ℝ) :
    ∑ n ∈ Finset.range (2 * m + 1),
        A n * iteratedDeriv n
          (fun t ↦
            resolvedCosCoeff l m A c d k * Real.cos (((k : ℝ) * Real.pi / l) * t) +
              resolvedSinCoeff l m A c d k * Real.sin (((k : ℝ) * Real.pi / l) * t)) x =
      c k * Real.cos ((k : ℝ) * Real.pi * x / l) +
        d k * Real.sin ((k : ℝ) * Real.pi * x / l) := by
  let a : ℝ := (k : ℝ) * Real.pi / l
  let P : ℝ := resolvedCosCoeff l m A c d k
  let Q : ℝ := resolvedSinCoeff l m A c d k
  have hlin (n : ℕ) :
      iteratedDeriv n (fun t ↦ P * Real.cos (a * t) + Q * Real.sin (a * t)) x =
        P * iteratedDeriv n (fun t ↦ Real.cos (a * t)) x +
          Q * iteratedDeriv n (fun t ↦ Real.sin (a * t)) x := by
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  rw [sum_range_two_mul_add_one]
  have heven :
      ∑ j ∈ Finset.range (m + 1),
          A (2 * j) *
            iteratedDeriv (2 * j) (fun t ↦ P * Real.cos (a * t) + Q * Real.sin (a * t)) x =
        (P * Real.cos (a * x) + Q * Real.sin (a * x)) * sigmaConst l m A k := by
    rw [sigmaConst_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlin (2 * j), Fourier.iteratedDeriv_two_mul_cos_mul, Fourier.iteratedDeriv_two_mul_sin_mul]
    dsimp [a]; ring
  have hodd :
      ∑ j ∈ Finset.range m,
          A (2 * j + 1) *
            iteratedDeriv (2 * j + 1) (fun t ↦ P * Real.cos (a * t) + Q * Real.sin (a * t)) x =
        (-P * Real.sin (a * x) + Q * Real.cos (a * x)) * omegaConst l m A k := by
    rw [omegaConst_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlin (2 * j + 1), Fourier.iteratedDeriv_two_mul_add_one_cos_mul,
      Fourier.iteratedDeriv_two_mul_add_one_sin_mul, pow_succ]
    dsimp [a]; ring
  obtain ⟨hid1, hid2⟩ := resolvedCoeff_algebraic_identities hden c d
  have hax : a * x = (k : ℝ) * Real.pi * x / l := by dsimp [a]; ring
  rw [heven, hodd, show (P * Real.cos (a * x) + Q * Real.sin (a * x)) * sigmaConst l m A k +
      (-P * Real.sin (a * x) + Q * Real.cos (a * x)) * omegaConst l m A k =
    (P * sigmaConst l m A k + Q * omegaConst l m A k) * Real.cos (a * x) +
      (Q * sigmaConst l m A k - P * omegaConst l m A k) * Real.sin (a * x) by ring,
    hid1, hid2, hax]

/-- Applying $\sum_{n=0}^{2m} A_n \frac{d^n}{dx^n}$ to `constCoeffParticularPartialSum` of order
$N$ yields the $N$-th trigonometric partial sum `Fourier.trigPartialSum l c₀ c d N` whenever
$A_0 \ne 0$ and $\sigma_k^2 + \omega_k^2 \ne 0$ for every $k \ge 1$. -/
theorem sum_iteratedDeriv_constCoeffParticularPartialSum {l : ℝ} {m : ℕ} {A : ℕ → ℝ}
    (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.range (2 * m + 1),
        A n * iteratedDeriv n (constCoeffParticularPartialSum l m A c₀ c d N) x =
      Fourier.trigPartialSum l c₀ c d N x := by
  let mode (k : ℕ) (t : ℝ) : ℝ :=
    resolvedCosCoeff l m A c d k * Real.cos (((k : ℝ) * Real.pi / l) * t) +
      resolvedSinCoeff l m A c d k * Real.sin (((k : ℝ) * Real.pi / l) * t)
  have hfun :
      constCoeffParticularPartialSum l m A c₀ c d N =
        fun t ↦ (c₀ / A 0) / 2 + ∑ k ∈ Finset.Icc 1 N, mode k t := by
    ext t; rw [constCoeffParticularPartialSum_def, Fourier.trigPartialSum_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [mode]; ring_nf
  have hderiv (n : ℕ) :
      iteratedDeriv n (constCoeffParticularPartialSum l m A c₀ c d N) x =
        iteratedDeriv n (fun _ : ℝ ↦ (c₀ / A 0) / 2) x +
          ∑ k ∈ Finset.Icc 1 N, iteratedDeriv n (mode k) x := by
    have hcd : ContDiff ℝ n (fun t ↦ ∑ k ∈ Finset.Icc 1 N, mode k t) :=
      ContDiff.sum fun k _ ↦ by dsimp [mode]; fun_prop
    rw [hfun, iteratedDeriv_fun_add contDiffAt_const hcd.contDiffAt,
      iteratedDeriv_fun_sum fun k _ ↦ by dsimp [mode]; fun_prop]
  have hconst_sum :
      ∑ n ∈ Finset.range (2 * m + 1),
          A n * iteratedDeriv n (fun _ : ℝ ↦ (c₀ / A 0) / 2) x = c₀ / 2 := by
    rw [Finset.sum_eq_single 0]
    · simp only [iteratedDeriv_zero]; field_simp [hA0]
    · intro n _ hn0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ (c₀ / A 0) / 2) = fun _ ↦ 0 from
        funext fun t ↦ deriv_const t ((c₀ / A 0) / 2)]
      simp
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ (2 * m))))
  have hexpand :
      ∑ n ∈ Finset.range (2 * m + 1),
          A n * iteratedDeriv n (constCoeffParticularPartialSum l m A c₀ c d N) x =
        (∑ n ∈ Finset.range (2 * m + 1),
            A n * iteratedDeriv n (fun _ : ℝ ↦ (c₀ / A 0) / 2) x) +
          ∑ n ∈ Finset.range (2 * m + 1),
            ∑ k ∈ Finset.Icc 1 N, A n * iteratedDeriv n (mode k) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hderiv n, mul_add, Finset.mul_sum]
  rw [hexpand, hconst_sum, Finset.sum_comm, Fourier.trigPartialSum_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    sum_iteratedDeriv_single_mode (hden k (Finset.mem_Icc.mp hk).1) c d x

/-! ### 4. Active differentiation order and weighted `ℓ¹` summability -/

/-- Highest differentiation order $n \le 2m$ with nonzero coefficient $A_n \ne 0$. -/
noncomputable def activeOrder (m : ℕ) (A : ℕ → ℝ) : ℕ :=
  ((Finset.range (2 * m + 1)).filter (fun n ↦ A n ≠ 0)).sup id

/-- Definitional unfolding of `activeOrder`. -/
theorem activeOrder_def (m : ℕ) (A : ℕ → ℝ) :
    activeOrder m A = ((Finset.range (2 * m + 1)).filter (fun n ↦ A n ≠ 0)).sup id := by rfl

/-- `activeOrder m A` never exceeds $2m$. -/
theorem activeOrder_le_two_mul (m : ℕ) (A : ℕ → ℝ) : activeOrder m A ≤ 2 * m := by
  rw [activeOrder_def]
  refine Finset.sup_le fun n hn ↦ ?_
  have hn_lt : n < 2 * m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  dsimp only [id]; omega

/-- Every index $n \le 2m$ with $A_n \ne 0$ is bounded above by `activeOrder m A`. -/
theorem le_activeOrder_of_ne_zero {m n : ℕ} {A : ℕ → ℝ} (hn : n ≤ 2 * m) (hAn : A n ≠ 0) :
    n ≤ activeOrder m A := by
  rw [activeOrder_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hAn⟩)

/-- Every coefficient $A_n$ with `activeOrder m A < n ≤ 2 * m` vanishes. -/
theorem eq_zero_of_gt_activeOrder {m n : ℕ} {A : ℕ → ℝ} (hn : n ≤ 2 * m)
    (hgt : activeOrder m A < n) : A n = 0 := by
  by_contra hAn
  exact not_le_of_gt hgt (le_activeOrder_of_ne_zero hn hAn)

/-- When the top-order coefficient $A_{2m}$ is nonzero, `activeOrder m A = 2 * m`. -/
theorem activeOrder_eq_two_mul_of_ne_zero {m : ℕ} {A : ℕ → ℝ} (hA : A (2 * m) ≠ 0) :
    activeOrder m A = 2 * m :=
  le_antisymm (activeOrder_le_two_mul m A) (le_activeOrder_of_ne_zero le_rfl hA)

/-- Whenever $A_0 \ne 0$, the leading active coefficient `A (activeOrder m A)` is nonzero. -/
theorem coeff_activeOrder_ne_zero {m : ℕ} {A : ℕ → ℝ} (hA0 : A 0 ≠ 0) :
    A (activeOrder m A) ≠ 0 := by
  classical
  let S : Finset ℕ := (Finset.range (2 * m + 1)).filter (fun n ↦ A n ≠ 0)
  have hne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ (2 * m)), hA0⟩⟩
  have hsup_eq : S.sup id = S.max' hne :=
    le_antisymm (Finset.sup_le fun n hn ↦ Finset.le_max' S n hn)
      (Finset.le_sup (f := id) (Finset.max'_mem S hne))
  have hmem : activeOrder m A ∈ S := by
    rw [activeOrder_def, show ((Finset.range (2 * m + 1)).filter (fun n ↦ A n ≠ 0)) = S from rfl,
      hsup_eq]
    exact Finset.max'_mem S hne
  exact (Finset.mem_filter.mp hmem).2

private lemma abs_bilinear_div_le {u v M D : ℝ} (hM_pos : 0 < M) (hD_pos : 0 < D)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hMD : M ^ 2 ≤ D) (c d : ℝ) :
    |(c * u + d * v) / D| ≤ (|c| + |d|) / M := by
  rw [abs_div, abs_of_pos hD_pos]
  calc
    |c * u + d * v| / D
      ≤ (|c * u| + |d * v|) / D := div_le_div_of_nonneg_right (abs_add_le _ _) hD_pos.le
    _ = (|c| * |u| + |d| * |v|) / D := by rw [abs_mul, abs_mul]
    _ ≤ ((|c| + |d|) * M) / D := by
        refine div_le_div_of_nonneg_right ?_ hD_pos.le
        linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg c),
          mul_le_mul_of_nonneg_left hv (abs_nonneg d)]
    _ ≤ ((|c| + |d|) * M) / M ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) hM_pos.le)
          (sq_pos_of_pos hM_pos) hMD
    _ = (|c| + |d|) / M := by rw [sq, mul_div_mul_right _ _ hM_pos.ne']

private lemma abs_resolvedCoeff_sum_le {l : ℝ} {m : ℕ} {A : ℕ → ℝ} {k : ℕ}
    (hden : sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0) (c d : ℕ → ℝ) :
    |resolvedCosCoeff l m A c d k| + |resolvedSinCoeff l m A c d k| ≤
      2 * (|c k| + |d k|) / max |sigmaConst l m A k| |omegaConst l m A k| := by
  let sig : ℝ := sigmaConst l m A k
  let om : ℝ := omegaConst l m A k
  let M : ℝ := max |sig| |om|
  have hD_pos : 0 < sig ^ 2 + om ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg sig) (sq_nonneg om)) hden.symm
  have hM_pos : 0 < M := by
    by_contra hle; push Not at hle
    have hs0 : sig = 0 := abs_nonpos_iff.mp ((le_max_left |sig| |om|).trans hle)
    have ho0 : om = 0 := abs_nonpos_iff.mp ((le_max_right |sig| |om|).trans hle)
    exact hden (by simp [sig, om, hs0, ho0])
  have hM_sq : M ^ 2 ≤ sig ^ 2 + om ^ 2 := by
    rcases max_cases |sig| |om| with ⟨hM, _⟩ | ⟨hM, _⟩
    · calc M ^ 2 = |sig| ^ 2 := by rw [← hM]
        _ = sig ^ 2 := sq_abs sig
        _ ≤ sig ^ 2 + om ^ 2 := le_add_of_nonneg_right (sq_nonneg om)
    · calc M ^ 2 = |om| ^ 2 := by rw [← hM]
        _ = om ^ 2 := sq_abs om
        _ ≤ sig ^ 2 + om ^ 2 := le_add_of_nonneg_left (sq_nonneg sig)
  have hcos : |resolvedCosCoeff l m A c d k| ≤ (|c k| + |d k|) / M := by
    rw [resolvedCosCoeff_def, sub_eq_add_neg, ← mul_neg]
    exact abs_bilinear_div_le hM_pos hD_pos (le_max_left |sig| |om|)
      ((abs_neg om).trans_le (le_max_right |sig| |om|)) hM_sq (c k) (d k)
  have hsin : |resolvedSinCoeff l m A c d k| ≤ (|c k| + |d k|) / M := by
    rw [resolvedSinCoeff_def]
    exact abs_bilinear_div_le hM_pos hD_pos (le_max_right |sig| |om|)
      (le_max_left |sig| |om|) hM_sq (c k) (d k)
  calc
    |resolvedCosCoeff l m A c d k| + |resolvedSinCoeff l m A c d k|
      ≤ (|c k| + |d k|) / M + (|c k| + |d k|) / M := add_le_add hcos hsin
    _ = 2 * (|c k| + |d k|) / M := by ring

private lemma parity_symbol_lower_bound {N r p q : ℕ} (hq1 : 1 ≤ q) (hrN : r + 1 ≤ N)
    (hqr : q = 2 * r + p) {A : ℕ → ℝ} (hAq : A q ≠ 0)
    (hzero : ∀ n < N, r < n → A (2 * n + p) = 0) :
    ∃ R₀ : ℝ, ∀ α : ℝ, R₀ ≤ α →
      (|A q| / 2) * α ^ q ≤
        |∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * A (2 * n + p) * α ^ (2 * n + p)| := by
  let B : ℝ := ∑ j ∈ Finset.range r, |(-1 : ℝ) ^ j * A (2 * j + p)|
  have hAq_pos : 0 < |A q| := abs_pos.mpr hAq
  refine ⟨max 1 (2 * B / |A q|), fun α hα ↦ ?_⟩
  have hα1 : 1 ≤ α := (le_max_left 1 (2 * B / |A q|)).trans hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hαB : 2 * B ≤ α * |A q| :=
    (div_le_iff₀ hAq_pos).mp ((le_max_right 1 (2 * B / |A q|)).trans hα)
  have htrunc :
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * A (2 * n + p) * α ^ (2 * n + p) =
        (∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)) +
          ((-1 : ℝ) ^ r * A q) * α ^ q := by
    have hsub :
        ∑ n ∈ Finset.range (r + 1), (-1 : ℝ) ^ n * A (2 * n + p) * α ^ (2 * n + p) =
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * A (2 * n + p) * α ^ (2 * n + p) := by
      refine Finset.sum_subset (Finset.range_mono hrN) fun n hn hnr ↦ ?_
      have hn_lt : n < N := Finset.mem_range.mp hn
      have hn_gt : r < n := by simp only [Finset.mem_range, not_lt] at hnr; omega
      simp [hzero n hn_lt hn_gt]
    rw [← hsub, Finset.sum_range_succ, ← hqr]
  have htail :
      |∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)| ≤
        B * α ^ (q - 1) := by
    calc
      |∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)|
        ≤ ∑ j ∈ Finset.range r, |((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range r, |(-1 : ℝ) ^ j * A (2 * j + p)| * α ^ (q - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < r := Finset.mem_range.mp hj
          rw [abs_mul, abs_of_pos (pow_pos hα_pos (2 * j + p))]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hα1 (by omega)) (abs_nonneg _)
      _ = B * α ^ (q - 1) := by rw [← Finset.sum_mul]
  have hpow : α ^ q = α * α ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by omega, pow_add, pow_one]
  have htri :
      |A q| * α ^ q -
          |∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)| ≤
        |(∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)) +
          ((-1 : ℝ) ^ r * A q) * α ^ q| := by
    have h := abs_sub_abs_le_abs_sub (((-1 : ℝ) ^ r * A q) * α ^ q)
      (-∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p))
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hα_pos q), abs_neg, sub_neg_eq_add, add_comm] at h
    exact h
  rw [htrunc]
  calc
    (|A q| / 2) * α ^ q = (|A q| * α / 2) * α ^ (q - 1) := by rw [hpow]; ring
    _ ≤ (|A q| * α - B) * α ^ (q - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hα_pos.le _)
    _ = |A q| * α ^ q - B * α ^ (q - 1) := by rw [hpow]; ring
    _ ≤ |A q| * α ^ q -
          |∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)| := by linarith
    _ ≤ |(∑ j ∈ Finset.range r, ((-1 : ℝ) ^ j * A (2 * j + p)) * α ^ (2 * j + p)) +
          ((-1 : ℝ) ^ r * A q) * α ^ q| := htri

private lemma exists_symbol_max_lower_bound {l : ℝ} (hl : 0 < l) {m : ℕ} {A : ℕ → ℝ}
    (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0) :
    ∃ δ > 0, ∀ k : ℕ,
      δ * (((k + 1 : ℕ) : ℝ) * Real.pi / l) ^ activeOrder m A ≤
        max |sigmaConst l m A (k + 1)| |omegaConst l m A (k + 1)| := by
  classical
  set q : ℕ := activeOrder m A with hq_def
  let α : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * Real.pi / l
  let M : ℕ → ℝ := fun k ↦ max |sigmaConst l m A (k + 1)| |omegaConst l m A (k + 1)|
  have hq_le : q ≤ 2 * m := activeOrder_le_two_mul m A
  have hAq : A q ≠ 0 := coeff_activeOrder_ne_zero hA0
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ div_pos (mul_pos (by positivity) Real.pi_pos) hl
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦ by
    by_contra hle; push Not at hle
    have hs0 : sigmaConst l m A (k + 1) = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
    have ho0 : omegaConst l m A (k + 1) = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hle)
    exact hden (k + 1) (by omega) (by simp [hs0, ho0])
  have hasymp : ∃ R₀ : ℝ, ∀ k : ℕ, R₀ ≤ α k → (|A q| / 2) * α k ^ q ≤ M k := by
    rcases eq_or_ne q 0 with hq0 | hq_ne
    · refine ⟨0, fun k _ ↦ ?_⟩
      have hσ : sigmaConst l m A (k + 1) = A 0 := by
        rw [sigmaConst_def, Finset.sum_eq_single 0]
        · simp
        · intro n hn hn0
          have hn_lt : n < m + 1 := Finset.mem_range.mp hn
          have hAn : A (2 * n) = 0 := eq_zero_of_gt_activeOrder (m := m) (by omega) (by omega)
          simp [hAn]
        · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
      have hA0_pos : 0 < |A 0| := abs_pos.mpr hA0
      calc
        (|A q| / 2) * α k ^ q = |A 0| / 2 := by simp [hq0]
        _ ≤ |A 0| := by linarith
        _ = |sigmaConst l m A (k + 1)| := by rw [hσ]
        _ ≤ M k := le_max_left _ _
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq_ne
      rcases Nat.even_or_odd' q with ⟨r, hqr | hqr⟩
      · obtain ⟨R₀, hR₀⟩ := parity_symbol_lower_bound (N := m + 1) (r := r) (p := 0) (q := q) hq1
          (by omega) (by omega) hAq (fun n hn hgt ↦
            eq_zero_of_gt_activeOrder (m := m) (by omega) (by omega))
        refine ⟨R₀, fun k hk ↦ ?_⟩
        have hbnd := hR₀ (α k) hk
        simp only [Nat.add_zero] at hbnd
        rw [← sigmaConst_def l m A (k + 1)] at hbnd
        exact hbnd.trans (le_max_left _ _)
      · obtain ⟨R₀, hR₀⟩ := parity_symbol_lower_bound (N := m) (r := r) (p := 1) (q := q) hq1
          (by omega) hqr hAq (fun n hn hgt ↦
            eq_zero_of_gt_activeOrder (m := m) (by omega) (by omega))
        refine ⟨R₀, fun k hk ↦ ?_⟩
        have hbnd := hR₀ (α k) hk
        rw [← omegaConst_def l m A (k + 1)] at hbnd
        exact hbnd.trans (le_max_right _ _)
  obtain ⟨R₀, hR₀⟩ := hasymp
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (R₀ * l / Real.pi)
  let S : Finset ℝ := insert (|A q| / 2) ((Finset.range k₀).image (fun k ↦ M k / α k ^ q))
  let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    rcases Finset.mem_insert.mp (Finset.min'_mem S (Finset.insert_nonempty _ _)) with hδ_eq | himg
    · rw [hδ_eq]; exact half_pos (abs_pos.mpr hAq)
    · obtain ⟨k, _, hδ_eq⟩ := Finset.mem_image.mp himg
      rw [← hδ_eq]; exact div_pos (hM_pos k) (pow_pos (hα_pos k) q)
  refine ⟨δ, hδ_pos, fun k ↦ ?_⟩
  by_cases hlt : k < k₀
  · have hδ_le : δ ≤ M k / α k ^ q :=
      Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)))
    exact (mul_le_mul_of_nonneg_right hδ_le (pow_nonneg (hα_pos k).le q)).trans_eq
      (div_mul_cancel₀ (M k) (pow_ne_zero q (hα_pos k).ne'))
  · have hk_ge : k₀ ≤ k := not_lt.mp hlt
    have hα_ge : R₀ ≤ α k := by
      have hk_cast : (k₀ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k₀ ≤ k + 1)
      exact (le_div_iff₀ hl).mpr (((div_le_iff₀ Real.pi_pos).mp hk₀).trans
        (mul_le_mul_of_nonneg_right hk_cast Real.pi_pos.le))
    have hδ_le : δ ≤ |A q| / 2 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
    exact (mul_le_mul_of_nonneg_right hδ_le (pow_nonneg (hα_pos k).le q)).trans (hR₀ k hα_ge)

/-- Uniform frequency-weighted upper bound on the resolved harmonic coefficients: for $0 < l$,
$A_0 \ne 0$, and $\sigma_k^2 + \omega_k^2 \ne 0$ ($k \ge 1$), there exists $K > 0$ independent of
$(c, d, k)$ such that
$((k + 1)\pi / l)^{\mathrm{activeOrder}(m, A)} (|\tilde c_{k+1}| + |\tilde d_{k+1}|) \le
K (|c_{k+1}| + |d_{k+1}|)$. -/
theorem exists_pow_activeOrder_mul_resolvedCoeff_le {l : ℝ} (hl : 0 < l) {m : ℕ} {A : ℕ → ℝ}
    (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0) :
    ∃ K > 0, ∀ (c d : ℕ → ℝ) (k : ℕ),
      (((k + 1 : ℕ) : ℝ) * Real.pi / l) ^ activeOrder m A *
          (|resolvedCosCoeff l m A c d (k + 1)| + |resolvedSinCoeff l m A c d (k + 1)|) ≤
        K * (|c (k + 1)| + |d (k + 1)|) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_symbol_max_lower_bound hl hA0 hden
  refine ⟨2 / δ, div_pos zero_lt_two hδ, fun c d k ↦ ?_⟩
  let α : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / l
  let M : ℝ := max |sigmaConst l m A (k + 1)| |omegaConst l m A (k + 1)|
  have hα_pos : 0 < α := div_pos (mul_pos (by positivity) Real.pi_pos) hl
  have hδα : δ * α ^ activeOrder m A ≤ M := hlow k
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos hδ (pow_pos hα_pos _)) hδα
  have hfrac : α ^ activeOrder m A / M ≤ 1 / δ := by
    rw [div_le_div_iff₀ hM_pos hδ, mul_comm, one_mul]; exact hδα
  calc
    α ^ activeOrder m A *
        (|resolvedCosCoeff l m A c d (k + 1)| + |resolvedSinCoeff l m A c d (k + 1)|)
      ≤ α ^ activeOrder m A * (2 * (|c (k + 1)| + |d (k + 1)|) / M) :=
        mul_le_mul_of_nonneg_left (abs_resolvedCoeff_sum_le (hden (k + 1) (by omega)) c d)
          (pow_nonneg hα_pos.le _)
    _ = 2 * (|c (k + 1)| + |d (k + 1)|) * (α ^ activeOrder m A / M) := by ring
    _ ≤ 2 * (|c (k + 1)| + |d (k + 1)|) * (1 / δ) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (2 / δ) * (|c (k + 1)| + |d (k + 1)|) := by ring

/-- Under $\ell^1$ summability of $(c_{k+1}, d_{k+1})$, the `activeOrder`-weighted resolved
coefficients $((k + 1)\pi / l)^{\mathrm{activeOrder}(m, A)} (|\tilde c_{k+1}| + |\tilde d_{k+1}|)$
are summable. -/
theorem summable_pow_activeOrder_mul_resolvedCoeff {l : ℝ} (hl : 0 < l) {m : ℕ} {A : ℕ → ℝ}
    (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {c d : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|)) :
    Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) * Real.pi / l) ^ activeOrder m A *
        (|resolvedCosCoeff l m A c d (k + 1)| + |resolvedSinCoeff l m A c d (k + 1)|)) := by
  obtain ⟨K, _, hK⟩ := exists_pow_activeOrder_mul_resolvedCoeff_le hl hA0 hden
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ hK c d k) (hsum.mul_left K)
  have hα_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.pi / l :=
    div_pos (mul_pos (by positivity) Real.pi_pos) hl
  exact mul_nonneg (pow_nonneg hα_pos.le _) (by positivity)

/-- Under $\ell^1$ summability of $(c_{k+1}, d_{k+1})$, the $n$-th derivative-weighted resolved
coefficients $((k + 1)\pi / l)^n (|\tilde c_{k+1}| + |\tilde d_{k+1}|)$ are summable for every
$n \le \mathrm{activeOrder}(m, A)$. -/
theorem summable_pow_mul_resolvedCoeff_of_le_activeOrder {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {c d : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|))
    {n : ℕ} (hn : n ≤ activeOrder m A) :
    Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) * Real.pi / l) ^ n *
        (|resolvedCosCoeff l m A c d (k + 1)| + |resolvedSinCoeff l m A c d (k + 1)|)) := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (l / Real.pi)
  rw [← summable_nat_add_iff k₁]
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_nat_add_iff k₁).mpr (summable_pow_activeOrder_mul_resolvedCoeff hl hA0 hden hsum))
  · have hα_pos : 0 < (((k + k₁ + 1 : ℕ) : ℝ) * Real.pi / l) :=
      div_pos (mul_pos (by positivity) Real.pi_pos) hl
    exact mul_nonneg (pow_nonneg hα_pos.le _) (by positivity)
  · have hα1 : 1 ≤ (((k + k₁ + 1 : ℕ) : ℝ) * Real.pi / l) := by
      have hk_cast : (k₁ : ℝ) ≤ ((k + k₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k₁ ≤ k + k₁ + 1)
      exact (one_le_div hl).mpr (((div_le_iff₀ Real.pi_pos).mp hk₁).trans
        (mul_le_mul_of_nonneg_right hk_cast Real.pi_pos.le))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα1 hn) (by positivity)

/-- Under $\ell^1$ summability of $(c_{k+1}, d_{k+1})$, the resolved harmonic coefficients
$|\tilde c_{k+1}| + |\tilde d_{k+1}|$ are summable. -/
theorem summable_resolvedCoeff {l : ℝ} (hl : 0 < l) {m : ℕ} {A : ℕ → ℝ}
    (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {c d : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|)) :
    Summable (fun k : ℕ ↦
      |resolvedCosCoeff l m A c d (k + 1)| + |resolvedSinCoeff l m A c d (k + 1)|) := by
  simpa using summable_pow_mul_resolvedCoeff_of_le_activeOrder hl hA0 hden hsum (Nat.zero_le _)

/-- Under $\ell^1$ summability of $(c_{k+1}, d_{k+1})$, `constCoeffParticularPartialSum` converges
uniformly on $\mathbb{R}$ to `constCoeffParticularSeries`. -/
theorem tendstoUniformly_constCoeffParticularPartialSum {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    (c₀ : ℝ) {c d : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|)) :
    TendstoUniformly (fun N x ↦ constCoeffParticularPartialSum l m A c₀ c d N x)
      (constCoeffParticularSeries l m A c₀ c d) Filter.atTop :=
  Fourier.tendstoUniformly_trigPartialSum_of_summable l (c₀ / A 0)
    (summable_resolvedCoeff hl hA0 hden hsum)

/-- Under $\ell^1$ summability of $(c_{k+1}, d_{k+1})$, `constCoeffParticularLimit` equals
`constCoeffParticularSeries` at every $x \in \mathbb{R}$. -/
theorem constCoeffParticularLimit_eq_constCoeffParticularSeries {l : ℝ} (hl : 0 < l)
    {m : ℕ} {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    (c₀ : ℝ) {c d : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|))
    (x : ℝ) :
    constCoeffParticularLimit l m A c₀ c d x = constCoeffParticularSeries l m A c₀ c d x :=
  ((tendstoUniformly_constCoeffParticularPartialSum hl hA0 hden c₀ hsum).tendsto_at x).limUnder_eq

/-! ### 5. Polynomial symbol injectivity and quadratic-Hölder constancy -/

private lemma coeff_eq_zero_of_sum_pow_eq_zero {d : ℕ} {c : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : StrictMono x) (heval : ∀ k : ℕ, ∑ j ∈ Finset.range d, c j * (x k) ^ j = 0) :
    ∀ j < d, c j = 0 := by
  classical
  let P : Polynomial ℝ := ∑ j ∈ Finset.range d, Polynomial.monomial j (c j)
  have hP_eval : ∀ k : ℕ, P.eval (x k) = 0 := fun k ↦ by
    change (Polynomial.evalRingHom (x k)) P = 0
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    exact heval k
  have hP0 : P = 0 := by
    by_contra hP_ne
    let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image x
    have hS_sub : S ⊆ P.roots.toFinset := fun y hy ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hP_eval k))
    have hcard_S : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hx.injective, Finset.card_range]
    have hcard_le : S.card ≤ P.natDegree :=
      (Finset.card_le_card hS_sub).trans
        ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
    omega
  intro j hj
  have hsum_coeff : ∀ s : Finset ℕ,
      (∑ i ∈ s, Polynomial.monomial i (c i)).coeff j =
        ∑ i ∈ s, (Polynomial.monomial i (c i)).coeff j := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
  have hcoeff : P.coeff j = 0 := by simp [hP0]
  rw [show P.coeff j = ∑ i ∈ Finset.range d, (Polynomial.monomial i (c i)).coeff j from
    hsum_coeff (Finset.range d)] at hcoeff
  simpa only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range, hj, ↓reduceIte] using hcoeff

/-- If $0 < l$, $a_0 = b_0$, and both characteristic symbols `sigmaConst` and `omegaConst` agree
for all modes $k \ge 1$, then $a_n = b_n$ for all $n \le 2m$. -/
theorem eq_of_sigmaConst_eq_and_omegaConst_eq {l : ℝ} (hl : 0 < l) {m : ℕ} {a b : ℕ → ℝ}
    (ha0 : a 0 = b 0)
    (h : ∀ k : ℕ, 1 ≤ k →
      sigmaConst l m a k = sigmaConst l m b k ∧ omegaConst l m a k = omegaConst l m b k) :
    ∀ n ≤ 2 * m, a n = b n := by
  let x : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) * Real.pi / l) ^ 2
  have hx_mono : StrictMono x := fun i j hij ↦ by
    have hi_pos : 0 < ((i + 1 : ℕ) : ℝ) * Real.pi / l :=
      div_pos (mul_pos (by positivity) Real.pi_pos) hl
    have hij_lt : ((i + 1 : ℕ) : ℝ) * Real.pi / l < ((j + 1 : ℕ) : ℝ) * Real.pi / l :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1) Real.pi_pos) hl
    exact sq_lt_sq.mpr (by rw [abs_of_pos hi_pos, abs_of_pos (hi_pos.trans hij_lt)]; exact hij_lt)
  have heven_zero : ∀ j < m + 1, (-1 : ℝ) ^ j * (a (2 * j) - b (2 * j)) = 0 := by
    refine coeff_eq_zero_of_sum_pow_eq_zero hx_mono fun k ↦ ?_
    have hσ := sub_eq_zero.mpr (h (k + 1) (by omega)).1
    rw [sigmaConst_def, sigmaConst_def, ← Finset.sum_sub_distrib] at hσ
    rw [← hσ]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [x]; rw [← pow_mul]; ring
  have hodd_zero : ∀ j < m, (-1 : ℝ) ^ j * (a (2 * j + 1) - b (2 * j + 1)) = 0 := by
    refine coeff_eq_zero_of_sum_pow_eq_zero hx_mono fun k ↦ ?_
    have hω := sub_eq_zero.mpr (h (k + 1) (by omega)).2
    rw [omegaConst_def, omegaConst_def, ← Finset.sum_sub_distrib] at hω
    let α : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / l
    have hα_ne : α ≠ 0 := (div_pos (mul_pos (by positivity) Real.pi_pos) hl).ne'
    have hmul : α * ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ j * (a (2 * j + 1) - b (2 * j + 1)) * (x k) ^ j = 0 := by
      rw [Finset.mul_sum, ← hω]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [x, α]; rw [← pow_mul, pow_succ]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hα_ne
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ha0
  · rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (heven_zero j (by omega))).resolve_left
        (pow_ne_zero j (by norm_num)))
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (hodd_zero j (by omega))).resolve_left
        (pow_ne_zero j (by norm_num)))

private lemma eq_of_div_sq_add_sq_eq {u₁ v₁ u₂ v₂ : ℝ}
    (hd₁ : u₁ ^ 2 + v₁ ^ 2 ≠ 0) (hd₂ : u₂ ^ 2 + v₂ ^ 2 ≠ 0)
    (hu : u₁ / (u₁ ^ 2 + v₁ ^ 2) = u₂ / (u₂ ^ 2 + v₂ ^ 2))
    (hv : v₁ / (u₁ ^ 2 + v₁ ^ 2) = v₂ / (u₂ ^ 2 + v₂ ^ 2)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hinv {u v : ℝ} (hd : u ^ 2 + v ^ 2 ≠ 0) :
      (u / (u ^ 2 + v ^ 2)) / ((u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2) = u ∧
        (v / (u ^ 2 + v ^ 2)) / ((u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2) = v := by
    have hsq : (u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2 = (u ^ 2 + v ^ 2)⁻¹ := by
      field_simp [hd]
    rw [hsq]
    exact ⟨by field_simp [hd], by field_simp [hd]⟩
  obtain ⟨hiu₁, hiv₁⟩ := hinv hd₁
  obtain ⟨hiu₂, hiv₂⟩ := hinv hd₂
  rw [hu, hv] at hiu₁ hiv₁
  exact ⟨hiu₁.symm.trans hiu₂, hiv₁.symm.trans hiv₂⟩

/-- Quadratic-Hölder rigidity of variable-coefficient ODE symbols: if $A_0 = 1$ on $[-l, l[$,
$\sigma_k(x)^2 + \omega_k(x)^2 \ne 0$ on $[-l, l[$ for all $k \ge 1$, and both normalized symbol
ratios $\omega_k / (\sigma_k^2 + \omega_k^2)$ and $\sigma_k / (\sigma_k^2 + \omega_k^2)$ satisfy a
quadratic-Hölder bound with exponent $2$ on $[-l, l[$, then every coefficient $A_n$ ($n \le 2m$)
is constant on $[-l, l[$ and equals $A_n(-l)$. -/
theorem coeff_eq_at_neg_left_of_quadratic_holder {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ → ℝ} (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x = 1)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2 ≠ 0)
    (hholder : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Ico (-l) l, ∀ h : ℝ,
      x + h ∈ Set.Ico (-l) l →
        |omegaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            omegaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2 ∧
        |sigmaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            sigmaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2) :
    ∀ n ≤ 2 * m, ∀ x ∈ Set.Ico (-l) l, A n x = A n (-l) := by
  obtain ⟨C, _, hC⟩ := hholder
  have hneg_mem : -l ∈ Set.Ico (-l) l := ⟨le_rfl, by linarith⟩
  intro n hn x hx
  refine eq_of_sigmaConst_eq_and_omegaConst_eq hl (a := fun j ↦ A j x) (b := fun j ↦ A j (-l))
    ((hA0 x hx).trans (hA0 (-l) hneg_mem).symm) (fun k hk ↦ ?_) n hn
  have ho_ratio := eq_of_abs_sub_le_mul_sq_on_Ico
    (g := fun z ↦ omegaVar l m A k z / (sigmaVar l m A k z ^ 2 + omegaVar l m A k z ^ 2))
    (fun y hy h hyh ↦ (hC k hk y hy h hyh).1) hx hneg_mem
  have hs_ratio := eq_of_abs_sub_le_mul_sq_on_Ico
    (g := fun z ↦ sigmaVar l m A k z / (sigmaVar l m A k z ^ 2 + omegaVar l m A k z ^ 2))
    (fun y hy h hyh ↦ (hC k hk y hy h hyh).2) hx hneg_mem
  exact eq_of_div_sq_add_sq_eq (hden x hx k hk) (hden (-l) hneg_mem k hk) hs_ratio ho_ratio

/-- Under the quadratic-Hölder symbol hypotheses on $[-l, l[$, `varParticularSeriesUnitA0` agrees
throughout $[-l, l[$ with the constant-coefficient series frozen at $-l$. -/
theorem varParticularSeriesUnitA0_eq_constCoeffParticularSeries_of_quadratic_holder
    {l : ℝ} (hl : 0 < l) {m : ℕ} {A : ℕ → ℝ → ℝ}
    (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x = 1)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2 ≠ 0)
    (hholder : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Ico (-l) l, ∀ h : ℝ,
      x + h ∈ Set.Ico (-l) l →
        |omegaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            omegaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2 ∧
        |sigmaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            sigmaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2)
    (c₀ : ℝ) (c d : ℕ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (-l) l) :
    varParticularSeriesUnitA0 l m A c₀ c d x =
      constCoeffParticularSeries l m (fun n ↦ A n (-l)) c₀ c d x := by
  have hconst := coeff_eq_at_neg_left_of_quadratic_holder hl hA0 hden hholder
  rw [varParticularSeriesUnitA0_eq_varParticularSeries l m A c₀ c d (hA0 x hx),
    varParticularSeries_def]
  exact constCoeffParticularSeries_congr l m (fun n hn ↦ hconst n hn x hx) c₀ c d x

/-! ### 6. Concrete step-coefficient and constant-coefficient benchmark data on `[-π, π[` -/

/-- Subinterval coefficient table `Fin 23 → Fin 4 → ℝ` for the 22nd-order step-coefficient
differential equation on the four-quarter partition of $[-\pi, \pi[$. -/
noncomputable def ode41Val (n : Fin 23) : Fin 4 → ℝ :=
  match n.1 with
  | 0 => ![1, 1, 1, 1]
  | 2 => ![-1 / 1000, -2 / 1000, -1 / 1000, -2 / 1000]
  | 5 => ![1 / 100, -1 / 100, 2 / 1000, -2 / 1000]
  | 14 => ![1 / 10, -1 / 10, -4 / 10, 7 / 1000]
  | 20 => ![-1 / 100, 1 / 100, 2 / 1000, -22 / 100]
  | 22 => ![1 / 1000, -1 / 1000, 3 / 10000, -3 / 10000]
  | _ => 0

/-- Definitional unfolding of `ode41Val`. -/
theorem ode41Val_def (n : Fin 23) :
    ode41Val n =
      match n.1 with
      | 0 => ![1, 1, 1, 1]
      | 2 => ![-1 / 1000, -2 / 1000, -1 / 1000, -2 / 1000]
      | 5 => ![1 / 100, -1 / 100, 2 / 1000, -2 / 1000]
      | 14 => ![1 / 10, -1 / 10, -4 / 10, 7 / 1000]
      | 20 => ![-1 / 100, 1 / 100, 2 / 1000, -22 / 100]
      | 22 => ![1 / 1000, -1 / 1000, 3 / 10000, -3 / 10000]
      | _ => 0 := by rfl

/-- Step-function coefficient family $A_n(x)$ on `piQuarterPartition` for the 22nd-order
benchmark differential equation. -/
noncomputable def ode41Coeff (n : ℕ) (x : ℝ) : ℝ :=
  if h : n < 23 then stepFun piQuarterPartition (ode41Val ⟨n, h⟩) x else 0

/-- Definitional unfolding of `ode41Coeff`. -/
theorem ode41Coeff_def (n : ℕ) (x : ℝ) :
    ode41Coeff n x =
      if h : n < 23 then stepFun piQuarterPartition (ode41Val ⟨n, h⟩) x else 0 := by rfl

/-- Every coefficient function `ode41Coeff n` is a simple step function on $[-\pi, \pi[$. -/
theorem isSimpleStepOn_ode41Coeff (n : ℕ) : IsSimpleStepOn Real.pi (ode41Coeff n) := by
  by_cases hn : n < 23
  · rw [show ode41Coeff n = stepFun piQuarterPartition (ode41Val ⟨n, hn⟩) from
      funext fun x ↦ by simp [ode41Coeff, hn]]
    exact isSimpleStepOn_stepFun piQuarterPartition (ode41Val ⟨n, hn⟩)
  · rw [show ode41Coeff n = fun _ ↦ 0 from funext fun x ↦ by simp [ode41Coeff, hn]]
    exact isSimpleStepOn_const Real.pi_pos 0

/-- On $[-\pi, \pi[$, the zeroth-order coefficient `ode41Coeff 0 x` equals $1$. -/
theorem ode41Coeff_zero_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (-Real.pi) Real.pi) :
    ode41Coeff 0 x = 1 := by
  have h0 : (0 : ℕ) < 23 := by decide
  simp only [ode41Coeff_def, h0, ↓reduceDIte]
  exact (forall_mem_Ico_stepFun_iff piQuarterPartition (ode41Val ⟨0, h0⟩)
    (p := fun v ↦ v = 1)).mpr (fun q ↦ by fin_cases q <;> norm_num [ode41Val]) x hx

/-- On $[-\pi, \pi[$, the top-order coefficient `ode41Coeff 22 x` is nonzero. -/
theorem ode41Coeff_twentyTwo_ne_zero {x : ℝ} (hx : x ∈ Set.Ico (-Real.pi) Real.pi) :
    ode41Coeff 22 x ≠ 0 := by
  have h22 : (22 : ℕ) < 23 := by decide
  simp only [ode41Coeff_def, h22, ↓reduceDIte]
  exact (forall_mem_Ico_stepFun_iff piQuarterPartition (ode41Val ⟨22, h22⟩)
    (p := fun v ↦ v ≠ 0)).mpr (fun q ↦ by fin_cases q <;> norm_num [ode41Val]) x hx

/-- At every $x \in [-\pi, \pi[$, the active differentiation order of `ode41Coeff` ($m = 11$) is
$22$. -/
theorem activeOrder_ode41Coeff {x : ℝ} (hx : x ∈ Set.Ico (-Real.pi) Real.pi) :
    activeOrder 11 (fun n ↦ ode41Coeff n x) = 22 :=
  activeOrder_eq_two_mul_of_ne_zero (ode41Coeff_twentyTwo_ne_zero hx)

/-- On $[-\pi, \pi[$, the fifth-order coefficient `ode41Coeff 5 x` is nonzero. -/
theorem ode41Coeff_five_ne_zero {x : ℝ} (hx : x ∈ Set.Ico (-Real.pi) Real.pi) :
    ode41Coeff 5 x ≠ 0 := by
  have h5 : (5 : ℕ) < 23 := by decide
  simp only [ode41Coeff_def, h5, ↓reduceDIte]
  exact (forall_mem_Ico_stepFun_iff piQuarterPartition (ode41Val ⟨5, h5⟩)
    (p := fun v ↦ v ≠ 0)).mpr (fun q ↦ by fin_cases q <;> norm_num [ode41Val]) x hx

/-- Closed form of the odd characteristic symbol of `ode41Coeff`:
`omegaVar Real.pi 11 ode41Coeff k x = ode41Coeff 5 x * (k : ℝ) ^ 5`. -/
theorem omegaVar_ode41Coeff (k : ℕ) (x : ℝ) :
    omegaVar Real.pi 11 ode41Coeff k x = ode41Coeff 5 x * (k : ℝ) ^ 5 := by
  rw [omegaVar_def, omegaConst_def, Finset.sum_eq_single 2]
  · rw [mul_div_cancel_right₀ (k : ℝ) Real.pi_ne_zero]; ring
  · intro j hj hj2
    have hj_lt : j < 11 := Finset.mem_range.mp hj
    have h2j1 : 2 * j + 1 < 23 := by omega
    have hval0 : ode41Val ⟨2 * j + 1, h2j1⟩ = 0 := by
      interval_cases j <;> first | rfl | exact False.elim (hj2 rfl)
    have hstep0 : ode41Coeff (2 * j + 1) x = 0 := by
      simp [ode41Coeff_def, h2j1, hval0, stepFun_def]
    rw [hstep0]; ring
  · exact fun h2 ↦ False.elim (h2 (Finset.mem_range.mpr (by decide)))

/-- Strict positivity of $\sigma_k(x)^2 + \omega_k(x)^2 > 0$ for `ode41Coeff` at every mode
$k \ge 1$ and every $x \in [-\pi, \pi[$. -/
theorem sigmaVar_sq_add_omegaVar_sq_ode41Coeff_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ico (-Real.pi) Real.pi) :
    0 < sigmaVar Real.pi 11 ode41Coeff k x ^ 2 + omegaVar Real.pi 11 ode41Coeff k x ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have ho_ne : omegaVar Real.pi 11 ode41Coeff k x ≠ 0 := by
    rw [omegaVar_ode41Coeff]
    exact mul_ne_zero (ode41Coeff_five_ne_zero hx) (pow_ne_zero 5 hk_pos.ne')
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ho_ne)

/-- The four smooth constant-coefficient particular-solution branches $g_q : \mathbb{R} \to
\mathbb{R}$ associated to the four quarter-intervals of `ode41Coeff` with forcing $1 + 2\cos x$. -/
noncomputable def ode41Branch (q : Fin 4) (x : ℝ) : ℝ :=
  constCoeffParticularSeries Real.pi 11
    (fun n ↦ if h : n < 23 then ode41Val ⟨n, h⟩ q else 0)
    2 (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0) x

/-- Definitional unfolding of `ode41Branch`. -/
theorem ode41Branch_def (q : Fin 4) (x : ℝ) :
    ode41Branch q x =
      constCoeffParticularSeries Real.pi 11
        (fun n ↦ if h : n < 23 then ode41Val ⟨n, h⟩ q else 0)
        2 (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0) x := by rfl

/-- Each branch `ode41Branch q` equals a first-order trigonometric partial sum
`Fourier.trigPartialSum` of truncation order $1$. -/
theorem ode41Branch_eq_trigPartialSum (q : Fin 4) (x : ℝ) :
    ode41Branch q x =
      Fourier.trigPartialSum Real.pi 2
        (resolvedCosCoeff Real.pi 11 (fun n ↦ if h : n < 23 then ode41Val ⟨n, h⟩ q else 0)
          (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0))
        (resolvedSinCoeff Real.pi 11 (fun n ↦ if h : n < 23 then ode41Val ⟨n, h⟩ q else 0)
          (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0))
        1 x := by
  have h0 : (if h : (0 : ℕ) < 23 then ode41Val ⟨0, h⟩ q else 0) = 1 := by
    have hlt : (0 : ℕ) < 23 := by decide
    simp only [hlt, ↓reduceDIte]
    fin_cases q <;> norm_num [ode41Val]
  rw [ode41Branch_def, constCoeffParticularSeries_eq_partialSum Real.pi 11 _ 2
    (N := 1) (fun k hk ↦ ⟨by simp [show k ≠ 1 by omega], rfl⟩) x,
    constCoeffParticularPartialSum_def, h0, div_one]

/-- Every branch `ode41Branch q` is smooth (`ContDiff ℝ ∞`) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_ode41Branch (q : Fin 4) : ContDiff ℝ ∞ (ode41Branch q) := by
  rw [funext (ode41Branch_eq_trigPartialSum q)]
  exact Fourier.contDiff_trigPartialSum _ _ _ _ 1

/-- On the $q$-th quarter-subinterval `piQuarterPartition.subinterval q`, `varParticularSeries`
for `ode41Coeff` coincides with `ode41Branch q`. -/
theorem varParticularSeries_ode41Coeff_eq_ode41Branch {q : Fin 4} {x : ℝ}
    (hx : x ∈ piQuarterPartition.subinterval q) :
    varParticularSeries Real.pi 11 ode41Coeff 2 (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0) x =
      ode41Branch q x := by
  rw [varParticularSeries_def, ode41Branch_def]
  refine constCoeffParticularSeries_congr Real.pi 11 (fun n _ ↦ ?_) 2 _ _ x
  by_cases hn : n < 23
  · simp only [ode41Coeff_def, hn, ↓reduceDIte]
    exact stepFun_of_mem_subinterval (ode41Val ⟨n, hn⟩) hx
  · simp [ode41Coeff_def, hn]

/-- Indicator-sum decomposition of `varParticularSeries` for `ode41Coeff` across the four quarters
of $[-\pi, \pi[$. -/
theorem varParticularSeries_ode41Coeff_eq_sum_indicator {x : ℝ}
    (hx : x ∈ Set.Ico (-Real.pi) Real.pi) :
    varParticularSeries Real.pi 11 ode41Coeff 2 (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0) x =
      ∑ q : Fin 4, Set.indicator (piQuarterPartition.subinterval q) (ode41Branch q) x := by
  obtain ⟨q, hxq, _⟩ := piQuarterPartition.existsUnique_mem_subinterval hx
  rw [piQuarterPartition.sum_subinterval_indicator_of_mem ode41Branch hxq,
    varParticularSeries_ode41Coeff_eq_ode41Branch hxq]

/-- Constant-coefficient sequence $A_0 = 1$, $A_2 = -1$, and $A_n = 0$ otherwise, corresponding to
the differential operator $\Psi - \Psi''$. -/
def ode44Coeff (n : ℕ) : ℝ :=
  match n with
  | 0 => 1
  | 2 => -1
  | _ => 0

/-- Definitional unfolding of `ode44Coeff`. -/
theorem ode44Coeff_def (n : ℕ) :
    ode44Coeff n =
      match n with
      | 0 => 1
      | 2 => -1
      | _ => 0 := by rfl

@[simp, grind =]
theorem ode44Coeff_zero : ode44Coeff 0 = 1 := by rfl

@[simp, grind =]
theorem ode44Coeff_two : ode44Coeff 2 = -1 := by rfl

private lemma ode44Coeff_eq_zero {n : ℕ} (h0 : n ≠ 0) (h2 : n ≠ 2) : ode44Coeff n = 0 := by
  match n with
  | 0 => exact False.elim (h0 rfl)
  | 1 => rfl
  | 2 => exact False.elim (h2 rfl)
  | _ + 3 => rfl

/-- For $1 \le m$, `sigmaConst Real.pi m ode44Coeff k = 1 + k^2`. -/
theorem sigmaConst_ode44Coeff {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    sigmaConst Real.pi m ode44Coeff k = 1 + (k : ℝ) ^ 2 := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [sigmaConst_def, ← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide)]
    have hpi : (k : ℝ) * Real.pi / Real.pi = (k : ℝ) :=
      mul_div_cancel_right₀ (k : ℝ) Real.pi_ne_zero
    simp only [Nat.mul_zero, pow_zero, ode44Coeff_zero, mul_one, pow_one, ode44Coeff_two, hpi]
    ring
  · intro n _ hn_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn_not
    simp [ode44Coeff_eq_zero (n := 2 * n) (by omega) (by omega)]

/-- The odd characteristic symbol `omegaConst Real.pi m ode44Coeff k` vanishes for all $m, k$. -/
@[simp, grind =]
theorem omegaConst_ode44Coeff (m k : ℕ) : omegaConst Real.pi m ode44Coeff k = 0 := by
  rw [omegaConst_def]
  exact Finset.sum_eq_zero fun n _ ↦ by
    simp [ode44Coeff_eq_zero (n := 2 * n + 1) (by omega) (by omega)]

/-- Strict positivity of $\sigma_k^2 + \omega_k^2$ for `ode44Coeff` at all $m, k \in \mathbb{N}$. -/
theorem sigmaConst_sq_add_omegaConst_sq_ode44Coeff_pos (m k : ℕ) :
    0 < sigmaConst Real.pi m ode44Coeff k ^ 2 + omegaConst Real.pi m ode44Coeff k ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [sigmaConst_def]
  · rw [sigmaConst_ode44Coeff (Nat.one_le_iff_ne_zero.mpr hm0), omegaConst_ode44Coeff]
    positivity

/-- For $1 \le m$, the active differentiation order of `ode44Coeff` equals $2$. -/
theorem activeOrder_ode44Coeff {m : ℕ} (hm : 1 ≤ m) : activeOrder m ode44Coeff = 2 := by
  refine le_antisymm ?_ (le_activeOrder_of_ne_zero (by omega) (by simp))
  rw [activeOrder_def]
  refine Finset.sup_le fun n hn ↦ ?_
  have hne : ode44Coeff n ≠ 0 := (Finset.mem_filter.mp hn).2
  dsimp only [id]
  by_contra hgt; push Not at hgt
  exact hne (ode44Coeff_eq_zero (by omega) (by omega))

/-- For $1 \le m$ and all $x \in \mathbb{R}$, the particular-solution series for $\Psi - \Psi'' =
1/2 + \cos x$ evaluates to $1/2 + (1/2)\cos x$. -/
theorem constCoeffParticularSeries_ode44Coeff {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    constCoeffParticularSeries Real.pi m ode44Coeff 1 (fun k ↦ if k = 1 then 1 else 0)
        (fun _ ↦ 0) x =
      1 / 2 + (1 / 2) * Real.cos x := by
  rw [constCoeffParticularSeries_eq_partialSum Real.pi m ode44Coeff 1
      (N := 1) (fun k hk ↦ ⟨by simp [show k ≠ 1 by omega], rfl⟩) x,
    constCoeffParticularPartialSum_def, Fourier.trigPartialSum_eq_sum_range, Finset.sum_range_one]
  have hσ1 : sigmaConst Real.pi m ode44Coeff 1 = 2 := by
    rw [sigmaConst_ode44Coeff hm 1]; norm_num
  have hcos1 :
      resolvedCosCoeff Real.pi m ode44Coeff (fun k ↦ if k = 1 then 1 else 0) (fun _ ↦ 0) 1 =
        1 / 2 := by
    rw [resolvedCosCoeff_def, hσ1, omegaConst_ode44Coeff]; norm_num
  have hsin1 :
      resolvedSinCoeff Real.pi m ode44Coeff (fun k ↦ if k = 1 then 1 else 0) (fun _ ↦ 0) 1 =
        0 := by
    rw [resolvedSinCoeff_def, hσ1, omegaConst_ode44Coeff]; norm_num
  have harg : ((1 : ℕ) : ℝ) * Real.pi * x / Real.pi = x := by
    simp only [Nat.cast_one, one_mul]
    exact mul_div_cancel_left₀ x Real.pi_ne_zero
  simp only [ode44Coeff_zero, div_one, zero_add, hcos1, hsin1, harg, zero_mul, add_zero]

end Papers.arxiv_1505_06247

end
