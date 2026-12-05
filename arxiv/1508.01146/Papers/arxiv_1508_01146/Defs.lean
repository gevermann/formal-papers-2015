module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael E. Beyer, "Minimizing the CDF Path
   Length: A Novel Perspective on Uniformity and Uncertainty of Bounded Distributions",
   arXiv:1508.01146 (v1), https://arxiv.org/abs/1508.01146. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for CDF Path Length and Shortest Path Distributions

This module defines the cumulative distribution function (CDF) path length functional, the
uniformity index, raw moment constraints, the isoperimetric Euler–Lagrange Lagrangian and
shortest-path density family, uniform-partition discretization primitives, and the difference
ratio on bounded real intervals `[a, b]`.

## Main declarations

* `IsDensityOn`: predicate asserting that `f : ℝ → ℝ` is a nonnegative interval-integrable
  probability density on `[a, b]` with `a < b`.
* `cdfPathLength`: arc length `∫ t in a..b, √(1 + f(t)²)` of the CDF graph on `[a, b]`.
* `uniformDensity`, `uniformityIndex`: uniform density `1 / (b - a)` on `[a, b]` and the
  normalized uniformity index `√(1 + (b - a)²) / cdfPathLength a b f`.
* `rawMoment`, `rawMomentConstraint`: `k`-th raw moment `∫ x in a..b, x ^ k * f(x)` and the
  `m`-dimensional raw moment residual vector `(∫ x in a..b, x ^ i * f(x) - μ_i)_{i=1}^m`.
* `isoperimetricLagrangian`, `spdDensity`: the isoperimetric Lagrangian
  `√(1 + u²) + ∑_{i=0}^m λ_i x^i u` and the Euler–Lagrange stationary density family
  `(∑_{i=0}^m λ_i x^i) / √(1 - (∑_{i=0}^m λ_i x^i)²)`.
* `gridStep`, `gridNode`, `gridMidpoint`, `momentWeight`, `piecewiseUniform`: uniform
  `n`-subinterval discretization of `[a, b]` and piecewise-constant density approximation.
* `differenceRatio`: relative excess CDF path length ratio comparing a reference density
  against a shortest-path density on `[a, b]`.

## Source correspondence

* `SPDLaTeX.tex` (`arXiv:1508.01146v1`):
  - Section 2 (Uniformity): `IsDensityOn`, `cdfPathLength`, `uniformDensity`, `uniformityIndex`.
  - Section 3 (Eqs. (1)–(3)): `rawMoment`, `rawMomentConstraint`, `isoperimetricLagrangian`,
    `spdDensity`.
  - Section 4 (Eq. (4)): `gridStep`, `gridNode`, `gridMidpoint`, `momentWeight`,
    `piecewiseUniform`.
  - Section 5.2 (Eq. (8)): `differenceRatio`.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_1508_01146

/-- Predicate asserting that `f : ℝ → ℝ` is a nonnegative interval-integrable probability
density on `[a, b]` with `a < b`. -/
@[expose] def IsDensityOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  a < b ∧ (∀ x ∈ Icc a b, 0 ≤ f x) ∧ IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = 1

/-- Unfolding lemma for `IsDensityOn`. -/
lemma isDensityOn_def {a b : ℝ} {f : ℝ → ℝ} :
    IsDensityOn a b f ↔
      a < b ∧ (∀ x ∈ Icc a b, 0 ≤ f x) ∧ IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = 1 :=
  Iff.rfl

/-- Strict inequality `a < b` extracted from `IsDensityOn a b f`. -/
lemma IsDensityOn.lt {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) : a < b :=
  hf.1

/-- Nonnegativity on `[a, b]` extracted from `IsDensityOn a b f`. -/
lemma IsDensityOn.nonneg {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) {x : ℝ}
    (hx : x ∈ Icc a b) : 0 ≤ f x :=
  hf.2.1 x hx

/-- Interval integrability extracted from `IsDensityOn a b f`. -/
lemma IsDensityOn.intervalIntegrable {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    IntervalIntegrable f volume a b :=
  hf.2.2.1

/-- Total probability mass `1` on `[a, b]` extracted from `IsDensityOn a b f`. -/
lemma IsDensityOn.integral_eq_one {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    ∫ x in a..b, f x = 1 :=
  hf.2.2.2

/-- The arc length `∫ t in a..b, √(1 + f(t)²)` of the cumulative distribution function graph
`{(x, F(x)) : x ∈ [a, b]}` associated with a density `f = F'`. -/
@[expose] noncomputable def cdfPathLength (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (1 + f t ^ 2)

/-- Unfolding lemma for `cdfPathLength`. -/
lemma cdfPathLength_def (a b : ℝ) (f : ℝ → ℝ) :
    cdfPathLength a b f = ∫ t in a..b, Real.sqrt (1 + f t ^ 2) :=
  rfl

/-- The constant density `1 / (b - a)` of the uniform distribution on `[a, b]`. -/
@[expose] noncomputable def uniformDensity (a b : ℝ) (_x : ℝ) : ℝ :=
  1 / (b - a)

/-- Evaluation lemma for `uniformDensity`. -/
@[simp]
lemma uniformDensity_apply (a b x : ℝ) : uniformDensity a b x = 1 / (b - a) :=
  rfl

/-- The uniformity index `√(1 + (b - a)²) / cdfPathLength a b f` comparing the straight-line
uniform CDF path length on `[a, b]` to the CDF path length of `f`. -/
@[expose] noncomputable def uniformityIndex (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (1 + (b - a) ^ 2) / cdfPathLength a b f

/-- Unfolding lemma for `uniformityIndex`. -/
lemma uniformityIndex_def (a b : ℝ) (f : ℝ → ℝ) :
    uniformityIndex a b f = Real.sqrt (1 + (b - a) ^ 2) / cdfPathLength a b f :=
  rfl

/-- The `k`-th raw moment `∫ x in a..b, x ^ k * f(x)` of `f` on `[a, b]`. -/
@[expose] noncomputable def rawMoment (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in a..b, x ^ k * f x

/-- Unfolding lemma for `rawMoment`. -/
lemma rawMoment_def (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    rawMoment a b f k = ∫ x in a..b, x ^ k * f x :=
  rfl

/-- The `i`-th component (`1 ≤ i + 1 ≤ m`) of the raw moment constraint residual vector
`C^m(f; μ) = (∫_a^b x^i f(x) dx - μ_i)_{i=1}^m`. -/
@[expose] noncomputable def rawMomentConstraint (a b : ℝ) {m : ℕ} (f : ℝ → ℝ) (μ : Fin (m + 1) → ℝ)
    (i : Fin m) : ℝ :=
  rawMoment a b f (i.val + 1) - μ i.succ

/-- Evaluation lemma for `rawMomentConstraint`. -/
@[simp]
lemma rawMomentConstraint_apply (a b : ℝ) {m : ℕ} (f : ℝ → ℝ) (μ : Fin (m + 1) → ℝ) (i : Fin m) :
    rawMomentConstraint a b f μ i = rawMoment a b f (i.val + 1) - μ i.succ :=
  rfl

/-- The isoperimetric Euler–Lagrange integrand
`ϕ[x; u, λ] = √(1 + u²) + ∑_{i=0}^m λ_i x^i u` for raw moment constraints up to order `m`. -/
@[expose] noncomputable def isoperimetricLagrangian {m : ℕ} (x u : ℝ) (lam : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt (1 + u ^ 2) + ∑ i : Fin (m + 1), lam i * x ^ i.val * u

/-- Unfolding lemma for `isoperimetricLagrangian`. -/
lemma isoperimetricLagrangian_def {m : ℕ} (x u : ℝ) (lam : Fin (m + 1) → ℝ) :
    isoperimetricLagrangian x u lam =
      Real.sqrt (1 + u ^ 2) + ∑ i : Fin (m + 1), lam i * x ^ i.val * u :=
  rfl

/-- The Euler–Lagrange stationary density candidate
`f(x; λ) = (∑_{i=0}^m λ_i x^i) / √(1 - (∑_{i=0}^m λ_i x^i)²)`
for raw moment constraints up to order `m`. -/
@[expose] noncomputable def spdDensity {m : ℕ} (lam : Fin (m + 1) → ℝ) (x : ℝ) : ℝ :=
  (∑ i : Fin (m + 1), lam i * x ^ i.val) /
    Real.sqrt (1 - (∑ i : Fin (m + 1), lam i * x ^ i.val) ^ 2)

/-- Unfolding lemma for `spdDensity`. -/
lemma spdDensity_def {m : ℕ} (lam : Fin (m + 1) → ℝ) (x : ℝ) :
    spdDensity lam x =
      (∑ i : Fin (m + 1), lam i * x ^ i.val) /
        Real.sqrt (1 - (∑ i : Fin (m + 1), lam i * x ^ i.val) ^ 2) :=
  rfl

/-- Uniform subinterval width `δ_n = (b - a) / n` for an `n`-cell partition of `[a, b]`. -/
@[expose] noncomputable def gridStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n

/-- Unfolding lemma for `gridStep`. -/
lemma gridStep_def (a b : ℝ) (n : ℕ) : gridStep a b n = (b - a) / n :=
  rfl

/-- The `i`-th partition node `x_i = a + i * δ_n` of `[a, b]`. -/
@[expose] noncomputable def gridNode (a b : ℝ) (n i : ℕ) : ℝ :=
  a + i * gridStep a b n

/-- Evaluation lemma for `gridNode`. -/
@[simp]
lemma gridNode_apply (a b : ℝ) (n i : ℕ) : gridNode a b n i = a + i * gridStep a b n :=
  rfl

/-- Midpoint `p_i = (2 * a + (2 * i + 1) * δ_n) / 2` of the `i`-th subinterval
`[x_i, x_{i+1})` (`i : Fin n`). -/
@[expose] noncomputable def gridMidpoint (a b : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  (2 * a + (2 * i.val + 1) * gridStep a b n) / 2

/-- Evaluation lemma for `gridMidpoint`. -/
@[simp]
lemma gridMidpoint_apply (a b : ℝ) (n : ℕ) (i : Fin n) :
    gridMidpoint a b n i = (2 * a + (2 * i.val + 1) * gridStep a b n) / 2 :=
  rfl

/-- The `k`-th monomial quadrature weight `δ_{n,i}^k = ∫_{x_i}^{x_{i+1}} z^k dz` on the
`i`-th subinterval of `[a, b]`. -/
@[expose] noncomputable def momentWeight (a b : ℝ) (n k : ℕ) (i : Fin n) : ℝ :=
  ∫ z in gridNode a b n i.val..gridNode a b n (i.val + 1), z ^ k

/-- Unfolding lemma for `momentWeight`. -/
lemma momentWeight_def (a b : ℝ) (n k : ℕ) (i : Fin n) :
    momentWeight a b n k i = ∫ z in gridNode a b n i.val..gridNode a b n (i.val + 1), z ^ k :=
  rfl

/-- Piecewise-constant approximation `f^*(x) = ∑_{i=0}^{n-1} vals(i) · 1_{[x_i, x_{i+1})}(x)` on
the uniform `n`-subinterval partition of `[a, b]`. -/
@[expose] noncomputable def piecewiseUniform (a b : ℝ) {n : ℕ} (vals : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, indicator (Ico (gridNode a b n i.val) (gridNode a b n (i.val + 1)))
    (fun _ => vals i) x

/-- Evaluation lemma for `piecewiseUniform`. -/
@[simp]
lemma piecewiseUniform_apply (a b : ℝ) {n : ℕ} (vals : Fin n → ℝ) (x : ℝ) :
    piecewiseUniform a b vals x =
      ∑ i : Fin n, indicator (Ico (gridNode a b n i.val) (gridNode a b n (i.val + 1)))
        (fun _ => vals i) x :=
  rfl

/-- The difference ratio `(L[f_ME] - √(1 + (b - a)²)) / (L[f_SP] - √(1 + (b - a)²))` comparing
the excess CDF path length of a reference density `f_ME` to that of a shortest-path density
`f_SP` on `[a, b]`. -/
@[expose] noncomputable def differenceRatio (a b : ℝ) (fME fSP : ℝ → ℝ) : ℝ :=
  (cdfPathLength a b fME - Real.sqrt (1 + (b - a) ^ 2)) /
    (cdfPathLength a b fSP - Real.sqrt (1 + (b - a) ^ 2))

/-- Unfolding lemma for `differenceRatio`. -/
lemma differenceRatio_def (a b : ℝ) (fME fSP : ℝ → ℝ) :
    differenceRatio a b fME fSP =
      (cdfPathLength a b fME - Real.sqrt (1 + (b - a) ^ 2)) /
        (cdfPathLength a b fSP - Real.sqrt (1 + (b - a) ^ 2)) :=
  rfl

/-- Whenever `f` is interval-integrable on `[a, b]`, `t ↦ √(1 + f(t)²)` is interval-integrable
on `[a, b]` since `0 ≤ √(1 + u²) ≤ 1 + ‖u‖`. -/
lemma intervalIntegrable_sqrt_one_add_sq {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => Real.sqrt (1 + f t ^ 2)) volume a b := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (uIoc a b)) := by
    rcases le_total a b with hab | hba
    · rw [uIoc_of_le hab]; exact hf.1.aestronglyMeasurable
    · rw [uIoc_of_ge hba]; exact hf.2.aestronglyMeasurable
  have hmeas :
      AEStronglyMeasurable (fun t => Real.sqrt (1 + f t ^ 2)) (volume.restrict (uIoc a b)) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).comp_aestronglyMeasurable
      hf_meas
  refine IntervalIntegrable.mono_fun'
    ((intervalIntegrable_const (c := (1 : ℝ))).add hf.norm) hmeas ?_
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : 1 + f t ^ 2 ≤ (1 + ‖f t‖) ^ 2 := by
    have hn : 0 ≤ ‖f t‖ := norm_nonneg _
    have hsq_eq : ‖f t‖ ^ 2 = f t ^ 2 := Real.norm_eq_abs _ ▸ sq_abs _
    nlinarith
  calc
    Real.sqrt (1 + f t ^ 2) ≤ Real.sqrt ((1 + ‖f t‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 + ‖f t‖ := Real.sqrt_sq (by linarith [norm_nonneg (f t)])

/-- The CDF path length on `[a, b]` is strictly positive whenever `a < b` and `f` is
interval-integrable on `[a, b]`. -/
lemma cdfPathLength_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    0 < cdfPathLength a b f := by
  have h1 : (b - a : ℝ) ≤ cdfPathLength a b f := by
    rw [cdfPathLength_def]
    calc
      b - a = ∫ _t in a..b, (1 : ℝ) := by simp
      _ ≤ ∫ t in a..b, Real.sqrt (1 + f t ^ 2) := by
        refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
          (intervalIntegrable_sqrt_one_add_sq hf) fun t _ => ?_
        exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (f t)])
  linarith

/-- The constant density `1 / (b - a)` is a valid probability density on `[a, b]` whenever
`a < b`. -/
lemma isDensityOn_uniformDensity {a b : ℝ} (hab : a < b) :
    IsDensityOn a b (uniformDensity a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨hab, fun _ _ => div_nonneg zero_le_one hba.le, intervalIntegrable_const, ?_⟩
  simp only [uniformDensity_apply, intervalIntegral.integral_const, smul_eq_mul, one_div]
  exact mul_inv_cancel₀ hba.ne'

/-- The CDF path length of the uniform density on `[a, b]` (`a < b`) equals `√(1 + (b - a)²)`. -/
lemma cdfPathLength_uniformDensity {a b : ℝ} (hab : a < b) :
    cdfPathLength a b (uniformDensity a b) = Real.sqrt (1 + (b - a) ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [cdfPathLength_def]
  simp only [uniformDensity_apply, intervalIntegral.integral_const, smul_eq_mul]
  have hsq : 1 + (1 / (b - a)) ^ 2 = (1 + (b - a) ^ 2) / (b - a) ^ 2 := by
    field_simp [hba.ne']
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hba.le, mul_div_cancel₀ _ hba.ne']

/-- The uniformity index of the uniform density on `[a, b]` (`a < b`) equals `1`. -/
lemma uniformityIndex_uniformDensity {a b : ℝ} (hab : a < b) :
    uniformityIndex a b (uniformDensity a b) = 1 := by
  rw [uniformityIndex_def, cdfPathLength_uniformDensity hab]
  exact div_self (Real.sqrt_pos.mpr (by positivity)).ne'

/-- The uniformity index of any interval-integrable function on `[a, b]` (`a < b`) is strictly
positive. -/
lemma uniformityIndex_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    0 < uniformityIndex a b f :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (cdfPathLength_pos hab hf)

end Papers.arxiv_1508_01146
