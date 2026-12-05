module
/- Source paper attribution (adapted work):
Authors: Jerico B. Bacani and Julius Fergy T. Rabago.
Title: "On Linear Recursive Sequences with Coefficients in Arithmetic-Geometric Progressions",
arXiv:1503.05301 (arXiv:1503.05301v1), https://arxiv.org/abs/1503.05301.
Copyright © 2014 Jerico B. Bacani and Julius Fergy T. Rabago. This is an open access article
distributed under the Creative Commons Attribution License, which permits unrestricted use,
distribution, and reproduction in any medium, provided the original work is properly cited.
Source license: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
https://creativecommons.org/licenses/by/3.0/
(legal code: https://creativecommons.org/licenses/by/3.0/legalcode).
Provided "as-is" without warranties of any kind; see Sections 5–6 (Disclaimer of Warranties and
Limitation on Liability) of CC BY 3.0. Adaptation notice: this Lean 4 module is an AI-generated
formalization adapted and modified from the source preprint. Non-endorsement notice: neither the
authors nor any licensor endorses this adaptation or its use; nothing herein implies endorsement. -/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_1503_05301.Progressions

/-!
# Generating-Function Derivation (Approach 3)

This module formalizes under standard Lean axioms the generating-function derivation (Approach 3)
from Section 2 of Jerico B. Bacani and Julius Fergy T. Rabago, *On Linear Recursive Sequences with
Coefficients in Arithmetic-Geometric Progressions* (`arXiv:1503.05301v1`, lines 290–317), both
algebraically in the formal power series ring `PowerSeries R` and analytically for convergent real
power series on the common contraction disk `|μ₁ * t| < 1`, `|μ₂ * t| < 1`.

Specifically, we formalize:
1. The shifted formal generating series `Papers.arxiv_1503_05301.arithGeomGenSeries` representing
   `X(t) = ∑_{n=1}^∞ x_n t^{n-1} = ∑_{m=0}^∞ x_{m+1} t^m`, together with coefficient and
   constant-term evaluation lemmas over any semiring and injectivity modulo `x 0`.
2. Exact characterizations of the homogeneous order-two recurrence `x (n + 1) = P * x n + Q * x (n -
   1)` (`n ≥ 2`) in `PowerSeries R` over any commutative ring via both the shifted tail relation and
   the rational functional equations `(C Q * X ^ 2 + C P * X - 1) * arithGeomGenSeries x = C (P * x
   1 - x 2) * X - C (x 1)` and `(1 - C P * X - C Q * X ^ 2) * arithGeomGenSeries x = C (x 1) + C (x
   2 - P * x 1) * X`, specialized to `Papers.arxiv_1503_05301.IsArithGeomConvRec` with numerator
   coefficient `(a * r - d * r) * x 0`.
3. The formal geometric series `Papers.arxiv_1503_05301.geomPowerSeries`, its two-sided inverse
   identity with `1 - C c * X`, quadratic denominator factorization from Vieta relations `μ₁ + μ₂ =
   P` and `μ₁ * μ₂ = -Q`, the formal partial-fraction decomposition of `arithGeomGenSeries x` over
   any field when `μ₁ ≠ μ₂`, and termwise coefficient extraction yielding the distinct-root closed
   form and Binet formula for `IsArithGeomConvRec`.
4. Analytic convergence and generating-function identities over `ℝ` when `|μ₁ * t| < 1` and `|μ₂ *
   t| < 1`: non-vanishing of `arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1`, summability and
   `HasSum` to both the rational generating function and its partial-fraction expansion, the
   convergent shifted `tsum` recurrence Eq. (20), and a concrete check of the intermediate
   denominator-swap display on line 309 versus line 314.

## Main declarations

* `Papers.arxiv_1503_05301.arithGeomGenSeries`, `Papers.arxiv_1503_05301.arithGeomGenSeries_def`,
  `Papers.arxiv_1503_05301.coeff_arithGeomGenSeries`,
  `Papers.arxiv_1503_05301.constantCoeff_arithGeomGenSeries`,
  `Papers.arxiv_1503_05301.arithGeomGenSeries_inj`: shifted formal generating series `∑_{m=0}^∞
  x_{m+1} t^m` and its coefficient API.
* `Papers.arxiv_1503_05301.genSeries_sub_init_eq_iff_orderTwo`,
  `Papers.arxiv_1503_05301.quad_mul_arithGeomGenSeries_iff_orderTwo`,
  `Papers.arxiv_1503_05301.one_sub_quad_mul_arithGeomGenSeries_iff_orderTwo`,
  `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_arithGeomGenSeries`,
  `Papers.arxiv_1503_05301.arithGeomGenSeries_num_coeff`,
  `Papers.arxiv_1503_05301.IsArithGeomConvRec.quad_mul_arithGeomGenSeries`: formal power-series
  functional equations characterizing the order-two recurrence and `IsArithGeomConvRec`.
* `Papers.arxiv_1503_05301.geomPowerSeries`, `Papers.arxiv_1503_05301.geomPowerSeries_def`,
  `Papers.arxiv_1503_05301.coeff_geomPowerSeries`,
  `Papers.arxiv_1503_05301.constantCoeff_geomPowerSeries`,
  `Papers.arxiv_1503_05301.one_sub_C_mul_X_mul_geomPowerSeries`,
  `Papers.arxiv_1503_05301.geomPowerSeries_mul_one_sub_C_mul_X`: formal geometric series `∑_{m=0}^∞
  c^m t^m` and its multiplicative inverse `1 - C c * X`.
* `Papers.arxiv_1503_05301.genSeries_denom_factor_one_sub`,
  `Papers.arxiv_1503_05301.genSeries_denom_factor_quad`,
  `Papers.arxiv_1503_05301.arithGeomGenSeries_eq_partial_fraction`,
  `Papers.arxiv_1503_05301.IsArithGeomConvRec.arithGeomGenSeries_eq_partial_fraction`,
  `Papers.arxiv_1503_05301.apply_eq_of_arithGeomGenSeries`,
  `Papers.arxiv_1503_05301.apply_eq_binet_via_genSeries`: quadratic denominator factorization,
  formal partial-fraction expansion, and Binet formula via coefficient extraction.
* `Papers.arxiv_1503_05301.genSeries_quad_denom_eq_neg_mul`,
  `Papers.arxiv_1503_05301.genSeries_quad_denom_ne_zero`,
  `Papers.arxiv_1503_05301.genSeries_rat_eq_partial_fraction`,
  `Papers.arxiv_1503_05301.hasSum_arithGeomGenSeries_partial_fraction_real`,
  `Papers.arxiv_1503_05301.hasSum_arithGeomGenSeries_real`,
  `Papers.arxiv_1503_05301.summable_arithGeomGenSeries_real`,
  `Papers.arxiv_1503_05301.tsum_arithGeomGenSeries_eq_real`,
  `Papers.arxiv_1503_05301.summable_arithGeomGenSeries_shift_one_real`,
  `Papers.arxiv_1503_05301.summable_arithGeomGenSeries_shift_two_real`,
  `Papers.arxiv_1503_05301.summable_arithGeomGenSeries_shift_three_real`,
  `Papers.arxiv_1503_05301.tsum_arithGeomGenSeries_shift_eq`,
  `Papers.arxiv_1503_05301.genSeries_line309_eq_neg_line314`,
  `Papers.arxiv_1503_05301.genSeries_line309_vs_line314_swap`: real-analytic convergence, rational
  and partial-fraction `HasSum` identities, convergent shifted `tsum` relation, and line 309 versus
  line 314 comparison.

## Source correspondence

* Section 2, Approach 3 (`arXiv:1503.05301v1`, lines 290–317):
  * Shifted generating function `X(t) = ∑_{n=1}^∞ x_n t^{n-1}` (line 291):
    `Papers.arxiv_1503_05301.arithGeomGenSeries`,
    `Papers.arxiv_1503_05301.coeff_arithGeomGenSeries`,
    `Papers.arxiv_1503_05301.constantCoeff_arithGeomGenSeries`.
  * Eq. (20) and algebraic functional equation for `X(t)` (lines 292–300):
    `Papers.arxiv_1503_05301.genSeries_sub_init_eq_iff_orderTwo`,
    `Papers.arxiv_1503_05301.quad_mul_arithGeomGenSeries_iff_orderTwo`,
    `Papers.arxiv_1503_05301.one_sub_quad_mul_arithGeomGenSeries_iff_orderTwo`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_arithGeomGenSeries`,
    `Papers.arxiv_1503_05301.arithGeomGenSeries_num_coeff`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.quad_mul_arithGeomGenSeries`,
    `Papers.arxiv_1503_05301.tsum_arithGeomGenSeries_shift_eq`.
  * Quadratic denominator factorization, partial-fraction decomposition, and geometric-series
    expansion via Eq. (3) (lines 303–316): `Papers.arxiv_1503_05301.geomPowerSeries`,
    `Papers.arxiv_1503_05301.one_sub_C_mul_X_mul_geomPowerSeries`,
    `Papers.arxiv_1503_05301.genSeries_denom_factor_one_sub`,
    `Papers.arxiv_1503_05301.genSeries_denom_factor_quad`,
    `Papers.arxiv_1503_05301.arithGeomGenSeries_eq_partial_fraction`,
    `Papers.arxiv_1503_05301.genSeries_quad_denom_ne_zero`,
    `Papers.arxiv_1503_05301.genSeries_rat_eq_partial_fraction`,
    `Papers.arxiv_1503_05301.hasSum_arithGeomGenSeries_partial_fraction_real`,
    `Papers.arxiv_1503_05301.hasSum_arithGeomGenSeries_real`.
  * Termwise Binet closed form from `x_1 = a x_0` and `x_2 = B x_0` (lines 315–317):
    `Papers.arxiv_1503_05301.apply_eq_of_arithGeomGenSeries`,
    `Papers.arxiv_1503_05301.apply_eq_binet_via_genSeries`.

## Formalization notes

* In Section 2, Approach 3 (`arXiv:1503.05301v1`, lines 305–309 vs. line 314), the quadratic
  denominator satisfies `Q * t ^ 2 + P * t - 1 = -((1 - μ₂ * t) * (1 - μ₁ * t))`
  (`genSeries_denom_factor_quad`, `genSeries_quad_denom_eq_neg_mul`); omitting the minus sign in
  line 306 leads to the intermediate partial-fraction display on line 309, `(1 / (μ₁ - μ₂)) * ((x_2
  - μ₁ * x_1) / (1 - μ₂ * t) - (x_2 - μ₂ * x_1) / (1 - μ₁ * t))`, which swaps the denominators `1 -
  μ₂ * t` and `1 - μ₁ * t` relative to lines 307 and 314 and equals the negation of the generating
  function (`genSeries_line309_eq_neg_line314`, `genSeries_line309_vs_line314_swap`). Line 314
  restores the exact pairing `(1 / (μ₁ - μ₂)) * ((x_2 - μ₂ * x_1) / (1 - μ₁ * t) - (x_2 - μ₁ * x_1)
  / (1 - μ₂ * t))` (`genSeries_rat_eq_partial_fraction`, `arithGeomGenSeries_eq_partial_fraction`,
  `hasSum_arithGeomGenSeries_partial_fraction_real`).
-/

public section

namespace Papers.arxiv_1503_05301

/-! ### 1. Shifted Formal Generating Series -/

section GenSeriesDef

variable {R : Type*}

/-- The shifted formal generating series `X(t) = ∑_{n=1}^∞ x_n t^{n-1} = ∑_{m=0}^∞ x_{m+1} t^m`
associated with a sequence `x : ℕ → R`. -/
def arithGeomGenSeries (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ x (m + 1)

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomGenSeries`. -/
theorem arithGeomGenSeries_def (x : ℕ → R) :
    arithGeomGenSeries x = PowerSeries.mk fun m ↦ x (m + 1) := by
  rfl

end GenSeriesDef

section GenSeriesSemiring

variable {R : Type*} [Semiring R]

@[simp, grind =]
theorem coeff_arithGeomGenSeries (x : ℕ → R) (m : ℕ) :
    PowerSeries.coeff m (arithGeomGenSeries x) = x (m + 1) :=
  PowerSeries.coeff_mk m _

@[simp, grind =]
theorem constantCoeff_arithGeomGenSeries (x : ℕ → R) :
    PowerSeries.constantCoeff (arithGeomGenSeries x) = x 1 := by
  rfl

/-- Two sequences with the same initial term `x 0 = y 0` and equal shifted formal generating series
`arithGeomGenSeries x = arithGeomGenSeries y` are identical. -/
theorem arithGeomGenSeries_inj {x y : ℕ → R} (h0 : x 0 = y 0)
    (h : arithGeomGenSeries x = arithGeomGenSeries y) :
    x = y := by
  ext n
  cases n with
  | zero => exact h0
  | succ m => simpa only [coeff_arithGeomGenSeries] using congrArg (PowerSeries.coeff m) h

/-- Formal geometric power series `∑_{m=0}^∞ c^m X^m` with ratio `c : R`. -/
def geomPowerSeries (c : R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ c ^ m

/-- Definitional formula for `Papers.arxiv_1503_05301.geomPowerSeries`. -/
theorem geomPowerSeries_def (c : R) :
    geomPowerSeries c = PowerSeries.mk fun m ↦ c ^ m := by
  rfl

@[simp, grind =]
theorem coeff_geomPowerSeries (c : R) (m : ℕ) :
    PowerSeries.coeff m (geomPowerSeries c) = c ^ m :=
  PowerSeries.coeff_mk m _

@[simp, grind =]
theorem constantCoeff_geomPowerSeries (c : R) :
    PowerSeries.constantCoeff (geomPowerSeries c) = 1 :=
  pow_zero c

end GenSeriesSemiring

/-! ### 2. Rational Functional Equation in `PowerSeries R` -/

section RationalFunctionalEq

variable {R : Type*} [CommRing R]

private lemma coeff_quad_mul_arithGeomGenSeries_add_two (P Q : R) (x : ℕ → R) (m : ℕ) :
    PowerSeries.coeff (m + 2)
        ((PowerSeries.C Q * PowerSeries.X ^ 2 + PowerSeries.C P * PowerSeries.X - 1) *
          arithGeomGenSeries x) =
      Q * x (m + 1) + P * x (m + 2) - x (m + 3) := by
  have hexp :
      (PowerSeries.C Q * PowerSeries.X ^ 2 + PowerSeries.C P * PowerSeries.X - 1) *
          arithGeomGenSeries x =
        PowerSeries.C Q * (PowerSeries.X ^ 2 * arithGeomGenSeries x) +
          PowerSeries.C P * (PowerSeries.X * arithGeomGenSeries x) -
          arithGeomGenSeries x := by
    ring
  rw [hexp, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul (arithGeomGenSeries x) 2 m,
    PowerSeries.coeff_succ_X_mul (m + 1) (arithGeomGenSeries x),
    coeff_arithGeomGenSeries, coeff_arithGeomGenSeries, coeff_arithGeomGenSeries]

/-- Shifted formal generating-series identity corresponding to clearing `1 / t` in
`(1 / t) * (X(t) - x 1 - x 2 * t) = P * (X(t) - x 1) + Q * t * X(t)`: this identity holds in
`PowerSeries R` if and only if `x` satisfies `x (n + 1) = P * x n + Q * x (n - 1)` for every
`n ≥ 2`. -/
theorem genSeries_sub_init_eq_iff_orderTwo {P Q : R} {x : ℕ → R} :
    arithGeomGenSeries x - PowerSeries.C (x 1) - PowerSeries.C (x 2) * PowerSeries.X =
      PowerSeries.X *
        (PowerSeries.C P * (arithGeomGenSeries x - PowerSeries.C (x 1)) +
          PowerSeries.C Q * PowerSeries.X * arithGeomGenSeries x) ↔
      ∀ n, 2 ≤ n → x (n + 1) = P * x n + Q * x (n - 1) := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
    have hm := h (m + 2)
    rw [map_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_C, sub_zero,
      PowerSeries.coeff_succ_C, sub_zero, coeff_arithGeomGenSeries,
      PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_succ_C, sub_zero, coeff_arithGeomGenSeries, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_arithGeomGenSeries] at hm
    exact hm
  · intro hrec k
    rcases k with _ | _ | m
    · simp
    · simp
    · have hstep : x (m + 3) = P * x (m + 2) + Q * x (m + 1) :=
        hrec (m + 2) (Nat.le_add_left 2 m)
      rw [map_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_C, sub_zero,
        PowerSeries.coeff_succ_C, sub_zero, coeff_arithGeomGenSeries,
        PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul, map_sub,
        PowerSeries.coeff_succ_C, sub_zero, coeff_arithGeomGenSeries, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_arithGeomGenSeries, hstep]

/-- **Formal rational functional equation for an order-two recurrence.** Over any commutative ring
`R`, `(C Q * X ^ 2 + C P * X - 1) * arithGeomGenSeries x = C (P * x 1 - x 2) * X - C (x 1)` holds in
`PowerSeries R` if and only if `x (n + 1) = P * x n + Q * x (n - 1)` for every `n ≥ 2`. -/
theorem quad_mul_arithGeomGenSeries_iff_orderTwo {P Q : R} {x : ℕ → R} :
    (PowerSeries.C Q * PowerSeries.X ^ 2 + PowerSeries.C P * PowerSeries.X - 1) *
        arithGeomGenSeries x =
      PowerSeries.C (P * x 1 - x 2) * PowerSeries.X - PowerSeries.C (x 1) ↔
      ∀ n, 2 ≤ n → x (n + 1) = P * x n + Q * x (n - 1) := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
    have hm := h (m + 2)
    have hrhs :
        PowerSeries.coeff (m + 2)
          (PowerSeries.C (P * x 1 - x 2) * PowerSeries.X - PowerSeries.C (x 1)) = 0 := by
      rw [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_C,
        PowerSeries.coeff_succ_C, sub_zero]
    rw [coeff_quad_mul_arithGeomGenSeries_add_two, hrhs, sub_eq_zero] at hm
    change x (m + 3) = P * x (m + 2) + Q * x (m + 1)
    rw [← hm, add_comm]
  · intro hrec k
    rcases k with _ | _ | m
    · simp [sq]
    · have hexp :
          (PowerSeries.C Q * PowerSeries.X ^ 2 + PowerSeries.C P * PowerSeries.X - 1) *
              arithGeomGenSeries x =
            PowerSeries.C Q * (PowerSeries.X * (PowerSeries.X * arithGeomGenSeries x)) +
              PowerSeries.C P * (PowerSeries.X * arithGeomGenSeries x) -
              arithGeomGenSeries x := by
        ring
      rw [hexp]
      simp [PowerSeries.X_mul]
    · have hstep : x (m + 3) = P * x (m + 2) + Q * x (m + 1) :=
        hrec (m + 2) (Nat.le_add_left 2 m)
      rw [coeff_quad_mul_arithGeomGenSeries_add_two, map_sub, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_succ_C, PowerSeries.coeff_succ_C, sub_zero, hstep]
      ring

/-- Normalized unit-constant-term form of `quad_mul_arithGeomGenSeries_iff_orderTwo`:
`(1 - C P * X - C Q * X ^ 2) * arithGeomGenSeries x = C (x 1) + C (x 2 - P * x 1) * X` holds in
`PowerSeries R` if and only if `x (n + 1) = P * x n + Q * x (n - 1)` for every `n ≥ 2`. -/
theorem one_sub_quad_mul_arithGeomGenSeries_iff_orderTwo {P Q : R} {x : ℕ → R} :
    (1 - PowerSeries.C P * PowerSeries.X - PowerSeries.C Q * PowerSeries.X ^ 2) *
        arithGeomGenSeries x =
      PowerSeries.C (x 1) + PowerSeries.C (x 2 - P * x 1) * PowerSeries.X ↔
      ∀ n, 2 ≤ n → x (n + 1) = P * x n + Q * x (n - 1) := by
  have hlhs :
      (1 - PowerSeries.C P * PowerSeries.X - PowerSeries.C Q * PowerSeries.X ^ 2) *
          arithGeomGenSeries x =
        -((PowerSeries.C Q * PowerSeries.X ^ 2 + PowerSeries.C P * PowerSeries.X - 1) *
          arithGeomGenSeries x) := by
    ring
  have hrhs :
      PowerSeries.C (x 1) + PowerSeries.C (x 2 - P * x 1) * PowerSeries.X =
        -(PowerSeries.C (P * x 1 - x 2) * PowerSeries.X - PowerSeries.C (x 1)) := by
    rw [map_sub, map_sub]
    ring
  rw [hlhs, hrhs, neg_inj, quad_mul_arithGeomGenSeries_iff_orderTwo]

/-- **Generating-series characterization of `IsArithGeomConvRec`.** Over any commutative ring `R`,
`x` satisfies the full-history arithmetic-geometric convolution recurrence
`IsArithGeomConvRec a d r x` if and only if `x 1 = a * x 0`, `x 2 = arithGeomB a d r * x 0`, and
`arithGeomGenSeries x` satisfies the quadratic functional equation with coefficients
`arithGeomP a r` and `arithGeomQ a d r`. -/
theorem isArithGeomConvRec_iff_arithGeomGenSeries {a d r : R} {x : ℕ → R} :
    IsArithGeomConvRec a d r x ↔
      x 1 = a * x 0 ∧
      x 2 = arithGeomB a d r * x 0 ∧
      (PowerSeries.C (arithGeomQ a d r) * PowerSeries.X ^ 2 +
          PowerSeries.C (arithGeomP a r) * PowerSeries.X - 1) * arithGeomGenSeries x =
        PowerSeries.C (arithGeomP a r * x 1 - x 2) * PowerSeries.X - PowerSeries.C (x 1) := by
  rw [isArithGeomConvRec_iff_orderTwo, quad_mul_arithGeomGenSeries_iff_orderTwo]

/-- Exact simplification `P * (a * x₀) - B * x₀ = (a * r - d * r) * x₀` for the linear numerator
coefficient of the generating series of an arithmetic-geometric convolution recurrence. -/
theorem arithGeomGenSeries_num_coeff (a d r x₀ : R) :
    arithGeomP a r * (a * x₀) - arithGeomB a d r * x₀ = (a * r - d * r) * x₀ := by
  rw [arithGeomP_def, arithGeomB_def]
  ring

/-- Explicit rational functional equation in `PowerSeries R` solely in terms of `x 0` for any
solution `x` of `IsArithGeomConvRec a d r x`. -/
theorem IsArithGeomConvRec.quad_mul_arithGeomGenSeries {a d r : R} {x : ℕ → R}
    (hx : IsArithGeomConvRec a d r x) :
    (PowerSeries.C (arithGeomQ a d r) * PowerSeries.X ^ 2 +
        PowerSeries.C (arithGeomP a r) * PowerSeries.X - 1) * arithGeomGenSeries x =
      PowerSeries.C ((a * r - d * r) * x 0) * PowerSeries.X - PowerSeries.C (a * x 0) := by
  rcases isArithGeomConvRec_iff_arithGeomGenSeries.mp hx with ⟨hx1, hx2, hgen⟩
  rw [hgen, hx1, hx2, arithGeomGenSeries_num_coeff]

end RationalFunctionalEq

/-! ### 3. Formal Geometric Inverse and Partial-Fraction Expansion -/

section GeomPowerSeriesCommRing

variable {R : Type*} [CommRing R]

/-- Left-inverse identity `(1 - C c * X) * geomPowerSeries c = 1` in `PowerSeries R`. -/
theorem one_sub_C_mul_X_mul_geomPowerSeries (c : R) :
    (1 - PowerSeries.C c * PowerSeries.X) * geomPowerSeries c = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_geomPowerSeries, coeff_geomPowerSeries, pow_succ',
      sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]

/-- Right-inverse identity `geomPowerSeries c * (1 - C c * X) = 1` in `PowerSeries R`. -/
theorem geomPowerSeries_mul_one_sub_C_mul_X (c : R) :
    geomPowerSeries c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  rw [mul_comm, one_sub_C_mul_X_mul_geomPowerSeries]

/-- Quadratic denominator factorization
`(1 - C μ₂ * X) * (1 - C μ₁ * X) = 1 - C P * X - C Q * X ^ 2` in `PowerSeries R` whenever
`μ₁ + μ₂ = P` and `μ₁ * μ₂ = -Q`. -/
theorem genSeries_denom_factor_one_sub {P Q μ₁ μ₂ : R}
    (hsum : μ₁ + μ₂ = P) (hmul : μ₁ * μ₂ = -Q) :
    (1 - PowerSeries.C μ₂ * PowerSeries.X) * (1 - PowerSeries.C μ₁ * PowerSeries.X) =
      1 - PowerSeries.C P * PowerSeries.X - PowerSeries.C Q * PowerSeries.X ^ 2 := by
  have hQ : Q = -(μ₁ * μ₂) := by rw [hmul, neg_neg]
  rw [← hsum, hQ, map_add, map_neg, map_mul]
  ring

/-- Negated quadratic denominator factorization
`C Q * X ^ 2 + C P * X - 1 = -((1 - C μ₂ * X) * (1 - C μ₁ * X))` in `PowerSeries R` whenever
`μ₁ + μ₂ = P` and `μ₁ * μ₂ = -Q`. -/
theorem genSeries_denom_factor_quad {P Q μ₁ μ₂ : R}
    (hsum : μ₁ + μ₂ = P) (hmul : μ₁ * μ₂ = -Q) :
    PowerSeries.C Q * PowerSeries.X ^ 2 + PowerSeries.C P * PowerSeries.X - 1 =
      -((1 - PowerSeries.C μ₂ * PowerSeries.X) * (1 - PowerSeries.C μ₁ * PowerSeries.X)) := by
  rw [genSeries_denom_factor_one_sub hsum hmul]
  ring

end GeomPowerSeriesCommRing

section PartialFractionField

variable {K : Type*} [Field K]

/-- **Formal partial-fraction expansion of `arithGeomGenSeries` over a field.** If `μ₁ ≠ μ₂` satisfy
`μ₁ + μ₂ = P` and `μ₁ * μ₂ = -Q`, and `x : ℕ → K` satisfies `x (n + 1) = P * x n + Q * x (n - 1)`
for every `n ≥ 2`, then
`arithGeomGenSeries x = C (1 / (μ₁ - μ₂)) * (C (x 2 - μ₂ * x 1) * geomPowerSeries μ₁ -
C (x 2 - μ₁ * x 1) * geomPowerSeries μ₂)`. -/
theorem arithGeomGenSeries_eq_partial_fraction {P Q μ₁ μ₂ : K} {x : ℕ → K}
    (hdist : μ₁ ≠ μ₂) (hsum : μ₁ + μ₂ = P) (hmul : μ₁ * μ₂ = -Q)
    (hrec : ∀ n, 2 ≤ n → x (n + 1) = P * x n + Q * x (n - 1)) :
    arithGeomGenSeries x =
      PowerSeries.C (1 / (μ₁ - μ₂)) *
        (PowerSeries.C (x 2 - μ₂ * x 1) * geomPowerSeries μ₁ -
          PowerSeries.C (x 2 - μ₁ * x 1) * geomPowerSeries μ₂) := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hdist
  set D₁ : PowerSeries K := 1 - PowerSeries.C μ₁ * PowerSeries.X
  set D₂ : PowerSeries K := 1 - PowerSeries.C μ₂ * PowerSeries.X
  set R : PowerSeries K :=
    PowerSeries.C (1 / (μ₁ - μ₂)) *
      (PowerSeries.C (x 2 - μ₂ * x 1) * geomPowerSeries μ₁ -
        PowerSeries.C (x 2 - μ₁ * x 1) * geomPowerSeries μ₂)
  have hD₁ : D₁ * geomPowerSeries μ₁ = 1 := one_sub_C_mul_X_mul_geomPowerSeries μ₁
  have hD₂ : D₂ * geomPowerSeries μ₂ = 1 := one_sub_C_mul_X_mul_geomPowerSeries μ₂
  have hlhs :
      (D₂ * D₁) * arithGeomGenSeries x =
        PowerSeries.C (x 1) + PowerSeries.C (x 2 - P * x 1) * PowerSeries.X := by
    rw [genSeries_denom_factor_one_sub hsum hmul]
    exact one_sub_quad_mul_arithGeomGenSeries_iff_orderTwo.mpr hrec
  have hc0 : (1 / (μ₁ - μ₂)) * ((x 2 - μ₂ * x 1) - (x 2 - μ₁ * x 1)) = x 1 := by
    field_simp [hsub]
    ring
  have hc1 :
      (1 / (μ₁ - μ₂)) * ((x 2 - μ₁ * x 1) * μ₁ - (x 2 - μ₂ * x 1) * μ₂) = x 2 - P * x 1 := by
    rw [← hsum]
    field_simp [hsub]
    ring
  have hrhs :
      (D₂ * D₁) * R =
        PowerSeries.C (x 1) + PowerSeries.C (x 2 - P * x 1) * PowerSeries.X := by
    calc
      (D₂ * D₁) * R
        = PowerSeries.C (1 / (μ₁ - μ₂)) *
            (PowerSeries.C (x 2 - μ₂ * x 1) * D₂ * (D₁ * geomPowerSeries μ₁) -
              PowerSeries.C (x 2 - μ₁ * x 1) * D₁ * (D₂ * geomPowerSeries μ₂)) := by
          dsimp only [R]
          ring
      _ = PowerSeries.C (1 / (μ₁ - μ₂)) *
            (PowerSeries.C (x 2 - μ₂ * x 1) * (1 - PowerSeries.C μ₂ * PowerSeries.X) -
              PowerSeries.C (x 2 - μ₁ * x 1) * (1 - PowerSeries.C μ₁ * PowerSeries.X)) := by
          rw [hD₁, hD₂, mul_one, mul_one]
      _ = PowerSeries.C ((1 / (μ₁ - μ₂)) * ((x 2 - μ₂ * x 1) - (x 2 - μ₁ * x 1))) +
            PowerSeries.C ((1 / (μ₁ - μ₂)) *
              ((x 2 - μ₁ * x 1) * μ₁ - (x 2 - μ₂ * x 1) * μ₂)) * PowerSeries.X := by
          simp only [map_mul, map_sub]
          ring
      _ = PowerSeries.C (x 1) + PowerSeries.C (x 2 - P * x 1) * PowerSeries.X := by
          rw [hc0, hc1]
  have heq : (D₂ * D₁) * arithGeomGenSeries x = (D₂ * D₁) * R := hlhs.trans hrhs.symm
  calc
    arithGeomGenSeries x
      = (geomPowerSeries μ₁ * D₁) * (geomPowerSeries μ₂ * D₂) * arithGeomGenSeries x := by
        rw [geomPowerSeries_mul_one_sub_C_mul_X, geomPowerSeries_mul_one_sub_C_mul_X, mul_one,
          one_mul]
    _ = (geomPowerSeries μ₁ * geomPowerSeries μ₂) * ((D₂ * D₁) * arithGeomGenSeries x) := by
        ring
    _ = (geomPowerSeries μ₁ * geomPowerSeries μ₂) * ((D₂ * D₁) * R) := by rw [heq]
    _ = (geomPowerSeries μ₁ * D₁) * (geomPowerSeries μ₂ * D₂) * R := by ring
    _ = R := by
        rw [geomPowerSeries_mul_one_sub_C_mul_X, geomPowerSeries_mul_one_sub_C_mul_X, mul_one,
          one_mul]

/-- Partial-fraction expansion of `arithGeomGenSeries x` specialized to any solution `x` of
`IsArithGeomConvRec a d r x` with distinct characteristic roots `μ₁ ≠ μ₂`. -/
theorem IsArithGeomConvRec.arithGeomGenSeries_eq_partial_fraction {a d r μ₁ μ₂ : K} {x : ℕ → K}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r) :
    arithGeomGenSeries x =
      PowerSeries.C (x 0 / (μ₁ - μ₂)) *
        (PowerSeries.C (arithGeomB a d r - a * μ₂) * geomPowerSeries μ₁ -
          PowerSeries.C (arithGeomB a d r - a * μ₁) * geomPowerSeries μ₂) := by
  rcases isArithGeomConvRec_iff_orderTwo.mp hx with ⟨hx1, hx2, hrec⟩
  rw [Papers.arxiv_1503_05301.arithGeomGenSeries_eq_partial_fraction hdist hsum hmul hrec, hx1, hx2]
  have hc : x 0 / (μ₁ - μ₂) = (1 / (μ₁ - μ₂)) * x 0 := by ring
  rw [hc]
  simp only [map_mul, map_sub]
  ring

/-- **Distinct-root closed form via generating-series coefficient extraction.** Extracting the
`(n - 1)`-th coefficient (`n ≥ 1`) of `arithGeomGenSeries_eq_partial_fraction` yields
`x n = ((x 2 - μ₂ * x 1) * μ₁ ^ (n - 1) - (x 2 - μ₁ * x 1) * μ₂ ^ (n - 1)) / (μ₁ - μ₂)`. -/
theorem apply_eq_of_arithGeomGenSeries {P Q μ₁ μ₂ : K} {x : ℕ → K}
    (hdist : μ₁ ≠ μ₂) (hsum : μ₁ + μ₂ = P) (hmul : μ₁ * μ₂ = -Q)
    (hrec : ∀ n, 2 ≤ n → x (n + 1) = P * x n + Q * x (n - 1))
    {n : ℕ} (hn : 1 ≤ n) :
    x n = ((x 2 - μ₂ * x 1) * μ₁ ^ (n - 1) - (x 2 - μ₁ * x 1) * μ₂ ^ (n - 1)) / (μ₁ - μ₂) := by
  have hpf :=
    congrArg (PowerSeries.coeff (n - 1))
      (arithGeomGenSeries_eq_partial_fraction hdist hsum hmul hrec)
  rw [coeff_arithGeomGenSeries, Nat.sub_add_cancel hn, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_geomPowerSeries,
    coeff_geomPowerSeries] at hpf
  rw [hpf]
  ring

/-- **Binet closed form for `IsArithGeomConvRec` via generating functions.** Over any field `K`, if
`x` satisfies `IsArithGeomConvRec a d r x` and `μ₁ ≠ μ₂` satisfy `μ₁ + μ₂ = arithGeomP a r` and
`μ₁ * μ₂ = -arithGeomQ a d r`, then for every `n ≥ 1`,
`x n = (x 0 / (μ₁ - μ₂)) * ((arithGeomB a d r - a * μ₂) * μ₁ ^ (n - 1) -
(arithGeomB a d r - a * μ₁) * μ₂ ^ (n - 1))`. -/
theorem apply_eq_binet_via_genSeries {a d r μ₁ μ₂ : K} {x : ℕ → K}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    {n : ℕ} (hn : 1 ≤ n) :
    x n = (x 0 / (μ₁ - μ₂)) *
      ((arithGeomB a d r - a * μ₂) * μ₁ ^ (n - 1) -
        (arithGeomB a d r - a * μ₁) * μ₂ ^ (n - 1)) := by
  rcases isArithGeomConvRec_iff_orderTwo.mp hx with ⟨hx1, hx2, hrec⟩
  rw [apply_eq_of_arithGeomGenSeries hdist hsum hmul hrec hn, hx1, hx2]
  ring

/-- Scalar partial-fraction identity over any field `K` when `μ₁ ≠ μ₂`, `1 - μ₁ * t ≠ 0`, and
`1 - μ₂ * t ≠ 0`: line 314's partial-fraction sum equals the rational generating function
`((P * x₁ - x₂) * t - x₁) / (Q * t ^ 2 + P * t - 1)`. -/
theorem genSeries_rat_eq_partial_fraction {P Q μ₁ μ₂ t : K} (x₁ x₂ : K)
    (hdist : μ₁ ≠ μ₂) (hsum : μ₁ + μ₂ = P) (hmul : μ₁ * μ₂ = -Q)
    (ht1 : 1 - μ₁ * t ≠ 0) (ht2 : 1 - μ₂ * t ≠ 0) :
    ((P * x₁ - x₂) * t - x₁) / (Q * t ^ 2 + P * t - 1) =
      (1 / (μ₁ - μ₂)) * ((x₂ - μ₂ * x₁) / (1 - μ₁ * t) - (x₂ - μ₁ * x₁) / (1 - μ₂ * t)) := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hdist
  have hQ : Q = -(μ₁ * μ₂) := by rw [hmul, neg_neg]
  have hden : Q * t ^ 2 + P * t - 1 = -((1 - μ₁ * t) * (1 - μ₂ * t)) := by
    rw [← hsum, hQ]
    ring
  have hden_ne : Q * t ^ 2 + P * t - 1 ≠ 0 := by
    rw [hden, neg_ne_zero]
    exact mul_ne_zero ht1 ht2
  rw [hden, ← hsum]
  field_simp [hsub, ht1, ht2, hden_ne]
  ring

/-- General relation between the intermediate partial-fraction display on line 309 (with swapped
denominators `1 - μ₂ * t` and `1 - μ₁ * t`) and line 314: the swapped expression equals the
negation of line 314, and hence equals `-(((P * x₁ - x₂) * t - x₁) / (Q * t ^ 2 + P * t - 1))`. -/
theorem genSeries_line309_eq_neg_line314 {P Q μ₁ μ₂ t : K} (x₁ x₂ : K)
    (hdist : μ₁ ≠ μ₂) (hsum : μ₁ + μ₂ = P) (hmul : μ₁ * μ₂ = -Q)
    (ht1 : 1 - μ₁ * t ≠ 0) (ht2 : 1 - μ₂ * t ≠ 0) :
    (1 / (μ₁ - μ₂)) * ((x₂ - μ₁ * x₁) / (1 - μ₂ * t) - (x₂ - μ₂ * x₁) / (1 - μ₁ * t)) =
      -(((P * x₁ - x₂) * t - x₁) / (Q * t ^ 2 + P * t - 1)) := by
  rw [genSeries_rat_eq_partial_fraction x₁ x₂ hdist hsum hmul ht1 ht2]
  ring

end PartialFractionField

/-! ### 4. Analytic Generating-Function Identities over `ℝ` -/

section AnalyticGenSeriesReal

/-- Factorization
`arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1 = -((1 - μ₁ * t) * (1 - μ₂ * t))` for the
evaluated quadratic denominator when `μ₁ + μ₂ = arithGeomP a r` and `μ₁ * μ₂ = -arithGeomQ a d r`.
-/
theorem genSeries_quad_denom_eq_neg_mul {a d r μ₁ μ₂ : ℝ}
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r) (t : ℝ) :
    arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1 = -((1 - μ₁ * t) * (1 - μ₂ * t)) := by
  have hQ : arithGeomQ a d r = -(μ₁ * μ₂) := by rw [hmul, neg_neg]
  rw [← hsum, hQ]
  ring

private lemma one_sub_ne_zero_of_abs_lt_one {u : ℝ} (hu : |u| < 1) : 1 - u ≠ 0 := by
  have hlt : u < 1 := (abs_lt.mp hu).2
  linarith

/-- Non-vanishing of the quadratic generating-function denominator
`arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1` on the common contraction disk `|μ₁ * t| < 1`,
`|μ₂ * t| < 1`. -/
theorem genSeries_quad_denom_ne_zero {a d r μ₁ μ₂ t : ℝ}
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1 ≠ 0 := by
  rw [genSeries_quad_denom_eq_neg_mul hsum hmul t, neg_ne_zero]
  exact mul_ne_zero (one_sub_ne_zero_of_abs_lt_one ht1) (one_sub_ne_zero_of_abs_lt_one ht2)

/-- **Analytic partial-fraction `HasSum` over `ℝ`.** On the common contraction disk
`|μ₁ * t| < 1`, `|μ₂ * t| < 1`, the power series `∑_{m=0}^∞ x (m + 1) * t ^ m` of any solution `x`
of `IsArithGeomConvRec a d r x` with distinct roots `μ₁ ≠ μ₂` converges to the partial-fraction
closed form `(1 / (μ₁ - μ₂)) * ((x 2 - μ₂ * x 1) / (1 - μ₁ * t) - (x 2 - μ₁ * x 1) / (1 - μ₂ * t))`.
-/
theorem hasSum_arithGeomGenSeries_partial_fraction_real {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    HasSum (fun m : ℕ ↦ x (m + 1) * t ^ m)
      ((1 / (μ₁ - μ₂)) *
        ((x 2 - μ₂ * x 1) / (1 - μ₁ * t) - (x 2 - μ₁ * x 1) / (1 - μ₂ * t))) := by
  have hrec := (isArithGeomConvRec_iff_orderTwo.mp hx).2.2
  have hn1 : ‖μ₁ * t‖ < 1 := by rwa [Real.norm_eq_abs]
  have hn2 : ‖μ₂ * t‖ < 1 := by rwa [Real.norm_eq_abs]
  have hg1 : HasSum (fun m : ℕ ↦ (x 2 - μ₂ * x 1) * (μ₁ * t) ^ m)
      ((x 2 - μ₂ * x 1) / (1 - μ₁ * t)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hn1).mul_left (x 2 - μ₂ * x 1)
  have hg2 : HasSum (fun m : ℕ ↦ (x 2 - μ₁ * x 1) * (μ₂ * t) ^ m)
      ((x 2 - μ₁ * x 1) / (1 - μ₂ * t)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hn2).mul_left (x 2 - μ₁ * x 1)
  refine ((hg1.sub hg2).mul_left (1 / (μ₁ - μ₂))).congr_fun fun m ↦ ?_
  have hm := apply_eq_of_arithGeomGenSeries hdist hsum hmul hrec (Nat.le_add_left 1 m)
  rw [Nat.add_sub_cancel] at hm
  rw [hm, mul_pow, mul_pow]
  ring

/-- **Analytic rational generating-function `HasSum` over `ℝ`.** Under `IsArithGeomConvRec a d r x`,
`μ₁ ≠ μ₂`, `μ₁ + μ₂ = arithGeomP a r`, `μ₁ * μ₂ = -arithGeomQ a d r`, `|μ₁ * t| < 1`, and
`|μ₂ * t| < 1`, the power series `∑_{m=0}^∞ x (m + 1) * t ^ m` converges to
`((arithGeomP a r * x 1 - x 2) * t - x 1) / (arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1)`. -/
theorem hasSum_arithGeomGenSeries_real {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    HasSum (fun m : ℕ ↦ x (m + 1) * t ^ m)
      (((arithGeomP a r * x 1 - x 2) * t - x 1) /
        (arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1)) := by
  rw [genSeries_rat_eq_partial_fraction (x 1) (x 2) hdist hsum hmul
    (one_sub_ne_zero_of_abs_lt_one ht1) (one_sub_ne_zero_of_abs_lt_one ht2)]
  exact hasSum_arithGeomGenSeries_partial_fraction_real hx hdist hsum hmul ht1 ht2

/-- Summability of the generating power series `fun n : ℕ ↦ x (n + 1) * t ^ n` over `ℝ` on the
common contraction disk `|μ₁ * t| < 1`, `|μ₂ * t| < 1`. -/
theorem summable_arithGeomGenSeries_real {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    Summable (fun n : ℕ ↦ x (n + 1) * t ^ n) :=
  (hasSum_arithGeomGenSeries_real hx hdist hsum hmul ht1 ht2).summable

/-- Closed-form `tsum` evaluation of `∑' m : ℕ, x (m + 1) * t ^ m` on the common contraction disk
`|μ₁ * t| < 1`, `|μ₂ * t| < 1`. -/
theorem tsum_arithGeomGenSeries_eq_real {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    (∑' m : ℕ, x (m + 1) * t ^ m) =
      ((arithGeomP a r * x 1 - x 2) * t - x 1) /
        (arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1) :=
  (hasSum_arithGeomGenSeries_real hx hdist hsum hmul ht1 ht2).tsum_eq

/-- Summability of the `t`-multiplied series `fun m : ℕ ↦ x (m + 1) * t ^ (m + 1)` appearing in the
`Q`-term of the shifted generating-function relation on `|μ₁ * t| < 1`, `|μ₂ * t| < 1`. -/
theorem summable_arithGeomGenSeries_shift_one_real {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    Summable (fun m : ℕ ↦ x (m + 1) * t ^ (m + 1)) := by
  have hs := (summable_arithGeomGenSeries_real hx hdist hsum hmul ht1 ht2).mul_left t
  refine hs.congr fun m ↦ ?_
  rw [pow_succ]
  ring

/-- Summability of the once-shifted series `fun m : ℕ ↦ x (m + 2) * t ^ (m + 1)` appearing in the
`P`-term of the shifted generating-function relation on `|μ₁ * t| < 1`, `|μ₂ * t| < 1`. -/
theorem summable_arithGeomGenSeries_shift_two_real {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    Summable (fun m : ℕ ↦ x (m + 2) * t ^ (m + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_arithGeomGenSeries_real hx hdist hsum hmul ht1 ht2)

/-- Summability of the twice-shifted series `fun m : ℕ ↦ x (m + 3) * t ^ (m + 1)` appearing on the
left-hand side of the shifted generating-function relation on `|μ₁ * t| < 1`, `|μ₂ * t| < 1`. -/
theorem summable_arithGeomGenSeries_shift_three_real {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    Summable (fun m : ℕ ↦ x (m + 3) * t ^ (m + 1)) := by
  have hrec := (isArithGeomConvRec_iff_orderTwo.mp hx).2.2
  have hs1 :=
    (summable_arithGeomGenSeries_shift_two_real hx hdist hsum hmul ht1 ht2).mul_left
      (arithGeomP a r)
  have hs2 :=
    (summable_arithGeomGenSeries_shift_one_real hx hdist hsum hmul ht1 ht2).mul_left
      (arithGeomQ a d r)
  refine (hs1.add hs2).congr fun m ↦ ?_
  have hm : x (m + 3) = arithGeomP a r * x (m + 2) + arithGeomQ a d r * x (m + 1) :=
    hrec (m + 2) (Nat.le_add_left 2 m)
  rw [hm]
  ring

/-- **Convergent shifted `tsum` recurrence (Eq. (20)).** On the common contraction disk
`|μ₁ * t| < 1`, `|μ₂ * t| < 1`, all three series `∑_{n=2}^∞ x_{n+1} t^{n-1}`,
`∑_{n=2}^∞ x_n t^{n-1}`, and `∑_{n=2}^∞ x_{n-1} t^{n-1}` (re-indexed by `n = m + 2`) converge and
satisfy
`∑' m, x (m + 3) * t ^ (m + 1) = arithGeomP a r * (∑' m, x (m + 2) * t ^ (m + 1)) +
arithGeomQ a d r * (∑' m, x (m + 1) * t ^ (m + 1))`. -/
theorem tsum_arithGeomGenSeries_shift_eq {a d r μ₁ μ₂ t : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hdist : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (ht1 : |μ₁ * t| < 1) (ht2 : |μ₂ * t| < 1) :
    (∑' m : ℕ, x (m + 3) * t ^ (m + 1)) =
      arithGeomP a r * (∑' m : ℕ, x (m + 2) * t ^ (m + 1)) +
        arithGeomQ a d r * (∑' m : ℕ, x (m + 1) * t ^ (m + 1)) := by
  have hrec := (isArithGeomConvRec_iff_orderTwo.mp hx).2.2
  have hs2 := summable_arithGeomGenSeries_shift_two_real hx hdist hsum hmul ht1 ht2
  have hs1 := summable_arithGeomGenSeries_shift_one_real hx hdist hsum hmul ht1 ht2
  have hterm :
      (fun m : ℕ ↦ x (m + 3) * t ^ (m + 1)) =
        fun m : ℕ ↦
          arithGeomP a r * (x (m + 2) * t ^ (m + 1)) +
            arithGeomQ a d r * (x (m + 1) * t ^ (m + 1)) := by
    ext m
    have hm : x (m + 3) = arithGeomP a r * x (m + 2) + arithGeomQ a d r * x (m + 1) :=
      hrec (m + 2) (Nat.le_add_left 2 m)
    rw [hm]
    ring
  rw [hterm, (hs2.mul_left (arithGeomP a r)).tsum_add (hs1.mul_left (arithGeomQ a d r)),
    tsum_mul_left, tsum_mul_left]

/-- **Concrete benchmark and line 309 vs. line 314 denominator-swap check.** For the Jacobsthal
convolution specialization `a = 0`, `d = 9 / 2`, `r = 1 / 2`, `x₀ = 4 / 9` (`μ₁ = 2`, `μ₂ = -1`) at
`t = 1 / 4` (`|μ₁ * t| = 1 / 2 < 1`, `|μ₂ * t| = 1 / 4 < 1`):
1. `HasSum (fun m ↦ x (m + 1) * (1 / 4) ^ m) (2 / 5)` holds;
2. both the rational generating function and line 314's partial-fraction expression
   `(1 / (μ₁ - μ₂)) * ((x 2 - μ₂ * x 1) / (1 - μ₁ * t) - (x 2 - μ₁ * x 1) / (1 - μ₂ * t))` equal
   `2 / 5`;
3. line 309's swapped-denominator expression
   `(1 / (μ₁ - μ₂)) * ((x 2 - μ₁ * x 1) / (1 - μ₂ * t) - (x 2 - μ₂ * x 1) / (1 - μ₁ * t))`
   evaluates to `-2 / 5 ≠ 2 / 5`. -/
theorem genSeries_line309_vs_line314_swap :
    let a : ℝ := 0
    let d : ℝ := 9 / 2
    let r : ℝ := 1 / 2
    let x := arithGeomConvSeq a d r (4 / 9)
    let μ₁ : ℝ := 2
    let μ₂ : ℝ := -1
    let t : ℝ := 1 / 4
    HasSum (fun m : ℕ ↦ x (m + 1) * t ^ m) (2 / 5) ∧
      ((arithGeomP a r * x 1 - x 2) * t - x 1) /
        (arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1) = 2 / 5 ∧
      (1 / (μ₁ - μ₂)) * ((x 2 - μ₂ * x 1) / (1 - μ₁ * t) - (x 2 - μ₁ * x 1) / (1 - μ₂ * t)) =
        2 / 5 ∧
      (1 / (μ₁ - μ₂)) * ((x 2 - μ₁ * x 1) / (1 - μ₂ * t) - (x 2 - μ₂ * x 1) / (1 - μ₁ * t)) =
        -(2 / 5) ∧
      (1 / (μ₁ - μ₂)) * ((x 2 - μ₁ * x 1) / (1 - μ₂ * t) - (x 2 - μ₂ * x 1) / (1 - μ₁ * t)) ≠
        ((arithGeomP a r * x 1 - x 2) * t - x 1) /
          (arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1) := by
  intro a d r x μ₁ μ₂ t
  have hx : IsArithGeomConvRec a d r x := isArithGeomConvRec_arithGeomConvSeq a d r (4 / 9)
  have hx0 : x 0 = 4 / 9 := arithGeomConvSeq_zero a d r (4 / 9)
  have hx1 : x 1 = 0 := by
    rw [hx.apply_one, hx0]
    norm_num [a]
  have hx2 : x 2 = 1 := by
    rw [hx.apply_two, hx0, arithGeomB_def]
    norm_num [a, d, r]
  have hP : arithGeomP a r = 1 := by
    rw [arithGeomP_def]
    norm_num [a, r]
  have hQ : arithGeomQ a d r = 2 := by
    rw [arithGeomQ_def]
    norm_num [a, d, r]
  have hdist : μ₁ ≠ μ₂ := by norm_num [μ₁, μ₂]
  have hsum : μ₁ + μ₂ = arithGeomP a r := by
    rw [hP]
    norm_num [μ₁, μ₂]
  have hmul : μ₁ * μ₂ = -arithGeomQ a d r := by
    rw [hQ]
    norm_num [μ₁, μ₂]
  have ht1 : |μ₁ * t| < 1 := by norm_num [μ₁, t]
  have ht2 : |μ₂ * t| < 1 := by norm_num [μ₂, t]
  have hrat :
      ((arithGeomP a r * x 1 - x 2) * t - x 1) /
        (arithGeomQ a d r * t ^ 2 + arithGeomP a r * t - 1) = 2 / 5 := by
    rw [hx1, hx2, hP, hQ]
    norm_num [t]
  have h314 :
      (1 / (μ₁ - μ₂)) * ((x 2 - μ₂ * x 1) / (1 - μ₁ * t) - (x 2 - μ₁ * x 1) / (1 - μ₂ * t)) =
        2 / 5 := by
    rw [hx1, hx2]
    norm_num [μ₁, μ₂, t]
  have h309 :
      (1 / (μ₁ - μ₂)) * ((x 2 - μ₁ * x 1) / (1 - μ₂ * t) - (x 2 - μ₂ * x 1) / (1 - μ₁ * t)) =
        -(2 / 5) := by
    rw [hx1, hx2]
    norm_num [μ₁, μ₂, t]
  have hsum_val : HasSum (fun m : ℕ ↦ x (m + 1) * t ^ m) (2 / 5) := by
    rw [← hrat]
    exact hasSum_arithGeomGenSeries_real hx hdist hsum hmul ht1 ht2
  refine ⟨hsum_val, hrat, h314, h309, ?_⟩
  rw [h309, hrat]
  norm_num

end AnalyticGenSeriesReal

end Papers.arxiv_1503_05301

end
