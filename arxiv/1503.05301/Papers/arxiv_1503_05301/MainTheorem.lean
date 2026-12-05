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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_1503_05301.Progressions

/-!
# Main Binet Characterization and Cîrnu Corollaries

This module formalizes the characteristic-root analysis, solution methods, main Binet-type
characterization, and arithmetic and geometric progression corollaries for full-history
arithmetic-geometric convolution recurrences from Section 2.2 of `arXiv:1503.05301v1` (lines 218–374
and 432–456).

Specifically, we formalize:
1. The generalized Binet expression `arithGeomBinet`, its initial evaluations at `n = 1, 2`, its
   homogeneous order-two recurrence step, and the real characteristic roots `arithGeomRootPos` and
   `arithGeomRootNeg` with their Vieta and quadratic identities.
2. **Approach 1 (characteristic polynomial and exponential linear combination)**: the companion
   `LinearRecurrence` structure `arithGeomOrderTwoRec`, its characteristic polynomial `X ^ 2 - C P *
   X - C Q`, the shifted `LinearRecurrence.IsSolution` equivalence
   `isArithGeomConvRec_iff_isSolution_shift`, and the explicit coefficients `arithGeomExpCoeffPos`
   and `arithGeomExpCoeffNeg` summing to `arithGeomBinet`.
3. **Approach 2 (reduction to order one)**: the order-one geometric difference step
   `orderTwo_sub_root_step` (Eq. (17)), its geometric iteration `orderTwo_sub_root_eq_pow`, the
   normalized affine first-order bridge via `IsAffineGeomArithRec`, and the distinct-root closed
   form `orderTwo_closed_form_of_distinct_roots` simplifying to `arithGeomBinet`.
4. **Approach 4 and complete regime characterizations**: the general field equivalence
   `isArithGeomConvRec_field_iff_binet`, the positive-discriminant real Binet characterization
   `isArithGeomConvRec_real_iff_binet` (Theorem 2.1), the nonzero-discriminant complex Binet
   characterization `isArithGeomConvRec_complex_iff_binet` (with radical existence
   `exists_sq_eq_arithGeomDisc_complex`, covering `a ^ 2 + 4 * d * r < 0`), and the repeated-root
   characterization `isArithGeomConvRec_iff_repeated_root` for `arithGeomDisc a d r = 0`.
5. **Cîrnu specializations**: the arithmetic-progression corollary
   `isArithProgConvRec_real_iff_binet` (`r = 1`), the unconditional geometric-progression corollary
   `isGeomProgConvRec_iff_geom` (`d = 0`, over any commutative ring), and the real Binet collapse
   `arithGeomBinet_zero_diff_eq` for `a ≠ 0` across both `0 < a` and `a < 0`.
6. **Concrete counterexamples and regime witnesses**: `printed_cirnu_discriminant_counterexample`
   and `repeated_root_degeneracy_counterexample`.

## Main declarations

* `Papers.arxiv_1503_05301.arithGeomBinet`, `Papers.arxiv_1503_05301.arithGeomBinet_one`,
  `Papers.arxiv_1503_05301.arithGeomBinet_two`,
  `Papers.arxiv_1503_05301.arithGeomBinet_orderTwo_step`: generalized Binet formula and its initial
  and inductive properties over a field.
* `Papers.arxiv_1503_05301.arithGeomRootPos`, `Papers.arxiv_1503_05301.arithGeomRootNeg`,
  `Papers.arxiv_1503_05301.arithGeomRootPos_add_neg`,
  `Papers.arxiv_1503_05301.arithGeomRootPos_sub_neg`,
  `Papers.arxiv_1503_05301.arithGeomRootPos_mul_neg`,
  `Papers.arxiv_1503_05301.arithGeomRootPos_ne_neg`,
  `Papers.arxiv_1503_05301.arithGeomRootPos_lt_pos`, `Papers.arxiv_1503_05301.arithGeomRootPos_sq`,
  `Papers.arxiv_1503_05301.arithGeomRootNeg_sq`: real characteristic roots and quadratic identities.
* `Papers.arxiv_1503_05301.arithGeomOrderTwoRec`,
  `Papers.arxiv_1503_05301.arithGeomOrderTwoRec_charPoly`,
  `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_isSolution_shift`,
  `Papers.arxiv_1503_05301.arithGeomExpCoeffPos`, `Papers.arxiv_1503_05301.arithGeomExpCoeffNeg`,
  `Papers.arxiv_1503_05301.arithGeomExpCoeff_sum_eq_binet`: Approach 1 characteristic polynomial and
  exponential basis representation.
* `Papers.arxiv_1503_05301.orderTwo_sub_root_step`,
  `Papers.arxiv_1503_05301.orderTwo_sub_root_eq_pow`,
  `Papers.arxiv_1503_05301.isAffineGeomArithRec_div_pow`,
  `Papers.arxiv_1503_05301.orderTwo_closed_form_of_distinct_roots`,
  `Papers.arxiv_1503_05301.orderTwo_closed_form_eq_binet`: Approach 2 order-one reduction and affine
  normalization.
* `Papers.arxiv_1503_05301.isArithGeomConvRec_field_iff_binet`,
  `Papers.arxiv_1503_05301.isArithGeomConvRec_real_iff_binet`,
  `Papers.arxiv_1503_05301.exists_sq_eq_arithGeomDisc_complex`,
  `Papers.arxiv_1503_05301.isArithGeomConvRec_complex_iff_binet`,
  `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_repeated_root`: Binet and repeated-root
  characterizations across general fields, `ℝ`, and `ℂ`.
* `Papers.arxiv_1503_05301.isArithProgConvRec_real_iff_binet`,
  `Papers.arxiv_1503_05301.isGeomProgConvRec_iff_geom`,
  `Papers.arxiv_1503_05301.arithGeomBinet_zero_diff_eq`: Cîrnu arithmetic (`r = 1`) and geometric
  (`d = 0`) progression corollaries.
* `Papers.arxiv_1503_05301.printed_cirnu_discriminant_counterexample`,
  `Papers.arxiv_1503_05301.repeated_root_degeneracy_counterexample`: concrete counterexamples
  documenting statement discrepancies.

## Source correspondence

* Section 2.2 (`arXiv:1503.05301v1`, lines 221–374):
  * Theorem 2.1 and Eq. (13) (lines 221–227): `Papers.arxiv_1503_05301.arithGeomBinet`,
    `Papers.arxiv_1503_05301.arithGeomRootPos`, `Papers.arxiv_1503_05301.arithGeomRootNeg`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_field_iff_binet`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_real_iff_binet`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_complex_iff_binet`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_repeated_root`.
  * Approach 1 and Remark 2.2 (lines 248–258): `Papers.arxiv_1503_05301.arithGeomOrderTwoRec`,
    `Papers.arxiv_1503_05301.arithGeomOrderTwoRec_charPoly`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_isSolution_shift`,
    `Papers.arxiv_1503_05301.arithGeomExpCoeffPos`, `Papers.arxiv_1503_05301.arithGeomExpCoeffNeg`,
    `Papers.arxiv_1503_05301.arithGeomExpCoeff_sum_eq_binet`.
  * Approach 2, Eq. (17), Eq. (18), and Eq. (19) (lines 260–288):
    `Papers.arxiv_1503_05301.orderTwo_sub_root_step`,
    `Papers.arxiv_1503_05301.orderTwo_sub_root_eq_pow`,
    `Papers.arxiv_1503_05301.isAffineGeomArithRec_div_pow`,
    `Papers.arxiv_1503_05301.orderTwo_closed_form_of_distinct_roots`,
    `Papers.arxiv_1503_05301.orderTwo_closed_form_eq_binet`.
  * Approach 4 (lines 318–374): `Papers.arxiv_1503_05301.arithGeomBinet_one`,
    `Papers.arxiv_1503_05301.arithGeomBinet_two`, `Papers.arxiv_1503_05301.arithGeomBinet_three`,
    `Papers.arxiv_1503_05301.arithGeomBinet_orderTwo_step`.
* Corollaries (`arXiv:1503.05301v1`, lines 434–455):
  * Arithmetic-progression specialization `r = 1` (lines 434–444):
    `Papers.arxiv_1503_05301.isArithProgConvRec_real_iff_binet`.
  * Geometric-progression specialization `d = 0` (lines 446–455):
    `Papers.arxiv_1503_05301.isGeomProgConvRec_iff_geom`,
    `Papers.arxiv_1503_05301.arithGeomBinet_zero_diff_eq`.

## Formalization notes

* In Theorem 2.1 (`arXiv:1503.05301v1`, line 226), the characteristic roots are printed as `(a + 2 *
  r ± √(a ^ 2 - 4 * r * (r - d - 1))) / 2`, whereas the proof's characteristic equation `μ ^ 2 - P *
  μ - Q = 0` with `P = a + 2 * r` and `Q = -(r ^ 2 + (a - d) * r)` (lines 244, 251) has discriminant
  `P ^ 2 + 4 * Q = a ^ 2 + 4 * d * r`. At `(a, d, r, x₀) = (3, 0, 1 / 2, 1)`, both discriminants are
  positive, `x 3 = 147 / 4`, and the printed roots evaluate Eq. (13) to `75 / 2 ≠ 147 / 4`
  (`Papers.arxiv_1503_05301.printed_cirnu_discriminant_counterexample`).
* In Theorem 2.1 (`arXiv:1503.05301v1`, lines 221–227) and its `r = 1` corollary (lines 434–444),
  the distinct-root real Binet formula requires positive discriminant `0 < a ^ 2 + 4 * d * r`: when
  `a ^ 2 + 4 * d * r = 0`, the roots coincide (`μ₁ = μ₂`) and solutions acquire a linear factor in
  `n` (`Papers.arxiv_1503_05301.isArithGeomConvRec_iff_repeated_root`,
  `Papers.arxiv_1503_05301.repeated_root_degeneracy_counterexample`), while for `a ^ 2 + 4 * d * r <
  0` the Binet formula holds over `ℂ` using complex square roots
  (`Papers.arxiv_1503_05301.isArithGeomConvRec_complex_iff_binet`).
* In the `d = 0` corollary (`arXiv:1503.05301v1`, lines 449–453), the recurrence uses ratio `r` on
  line 449 while the closed form prints `q` on line 453; `isGeomProgConvRec_iff_geom` uses `r`
  consistently.
-/

public section

namespace Papers.arxiv_1503_05301

/-! ### 1. Characteristic Roots and Generalized Binet Expression -/

section BinetField

variable {K : Type*} [Field K]

/-- Generalized Binet expression
`(x₀ / (μ₁ - μ₂)) * ((B - a * μ₂) * μ₁ ^ (n - 1) - (B - a * μ₁) * μ₂ ^ (n - 1))`
with `B = arithGeomB a d r` for the `n`-th term (`n ≥ 1`) of an arithmetic-geometric convolution
recurrence associated with characteristic roots `μ₁` and `μ₂`. -/
def arithGeomBinet (x₀ a d r μ₁ μ₂ : K) (n : ℕ) : K :=
  (x₀ / (μ₁ - μ₂)) *
    ((arithGeomB a d r - a * μ₂) * μ₁ ^ (n - 1) - (arithGeomB a d r - a * μ₁) * μ₂ ^ (n - 1))

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomBinet`. -/
theorem arithGeomBinet_def (x₀ a d r μ₁ μ₂ : K) (n : ℕ) :
    arithGeomBinet x₀ a d r μ₁ μ₂ n =
      (x₀ / (μ₁ - μ₂)) *
        ((arithGeomB a d r - a * μ₂) * μ₁ ^ (n - 1) -
          (arithGeomB a d r - a * μ₁) * μ₂ ^ (n - 1)) := by
  rfl

/-- At `n = 1`, `arithGeomBinet` evaluates to `a * x₀` whenever `μ₁ ≠ μ₂`. -/
@[simp, grind =]
theorem arithGeomBinet_one (x₀ a d r : K) {μ₁ μ₂ : K} (h : μ₁ ≠ μ₂) :
    arithGeomBinet x₀ a d r μ₁ μ₂ 1 = a * x₀ := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h
  rw [arithGeomBinet_def]
  simp only [Nat.sub_self, pow_zero, mul_one]
  field_simp [hsub]
  ring

/-- At `n = 2`, `arithGeomBinet` evaluates to `arithGeomB a d r * x₀` whenever `μ₁ ≠ μ₂`. -/
@[simp, grind =]
theorem arithGeomBinet_two (x₀ a d r : K) {μ₁ μ₂ : K} (h : μ₁ ≠ μ₂) :
    arithGeomBinet x₀ a d r μ₁ μ₂ 2 = arithGeomB a d r * x₀ := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h
  rw [arithGeomBinet_def]
  have h21 : 2 - 1 = 1 := rfl
  rw [h21, pow_one, pow_one]
  field_simp [hsub]
  ring

/-- At `n = 3`, `arithGeomBinet` evaluates to `(B * P + a * Q) * x₀` whenever `μ₁ ≠ μ₂` satisfy
Vieta's relations `μ₁ + μ₂ = P` and `μ₁ * μ₂ = -Q`. -/
theorem arithGeomBinet_three (x₀ a d r : K) {μ₁ μ₂ : K} (h : μ₁ ≠ μ₂)
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r) :
    arithGeomBinet x₀ a d r μ₁ μ₂ 3 =
      (arithGeomB a d r * arithGeomP a r + a * arithGeomQ a d r) * x₀ := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h
  have hQ : arithGeomQ a d r = -(μ₁ * μ₂) := neg_eq_iff_eq_neg.mp hmul.symm
  have h31 : 3 - 1 = 2 := rfl
  rw [arithGeomBinet_def, h31, ← hsum, hQ]
  field_simp [hsub]
  ring

/-- If `μ₁` and `μ₂` satisfy the characteristic quadratic equation `μ ^ 2 = P * μ + Q`, then
`arithGeomBinet x₀ a d r μ₁ μ₂` satisfies the homogeneous order-two recurrence
`u (n + 1) = P * u n + Q * u (n - 1)` for every `n ≥ 2`. -/
theorem arithGeomBinet_orderTwo_step (x₀ a d r : K) {μ₁ μ₂ : K} {n : ℕ}
    (hμ₁ : μ₁ ^ 2 = arithGeomP a r * μ₁ + arithGeomQ a d r)
    (hμ₂ : μ₂ ^ 2 = arithGeomP a r * μ₂ + arithGeomQ a d r) (hn : 2 ≤ n) :
    arithGeomBinet x₀ a d r μ₁ μ₂ (n + 1) =
      arithGeomP a r * arithGeomBinet x₀ a d r μ₁ μ₂ n +
        arithGeomQ a d r * arithGeomBinet x₀ a d r μ₁ μ₂ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  simp only [arithGeomBinet_def, Nat.add_sub_cancel]
  have hpow₁ : μ₁ ^ (m + 2) = arithGeomP a r * μ₁ ^ (m + 1) + arithGeomQ a d r * μ₁ ^ m := by
    calc
      μ₁ ^ (m + 2) = μ₁ ^ m * μ₁ ^ 2 := by ring
      _ = μ₁ ^ m * (arithGeomP a r * μ₁ + arithGeomQ a d r) := by rw [hμ₁]
      _ = arithGeomP a r * μ₁ ^ (m + 1) + arithGeomQ a d r * μ₁ ^ m := by ring
  have hpow₂ : μ₂ ^ (m + 2) = arithGeomP a r * μ₂ ^ (m + 1) + arithGeomQ a d r * μ₂ ^ m := by
    calc
      μ₂ ^ (m + 2) = μ₂ ^ m * μ₂ ^ 2 := by ring
      _ = μ₂ ^ m * (arithGeomP a r * μ₂ + arithGeomQ a d r) := by rw [hμ₂]
      _ = arithGeomP a r * μ₂ ^ (m + 1) + arithGeomQ a d r * μ₂ ^ m := by ring
  have hidx : m + 2 - 1 = m + 1 := rfl
  have hidx' : m + 1 - 1 = m := rfl
  rw [hidx, hidx', hpow₁, hpow₂]
  ring

end BinetField

section RealRoots

/-- Upper real characteristic root `(P + √Δ) / 2` with `P = arithGeomP a r` and
`Δ = arithGeomDisc a d r = a ^ 2 + 4 * d * r`. -/
noncomputable def arithGeomRootPos (a d r : ℝ) : ℝ :=
  (arithGeomP a r + √(arithGeomDisc a d r)) / 2

/-- Lower real characteristic root `(P - √Δ) / 2` with `P = arithGeomP a r` and
`Δ = arithGeomDisc a d r = a ^ 2 + 4 * d * r`. -/
noncomputable def arithGeomRootNeg (a d r : ℝ) : ℝ :=
  (arithGeomP a r - √(arithGeomDisc a d r)) / 2

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomRootPos`. -/
theorem arithGeomRootPos_def (a d r : ℝ) :
    arithGeomRootPos a d r = (arithGeomP a r + √(arithGeomDisc a d r)) / 2 := by
  rfl

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomRootNeg`. -/
theorem arithGeomRootNeg_def (a d r : ℝ) :
    arithGeomRootNeg a d r = (arithGeomP a r - √(arithGeomDisc a d r)) / 2 := by
  rfl

@[simp, grind =]
theorem arithGeomRootPos_add_neg (a d r : ℝ) :
    arithGeomRootPos a d r + arithGeomRootNeg a d r = arithGeomP a r := by
  rw [arithGeomRootPos_def, arithGeomRootNeg_def]
  ring

@[simp, grind =]
theorem arithGeomRootPos_sub_neg (a d r : ℝ) :
    arithGeomRootPos a d r - arithGeomRootNeg a d r = √(arithGeomDisc a d r) := by
  rw [arithGeomRootPos_def, arithGeomRootNeg_def]
  ring

/-- Vieta product identity `μ₁ * μ₂ = -Q` for the real characteristic roots when
`0 ≤ arithGeomDisc a d r`. -/
theorem arithGeomRootPos_mul_neg {a d r : ℝ} (hΔ : 0 ≤ arithGeomDisc a d r) :
    arithGeomRootPos a d r * arithGeomRootNeg a d r = -arithGeomQ a d r := by
  have hsq : √(arithGeomDisc a d r) ^ 2 = arithGeomDisc a d r := Real.sq_sqrt hΔ
  have hdisc := arithGeomP_sq_add_four_mul_arithGeomQ a d r
  have hprod : arithGeomRootPos a d r * arithGeomRootNeg a d r =
      (arithGeomP a r ^ 2 - √(arithGeomDisc a d r) ^ 2) / 4 := by
    rw [arithGeomRootPos_def, arithGeomRootNeg_def]
    ring
  rw [hprod, hsq, ← hdisc]
  ring

/-- When `0 < arithGeomDisc a d r`, the real characteristic roots are strictly ordered:
`arithGeomRootNeg a d r < arithGeomRootPos a d r`. -/
theorem arithGeomRootPos_lt_pos {a d r : ℝ} (hΔ : 0 < arithGeomDisc a d r) :
    arithGeomRootNeg a d r < arithGeomRootPos a d r := by
  have hpos : 0 < √(arithGeomDisc a d r) := Real.sqrt_pos.mpr hΔ
  have hdiff := arithGeomRootPos_sub_neg a d r
  linarith

/-- When `0 < arithGeomDisc a d r`, the real characteristic roots are distinct:
`arithGeomRootPos a d r ≠ arithGeomRootNeg a d r`. -/
theorem arithGeomRootPos_ne_neg {a d r : ℝ} (hΔ : 0 < arithGeomDisc a d r) :
    arithGeomRootPos a d r ≠ arithGeomRootNeg a d r :=
  (arithGeomRootPos_lt_pos hΔ).ne'

/-- When `0 ≤ arithGeomDisc a d r`, `arithGeomRootPos a d r` satisfies the characteristic quadratic
equation `μ ^ 2 = P * μ + Q`. -/
theorem arithGeomRootPos_sq {a d r : ℝ} (hΔ : 0 ≤ arithGeomDisc a d r) :
    arithGeomRootPos a d r ^ 2 =
      arithGeomP a r * arithGeomRootPos a d r + arithGeomQ a d r := by
  have hsum := arithGeomRootPos_add_neg a d r
  have hmul := arithGeomRootPos_mul_neg hΔ
  calc
    arithGeomRootPos a d r ^ 2
      = arithGeomRootPos a d r * (arithGeomRootPos a d r + arithGeomRootNeg a d r) -
          arithGeomRootPos a d r * arithGeomRootNeg a d r := by ring
    _ = arithGeomP a r * arithGeomRootPos a d r + arithGeomQ a d r := by
      rw [hsum, hmul]
      ring

/-- When `0 ≤ arithGeomDisc a d r`, `arithGeomRootNeg a d r` satisfies the characteristic quadratic
equation `μ ^ 2 = P * μ + Q`. -/
theorem arithGeomRootNeg_sq {a d r : ℝ} (hΔ : 0 ≤ arithGeomDisc a d r) :
    arithGeomRootNeg a d r ^ 2 =
      arithGeomP a r * arithGeomRootNeg a d r + arithGeomQ a d r := by
  have hsum := arithGeomRootPos_add_neg a d r
  have hmul := arithGeomRootPos_mul_neg hΔ
  calc
    arithGeomRootNeg a d r ^ 2
      = (arithGeomRootPos a d r + arithGeomRootNeg a d r) * arithGeomRootNeg a d r -
          arithGeomRootPos a d r * arithGeomRootNeg a d r := by ring
    _ = arithGeomP a r * arithGeomRootNeg a d r + arithGeomQ a d r := by
      rw [hsum, hmul]
      ring

end RealRoots

/-! ### 2. Approach 1: Characteristic Polynomial and `LinearRecurrence` Bridge -/

section ApproachOneCommRing

variable {R : Type*} [CommRing R]

/-- Companion second-order `LinearRecurrence R` with coefficients `![Q, P]`, corresponding to the
recurrence `u (m + 2) = Q * u m + P * u (m + 1)`. -/
def arithGeomOrderTwoRec (a d r : R) : LinearRecurrence R :=
  ⟨2, ![arithGeomQ a d r, arithGeomP a r]⟩

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomOrderTwoRec`. -/
theorem arithGeomOrderTwoRec_def (a d r : R) :
    arithGeomOrderTwoRec a d r = ⟨2, ![arithGeomQ a d r, arithGeomP a r]⟩ := by
  rfl

@[simp, grind =]
theorem arithGeomOrderTwoRec_order (a d r : R) :
    (arithGeomOrderTwoRec a d r).order = 2 := by
  rfl

/-- Characteristic polynomial `X ^ 2 - C P * X - C Q` of `arithGeomOrderTwoRec a d r`. -/
theorem arithGeomOrderTwoRec_charPoly (a d r : R) :
    (arithGeomOrderTwoRec a d r).charPoly =
      Polynomial.X ^ 2 - Polynomial.C (arithGeomP a r) * Polynomial.X -
        Polynomial.C (arithGeomQ a d r) := by
  rw [LinearRecurrence.charPoly, arithGeomOrderTwoRec_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
    pow_zero, pow_one, mul_one]
  ring

/-- A geometric sequence `n ↦ q ^ n` is a solution of `arithGeomOrderTwoRec a d r` if and only if
`q ^ 2 = arithGeomP a r * q + arithGeomQ a d r`. -/
theorem arithGeomOrderTwoRec_geom_sol_iff (a d r q : R) :
    (arithGeomOrderTwoRec a d r).IsSolution (fun n ↦ q ^ n) ↔
      q ^ 2 = arithGeomP a r * q + arithGeomQ a d r := by
  rw [LinearRecurrence.geom_sol_iff_root_charPoly, arithGeomOrderTwoRec_charPoly,
    Polynomial.IsRoot.def]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [sub_sub, sub_eq_zero]

/-- Equivalence between the full-history recurrence `IsArithGeomConvRec a d r x` and the shifted
sequence `n ↦ x (n + 1)` solving `arithGeomOrderTwoRec a d r` with initial terms `x 1 = a * x 0` and
`x 2 = arithGeomB a d r * x 0`. -/
theorem isArithGeomConvRec_iff_isSolution_shift {a d r : R} {x : ℕ → R} :
    IsArithGeomConvRec a d r x ↔
      x 1 = a * x 0 ∧
      x 2 = arithGeomB a d r * x 0 ∧
      (arithGeomOrderTwoRec a d r).IsSolution (fun n ↦ x (n + 1)) := by
  rw [isArithGeomConvRec_iff_orderTwo]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hrec m
    rw [arithGeomOrderTwoRec_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.val_zero, Fin.val_one, Nat.add_zero]
    have hstep := hrec (m + 2) (Nat.le_add_left 2 m)
    have hidx : m + 2 - 1 = m + 1 := rfl
    rw [hstep, hidx]
    ring
  · intro hsol n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
    have hm := hsol m
    rw [arithGeomOrderTwoRec_def, Fin.sum_univ_two] at hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.val_zero, Fin.val_one, Nat.add_zero] at hm
    have hidx : m + 2 - 1 = m + 1 := rfl
    rw [hidx, hm]
    ring

end ApproachOneCommRing

section ApproachOneField

variable {K : Type*} [Field K]

/-- First exponential basis coefficient `C₁ = x₀ * (B - a * μ₂) / (μ₁ * (μ₁ - μ₂))` in the
representation `x n = C₁ * μ₁ ^ n + C₂ * μ₂ ^ n` for `n ≥ 1`. -/
def arithGeomExpCoeffPos (x₀ a d r μ₁ μ₂ : K) : K :=
  x₀ * (arithGeomB a d r - a * μ₂) / (μ₁ * (μ₁ - μ₂))

/-- Second exponential basis coefficient `C₂ = -x₀ * (B - a * μ₁) / (μ₂ * (μ₁ - μ₂))` in the
representation `x n = C₁ * μ₁ ^ n + C₂ * μ₂ ^ n` for `n ≥ 1`. -/
def arithGeomExpCoeffNeg (x₀ a d r μ₁ μ₂ : K) : K :=
  -(x₀ * (arithGeomB a d r - a * μ₁) / (μ₂ * (μ₁ - μ₂)))

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomExpCoeffPos`. -/
theorem arithGeomExpCoeffPos_def (x₀ a d r μ₁ μ₂ : K) :
    arithGeomExpCoeffPos x₀ a d r μ₁ μ₂ =
      x₀ * (arithGeomB a d r - a * μ₂) / (μ₁ * (μ₁ - μ₂)) := by
  rfl

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomExpCoeffNeg`. -/
theorem arithGeomExpCoeffNeg_def (x₀ a d r μ₁ μ₂ : K) :
    arithGeomExpCoeffNeg x₀ a d r μ₁ μ₂ =
      -(x₀ * (arithGeomB a d r - a * μ₁) / (μ₂ * (μ₁ - μ₂))) := by
  rfl

/-- For nonzero, distinct roots `μ₁` and `μ₂` and `n ≥ 1`, the exponential linear combination
`C₁ * μ₁ ^ n + C₂ * μ₂ ^ n` equals `arithGeomBinet x₀ a d r μ₁ μ₂ n`. -/
theorem arithGeomExpCoeff_sum_eq_binet (x₀ a d r : K) {μ₁ μ₂ : K} {n : ℕ}
    (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hdistinct : μ₁ ≠ μ₂) (hn : 1 ≤ n) :
    arithGeomExpCoeffPos x₀ a d r μ₁ μ₂ * μ₁ ^ n +
        arithGeomExpCoeffNeg x₀ a d r μ₁ μ₂ * μ₂ ^ n =
      arithGeomBinet x₀ a d r μ₁ μ₂ n := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hdistinct
  have hexp : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow₁ : μ₁ ^ n = μ₁ * μ₁ ^ (n - 1) := by rw [← pow_succ', hexp]
  have hpow₂ : μ₂ ^ n = μ₂ * μ₂ ^ (n - 1) := by rw [← pow_succ', hexp]
  rw [arithGeomExpCoeffPos_def, arithGeomExpCoeffNeg_def, arithGeomBinet_def, hpow₁, hpow₂]
  field_simp [hμ₁, hμ₂, hsub]; ring

end ApproachOneField

/-! ### 3. Approach 2: Reduction to Order One -/

section ApproachTwoCommRing

variable {R : Type*} [CommRing R]

/-- Order-one reduction step for a second-order linear recurrence: if `μ₁ + μ₂ = P` and
`μ₁ * μ₂ = -Q`, then `x (n + 1) = P * x n + Q * x (n - 1)` implies
`x (n + 1) - μ₁ * x n = μ₂ * (x n - μ₁ * x (n - 1))` for every `n ≥ 2`. -/
theorem orderTwo_sub_root_step {a d r μ₁ μ₂ : R} {x : ℕ → R} {n : ℕ}
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (hrec : ∀ n, 2 ≤ n → x (n + 1) = arithGeomP a r * x n + arithGeomQ a d r * x (n - 1))
    (hn : 2 ≤ n) :
    x (n + 1) - μ₁ * x n = μ₂ * (x n - μ₁ * x (n - 1)) := by
  have hQ : arithGeomQ a d r = -(μ₁ * μ₂) := neg_eq_iff_eq_neg.mp hmul.symm
  rw [hrec n hn, ← hsum, hQ]; ring

/-- Geometric iteration of the order-one difference: under `μ₁ + μ₂ = P` and `μ₁ * μ₂ = -Q`,
any solution of `x (n + 1) = P * x n + Q * x (n - 1)` (`n ≥ 2`) satisfies
`x (n + 1) - μ₁ * x n = μ₂ ^ (n - 1) * (x 2 - μ₁ * x 1)` for every `n ≥ 1`. -/
theorem orderTwo_sub_root_eq_pow {a d r μ₁ μ₂ : R} {x : ℕ → R} {n : ℕ}
    (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (hrec : ∀ n, 2 ≤ n → x (n + 1) = arithGeomP a r * x n + arithGeomQ a d r * x (n - 1))
    (hn : 1 ≤ n) :
    x (n + 1) - μ₁ * x n = μ₂ ^ (n - 1) * (x 2 - μ₁ * x 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep := orderTwo_sub_root_step hsum hmul hrec (by omega : 2 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hstep ⊢
    rw [hstep, ih, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]

end ApproachTwoCommRing

section ApproachTwoField

variable {K : Type*} [Field K]

/-- Normalized affine recurrence: when `μ₂ ≠ 0`, `μ₁ + μ₂ = P`, and `μ₁ * μ₂ = -Q`, the sequence
`y m := x (m + 1) / μ₂ ^ (m + 1)` satisfies the first-order affine recurrence
`IsAffineGeomArithRec (x 1 / μ₂) ((x 2 - μ₁ * x 1) / μ₂ ^ 2) (μ₁ / μ₂) y`. -/
theorem isAffineGeomArithRec_div_pow {a d r μ₁ μ₂ : K} {x : ℕ → K}
    (hμ₂ : μ₂ ≠ 0) (hsum : μ₁ + μ₂ = arithGeomP a r) (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (hrec : ∀ n, 2 ≤ n → x (n + 1) = arithGeomP a r * x n + arithGeomQ a d r * x (n - 1)) :
    IsAffineGeomArithRec (x 1 / μ₂) ((x 2 - μ₁ * x 1) / μ₂ ^ 2) (μ₁ / μ₂)
      (fun m ↦ x (m + 1) / μ₂ ^ (m + 1)) := by
  rw [isAffineGeomArithRec_iff]
  refine ⟨by simp, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hpow := orderTwo_sub_root_eq_pow hsum hmul hrec (Nat.le_add_left 1 k)
  rw [Nat.add_sub_cancel] at hpow ⊢
  have hx : x (k + 2) = μ₁ * x (k + 1) + μ₂ ^ k * (x 2 - μ₁ * x 1) :=
    sub_eq_iff_eq_add'.mp hpow
  have hμ₂_pow : μ₂ ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hμ₂
  have hμ₂_pow2 : μ₂ ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hμ₂
  rw [hx]
  field_simp [hμ₂, hμ₂_pow, hμ₂_pow2]
  ring

/-- Closed form of a homogeneous second-order recurrence with distinct roots `μ₁ ≠ μ₂` satisfying
`μ₁ + μ₂ = P` and `μ₁ * μ₂ = -Q`: for all `n ≥ 1`,
`x n = x 1 * μ₁ ^ (n - 1) + ((x 2 - μ₁ * x 1) / (μ₁ - μ₂)) * (μ₁ ^ (n - 1) - μ₂ ^ (n - 1))`. -/
theorem orderTwo_closed_form_of_distinct_roots {a d r μ₁ μ₂ : K} {x : ℕ → K} {n : ℕ}
    (hdistinct : μ₁ ≠ μ₂) (hsum : μ₁ + μ₂ = arithGeomP a r)
    (hmul : μ₁ * μ₂ = -arithGeomQ a d r)
    (hrec : ∀ n, 2 ≤ n → x (n + 1) = arithGeomP a r * x n + arithGeomQ a d r * x (n - 1))
    (hn : 1 ≤ n) :
    x n = x 1 * μ₁ ^ (n - 1) +
      ((x 2 - μ₁ * x 1) / (μ₁ - μ₂)) * (μ₁ ^ (n - 1) - μ₂ ^ (n - 1)) := by
  by_cases hμ₂ : μ₂ = 0
  · subst hμ₂
    have hμ₁ : μ₁ ≠ 0 := hdistinct
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hpow := orderTwo_sub_root_eq_pow hsum hmul hrec hm
      have hx : x (m + 1) = μ₁ * x m + (0 : K) ^ (m - 1) * (x 2 - μ₁ * x 1) :=
        sub_eq_iff_eq_add'.mp hpow
      rw [Nat.add_sub_cancel, hx, ih]
      rcases eq_or_lt_of_le hm with rfl | hm_gt
      · simp only [Nat.sub_self, pow_zero, pow_one, sub_zero, one_mul]
        field_simp [hμ₁]; ring
      · have hm1 : m - 1 ≠ 0 := by omega
        have hm0 : m ≠ 0 := by omega
        have hexp : μ₁ ^ m = μ₁ * μ₁ ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
        rw [zero_pow hm1, zero_pow hm0, hexp]
        field_simp [hμ₁]; ring
  · have haff := isAffineGeomArithRec_div_pow hμ₂ hsum hmul hrec
    have hρ : μ₁ / μ₂ ≠ 1 := fun h1 ↦ hdistinct ((div_eq_one_iff_eq hμ₂).mp h1)
    have hclosed := (isAffineGeomArithRec_iff_closed hρ).mp haff (n - 1)
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn_eq, div_pow μ₁ μ₂ (n - 1)] at hclosed
    have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hdistinct
    have h1sub : 1 - μ₁ / μ₂ ≠ 0 := sub_ne_zero.mpr hρ.symm
    have hμ₂_n : μ₂ ^ n ≠ 0 := pow_ne_zero n hμ₂
    have hμ₂_n1 : μ₂ ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hμ₂
    have hx_eq := (div_eq_iff hμ₂_n).mp hclosed
    have hμ₂_split : μ₂ ^ n = μ₂ * μ₂ ^ (n - 1) := by rw [← pow_succ', hn_eq]
    rw [hx_eq, hμ₂_split]
    field_simp [hμ₂, hμ₂_n1, hsub, h1sub]
    ring

/-- Under the initial conditions `x 1 = a * x 0` and `x 2 = arithGeomB a d r * x 0` with distinct
roots `μ₁ ≠ μ₂`, the Approach 2 closed form simplifies to `arithGeomBinet (x 0) a d r μ₁ μ₂ n`. -/
theorem orderTwo_closed_form_eq_binet {a d r μ₁ μ₂ : K} {x : ℕ → K}
    (hdistinct : μ₁ ≠ μ₂) (hx1 : x 1 = a * x 0) (hx2 : x 2 = arithGeomB a d r * x 0) (n : ℕ) :
    x 1 * μ₁ ^ (n - 1) +
        ((x 2 - μ₁ * x 1) / (μ₁ - μ₂)) * (μ₁ ^ (n - 1) - μ₂ ^ (n - 1)) =
      arithGeomBinet (x 0) a d r μ₁ μ₂ n := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hdistinct
  rw [hx1, hx2, arithGeomBinet_def]
  field_simp [hsub]
  ring

end ApproachTwoField

/-! ### 4. Main Binet and Repeated-Root Characterizations -/

section MainTheoremField

variable {K : Type*} [Field K]

/-- **General field Binet characterization.** If `μ₁ ≠ μ₂` satisfy `μ₁ + μ₂ = arithGeomP a r` and
`μ₁ * μ₂ = -arithGeomQ a d r`, then `x : ℕ → K` satisfies the full-history arithmetic-geometric
convolution recurrence `IsArithGeomConvRec a d r x` if and only if
`x n = arithGeomBinet (x 0) a d r μ₁ μ₂ n` for every `n ≥ 1`. -/
theorem isArithGeomConvRec_field_iff_binet {a d r μ₁ μ₂ : K} {x : ℕ → K}
    (hdistinct : μ₁ ≠ μ₂) (hsum : μ₁ + μ₂ = arithGeomP a r)
    (hmul : μ₁ * μ₂ = -arithGeomQ a d r) :
    IsArithGeomConvRec a d r x ↔
      ∀ n, 1 ≤ n → x n = arithGeomBinet (x 0) a d r μ₁ μ₂ n := by
  rw [isArithGeomConvRec_iff_orderTwo]
  constructor
  · rintro ⟨hx1, hx2, hrec⟩ n hn
    rw [orderTwo_closed_form_of_distinct_roots hdistinct hsum hmul hrec hn,
      orderTwo_closed_form_eq_binet hdistinct hx1 hx2 n]
  · intro hbinet
    have hμ₁_sq : μ₁ ^ 2 = arithGeomP a r * μ₁ + arithGeomQ a d r := by
      calc
        μ₁ ^ 2 = μ₁ * (μ₁ + μ₂) - μ₁ * μ₂ := by ring
        _ = arithGeomP a r * μ₁ + arithGeomQ a d r := by rw [hsum, hmul]; ring
    have hμ₂_sq : μ₂ ^ 2 = arithGeomP a r * μ₂ + arithGeomQ a d r := by
      calc
        μ₂ ^ 2 = (μ₁ + μ₂) * μ₂ - μ₁ * μ₂ := by ring
        _ = arithGeomP a r * μ₂ + arithGeomQ a d r := by rw [hsum, hmul]; ring
    refine ⟨?_, ?_, fun n hn ↦ ?_⟩
    · rw [hbinet 1 le_rfl, arithGeomBinet_one _ _ _ _ hdistinct]
    · rw [hbinet 2 (by decide), arithGeomBinet_two _ _ _ _ hdistinct]
    · rw [hbinet (n + 1) (by omega), hbinet n (by omega), hbinet (n - 1) (by omega)]
      exact arithGeomBinet_orderTwo_step (x 0) a d r hμ₁_sq hμ₂_sq hn

/-- Over any field of characteristic different from `2`, if `s ^ 2 = arithGeomDisc a d r` and
`arithGeomDisc a d r ≠ 0`, then `IsArithGeomConvRec a d r x` is equivalent to the Binet formula
with roots `(P + s) / 2` and `(P - s) / 2`. -/
theorem isArithGeomConvRec_iff_binet_of_sq_eq_disc {a d r s : K} {x : ℕ → K}
    (h2 : (2 : K) ≠ 0) (hΔ : arithGeomDisc a d r ≠ 0) (hs : s ^ 2 = arithGeomDisc a d r) :
    IsArithGeomConvRec a d r x ↔
      ∀ n, 1 ≤ n →
        x n = arithGeomBinet (x 0) a d r
          ((arithGeomP a r + s) / 2) ((arithGeomP a r - s) / 2) n := by
  have hs_ne : s ≠ 0 := by
    rintro rfl; rw [zero_pow (by decide : 2 ≠ 0)] at hs; exact hΔ hs.symm
  have hdistinct : (arithGeomP a r + s) / 2 ≠ (arithGeomP a r - s) / 2 := by
    intro heq
    apply hs_ne
    have hdiff : (arithGeomP a r + s) / 2 - (arithGeomP a r - s) / 2 = 0 := sub_eq_zero.mpr heq
    have hcalc : (arithGeomP a r + s) / 2 - (arithGeomP a r - s) / 2 = s := by
      field_simp [h2]; ring
    exact hcalc.symm.trans hdiff
  have hsum : (arithGeomP a r + s) / 2 + (arithGeomP a r - s) / 2 = arithGeomP a r := by
    field_simp [h2]; ring
  have hmul : (arithGeomP a r + s) / 2 * ((arithGeomP a r - s) / 2) = -arithGeomQ a d r := by
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hdisc := arithGeomP_sq_add_four_mul_arithGeomQ a d r
    apply mul_left_cancel₀ h4
    have hprod : 4 * ((arithGeomP a r + s) / 2 * ((arithGeomP a r - s) / 2)) =
        arithGeomP a r ^ 2 - s ^ 2 := by field_simp [h2]; ring
    rw [hprod, hs, ← hdisc]; ring
  exact isArithGeomConvRec_field_iff_binet hdistinct hsum hmul

/-- **Repeated-root characterization (`arithGeomDisc a d r = 0`).** Over a field of characteristic
different from `2`, when `arithGeomDisc a d r = 0`, the characteristic polynomial has a double root
`μ = arithGeomP a r / 2`, and `IsArithGeomConvRec a d r x` holds if and only if `x 1 = a * x 0` and
`x n = x 0 * (a * μ ^ (n - 1) + (B - a * μ) * (n - 1) * μ ^ (n - 2))` for every `n ≥ 2`. -/
theorem isArithGeomConvRec_iff_repeated_root {a d r : K} {x : ℕ → K}
    (h2 : (2 : K) ≠ 0) (hΔ : arithGeomDisc a d r = 0) :
    let μ := arithGeomP a r / 2
    IsArithGeomConvRec a d r x ↔
      x 1 = a * x 0 ∧
      ∀ n, 2 ≤ n →
        x n = x 0 * (a * μ ^ (n - 1) +
          (arithGeomB a d r - a * μ) * ((n : K) - 1) * μ ^ (n - 2)) := by
  intro μ
  have hsum : μ + μ = arithGeomP a r := by
    change arithGeomP a r / 2 + arithGeomP a r / 2 = arithGeomP a r
    field_simp [h2]; ring
  have hmul : μ * μ = -arithGeomQ a d r := by
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hdisc := arithGeomP_sq_add_four_mul_arithGeomQ a d r
    rw [hΔ] at hdisc
    have hP2 : arithGeomP a r ^ 2 = -(4 * arithGeomQ a d r) := add_eq_zero_iff_eq_neg.mp hdisc
    apply mul_left_cancel₀ h4
    have hprod : 4 * (μ * μ) = arithGeomP a r ^ 2 := by
      change 4 * ((arithGeomP a r / 2) * (arithGeomP a r / 2)) = arithGeomP a r ^ 2
      field_simp [h2]; ring
    rw [hprod, hP2]; ring
  have hforward : ∀ y : ℕ → K, IsArithGeomConvRec a d r y →
      y 1 = a * y 0 ∧
      ∀ n, 2 ≤ n →
        y n = y 0 * (a * μ ^ (n - 1) +
          (arithGeomB a d r - a * μ) * ((n : K) - 1) * μ ^ (n - 2)) := by
    intro y hy
    obtain ⟨hy1, hy2, hrec⟩ := isArithGeomConvRec_iff_orderTwo.mp hy
    refine ⟨hy1, fun n hn ↦ ?_⟩
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hy2]
      have h21 : 2 - 1 = 1 := rfl
      rw [h21, Nat.sub_self, pow_one, pow_zero, Nat.cast_ofNat]
      ring
    | succ m hm ih =>
      have hpow := orderTwo_sub_root_eq_pow hsum hmul hrec (by omega : 1 ≤ m)
      have hstep : y (m + 1) = μ * y m + μ ^ (m - 1) * (y 2 - μ * y 1) :=
        sub_eq_iff_eq_add'.mp hpow
      have hm1 : μ * μ ^ (m - 1) = μ ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hm2 : μ * μ ^ (m - 2) = μ ^ (m - 1) := by
        have hexp : m - 2 + 1 = m - 1 := by omega
        rw [← pow_succ', hexp]
      have hidx : m + 1 - 2 = m - 1 := by omega
      rw [hstep, ih, hy1, hy2, Nat.add_sub_cancel, hidx]
      push_cast
      calc
        μ * (y 0 * (a * μ ^ (m - 1) +
              (arithGeomB a d r - a * μ) * ((m : K) - 1) * μ ^ (m - 2))) +
            μ ^ (m - 1) * (arithGeomB a d r * y 0 - μ * (a * y 0))
          = y 0 * (a * (μ * μ ^ (m - 1)) +
              (arithGeomB a d r - a * μ) * ((m : K) - 1) * (μ * μ ^ (m - 2)) +
              (arithGeomB a d r - a * μ) * μ ^ (m - 1)) := by ring
        _ = y 0 * (a * μ ^ m +
              (arithGeomB a d r - a * μ) * ((m : K) + 1 - 1) * μ ^ (m - 1)) := by
          rw [hm1, hm2]
          ring
  constructor
  · exact hforward x
  · rintro ⟨hx1, hx_ge2⟩
    rw [isArithGeomConvRec_iff_eq_arithGeomConvSeq]
    set y := arithGeomConvSeq a d r (x 0)
    have hy : IsArithGeomConvRec a d r y := isArithGeomConvRec_arithGeomConvSeq a d r (x 0)
    have hy0 : y 0 = x 0 := arithGeomConvSeq_zero a d r (x 0)
    obtain ⟨hy1, hy_ge2⟩ := hforward y hy
    ext n
    rcases n with _ | _ | m
    · exact hy0.symm
    · rw [hx1, hy1, hy0]
    · rw [hx_ge2 (m + 2) (Nat.le_add_left 2 m), hy_ge2 (m + 2) (Nat.le_add_left 2 m), hy0]

end MainTheoremField

section MainTheoremRealComplex

/-- **Real Binet characterization (positive discriminant).** When `0 < arithGeomDisc a d r`, a
real sequence `x : ℕ → ℝ` satisfies `IsArithGeomConvRec a d r x` if and only if it is given for
all `n ≥ 1` by the Binet formula with real roots `arithGeomRootPos a d r` and
`arithGeomRootNeg a d r`. -/
theorem isArithGeomConvRec_real_iff_binet {a d r : ℝ} {x : ℕ → ℝ}
    (hΔ : 0 < arithGeomDisc a d r) :
    IsArithGeomConvRec a d r x ↔
      ∀ n, 1 ≤ n →
        x n = arithGeomBinet (x 0) a d r (arithGeomRootPos a d r) (arithGeomRootNeg a d r) n :=
  isArithGeomConvRec_field_iff_binet
    (arithGeomRootPos_ne_neg hΔ)
    (arithGeomRootPos_add_neg a d r)
    (arithGeomRootPos_mul_neg hΔ.le)

private lemma exists_sq_eq_complex (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  let a : ℝ := z.re
  let b : ℝ := z.im
  let m : ℝ := √(a ^ 2 + b ^ 2)
  have hm_sq : m ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have habs_a : |a| ≤ m := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  obtain ⟨ha_lo, ha_hi⟩ := abs_le.mp habs_a
  have hpos_u : 0 ≤ (m + a) / 2 := by linarith
  have hpos_v : 0 ≤ (m - a) / 2 := by linarith
  let u : ℝ := √((m + a) / 2)
  let v₀ : ℝ := √((m - a) / 2)
  let v : ℝ := if 0 ≤ b then v₀ else -v₀
  have hu_sq : u ^ 2 = (m + a) / 2 := Real.sq_sqrt hpos_u
  have hv₀_sq : v₀ ^ 2 = (m - a) / 2 := Real.sq_sqrt hpos_v
  have hv_sq : v ^ 2 = (m - a) / 2 := by
    dsimp only [v]
    split_ifs
    · exact hv₀_sq
    · rw [neg_sq]
      exact hv₀_sq
  have huv₀ : u * v₀ = |b / 2| := by
    have hprod : (m + a) / 2 * ((m - a) / 2) = (b / 2) ^ 2 := by linarith
    calc
      u * v₀ = √((m + a) / 2 * ((m - a) / 2)) := (Real.sqrt_mul hpos_u _).symm
      _ = √((b / 2) ^ 2) := by rw [hprod]
      _ = |b / 2| := Real.sqrt_sq_eq_abs (b / 2)
  have h2uv : 2 * u * v = b := by
    dsimp only [v]
    split_ifs with hb
    · have habs : |b / 2| = b / 2 := abs_of_nonneg (by linarith)
      linarith
    · have habs : |b / 2| = -(b / 2) := abs_of_nonpos (by linarith)
      linarith
  refine ⟨⟨u, v⟩, ?_⟩
  apply Complex.ext
  · rw [sq]
    simp only [Complex.mul_re]
    linarith [sq u, sq v]
  · rw [sq]
    simp only [Complex.mul_im]
    linarith

/-- Every complex choice of parameters `(a, d, r)` admits a complex square root `s` of the
discriminant `arithGeomDisc a d r`. -/
theorem exists_sq_eq_arithGeomDisc_complex (a d r : ℂ) :
    ∃ s : ℂ, s ^ 2 = arithGeomDisc a d r :=
  exists_sq_eq_complex (arithGeomDisc a d r)

/-- **Complex Binet characterization (arbitrary nonzero discriminant, including negative real
discriminants).** For `a d r s : ℂ` with `arithGeomDisc a d r ≠ 0` and
`s ^ 2 = arithGeomDisc a d r`, a sequence `x : ℕ → ℂ` satisfies `IsArithGeomConvRec a d r x` if and
only if it is given by `arithGeomBinet` with roots `(P + s) / 2` and `(P - s) / 2`. -/
theorem isArithGeomConvRec_complex_iff_binet {a d r s : ℂ} {x : ℕ → ℂ}
    (hΔ : arithGeomDisc a d r ≠ 0) (hs : s ^ 2 = arithGeomDisc a d r) :
    IsArithGeomConvRec a d r x ↔
      ∀ n, 1 ≤ n →
        x n = arithGeomBinet (x 0) a d r
          ((arithGeomP a r + s) / 2) ((arithGeomP a r - s) / 2) n :=
  isArithGeomConvRec_iff_binet_of_sq_eq_disc two_ne_zero hΔ hs

end MainTheoremRealComplex

/-! ### 5. Cîrnu Corollaries: Arithmetic (`r = 1`) and Geometric (`d = 0`) Progressions -/

section CirnuCorollaries

/-- **Cîrnu arithmetic-progression specialization (`r = 1`).** For `a d : ℝ` with
`0 < a ^ 2 + 4 * d`, a sequence `x : ℕ → ℝ` satisfies the arithmetic-progression convolution
recurrence `IsArithGeomConvRec a d 1 x` if and only if for all `n ≥ 1`, `x n` is given by the Binet
formula with roots `(a + 2 ± √(a ^ 2 + 4 * d)) / 2`. -/
theorem isArithProgConvRec_real_iff_binet {a d : ℝ} {x : ℕ → ℝ} (hΔ : 0 < a ^ 2 + 4 * d) :
    IsArithGeomConvRec a d 1 x ↔
      ∀ n, 1 ≤ n →
        x n = arithGeomBinet (x 0) a d 1
          ((a + 2 + √(a ^ 2 + 4 * d)) / 2) ((a + 2 - √(a ^ 2 + 4 * d)) / 2) n := by
  have hdisc : 0 < arithGeomDisc a d 1 := by rwa [arithGeomDisc_one_ratio]
  have hpos : arithGeomRootPos a d 1 = (a + 2 + √(a ^ 2 + 4 * d)) / 2 := by
    rw [arithGeomRootPos_def, arithGeomP_one_right, arithGeomDisc_one_ratio]
  have hneg : arithGeomRootNeg a d 1 = (a + 2 - √(a ^ 2 + 4 * d)) / 2 := by
    rw [arithGeomRootNeg_def, arithGeomP_one_right, arithGeomDisc_one_ratio]
  rw [← hpos, ← hneg]
  exact isArithGeomConvRec_real_iff_binet hdisc

/-- **Cîrnu geometric-progression specialization (`d = 0`) over any commutative ring.** For any
commutative ring `R`, any `a r : R`, and any sequence `x : ℕ → R`, `IsArithGeomConvRec a 0 r x`
holds if and only if `x n = a * x 0 * (a + r) ^ (n - 1)` for every `n ≥ 1`. -/
theorem isGeomProgConvRec_iff_geom {R : Type*} [CommRing R] {a r : R} {x : ℕ → R} :
    IsArithGeomConvRec a 0 r x ↔
      ∀ n, 1 ≤ n → x n = a * x 0 * (a + r) ^ (n - 1) := by
  rw [isArithGeomConvRec_iff_orderTwo]
  constructor
  · rintro ⟨hx1, hx2, hrec⟩ n hn
    have hsum : (a + r) + r = arithGeomP a r := by rw [arithGeomP_def]; ring
    have hmul : (a + r) * r = -arithGeomQ a 0 r := by rw [arithGeomQ_zero_diff]; ring
    have hx2_sub : x 2 - (a + r) * x 1 = 0 := by rw [hx1, hx2, arithGeomB_zero_diff]; ring
    induction n, hn using Nat.le_induction with
    | base => simp [hx1]
    | succ m hm ih =>
      have hpow := orderTwo_sub_root_eq_pow hsum hmul hrec hm
      rw [hx2_sub, mul_zero, sub_eq_zero] at hpow
      have hexp : (a + r) ^ m = (a + r) * (a + r) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [Nat.add_sub_cancel, hpow, ih, hexp]
      ring
  · intro hgeom
    refine ⟨?_, ?_, fun n hn ↦ ?_⟩
    · simpa using hgeom 1 le_rfl
    · have h21 : 2 - 1 = 1 := rfl
      rw [hgeom 2 (by decide), arithGeomB_zero_diff, h21, pow_one]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
      have hidx1 : m + 1 - 1 = m := rfl
      have hidx2 : m + 2 - 1 = m + 1 := rfl
      have hidx3 : m + 3 - 1 = m + 2 := rfl
      rw [hgeom (m + 3) (by omega), hidx3, hgeom (m + 2) (by omega), hidx2,
        hgeom (m + 1) (by omega), hidx1, arithGeomP_def, arithGeomQ_zero_diff]
      ring

/-- When `d = 0` and `0 ≤ a`, the real roots are `arithGeomRootPos a 0 r = a + r` and
`arithGeomRootNeg a 0 r = r`. -/
theorem arithGeomRootPos_zero_diff_of_nonneg {a r : ℝ} (ha : 0 ≤ a) :
    arithGeomRootPos a 0 r = a + r ∧ arithGeomRootNeg a 0 r = r := by
  rw [arithGeomRootPos_def, arithGeomRootNeg_def, arithGeomP_def, arithGeomDisc_zero_diff,
    Real.sqrt_sq ha]
  constructor <;> ring

/-- When `d = 0` and `a ≤ 0`, `√(a ^ 2) = -a` swaps the two roots:
`arithGeomRootPos a 0 r = r` and `arithGeomRootNeg a 0 r = a + r`. -/
theorem arithGeomRootPos_zero_diff_of_nonpos {a r : ℝ} (ha : a ≤ 0) :
    arithGeomRootPos a 0 r = r ∧ arithGeomRootNeg a 0 r = a + r := by
  rw [arithGeomRootPos_def, arithGeomRootNeg_def, arithGeomP_def, arithGeomDisc_zero_diff,
    Real.sqrt_sq_eq_abs, abs_of_nonpos ha]
  constructor <;> ring

/-- Over `ℝ`, whenever `a ≠ 0` (whether `0 < a` or `a < 0`) and `1 ≤ n`, the real Binet formula at
`d = 0` collapses to the geometric closed form `a * x₀ * (a + r) ^ (n - 1)`. -/
theorem arithGeomBinet_zero_diff_eq (x₀ r : ℝ) {a : ℝ} {n : ℕ} (ha : a ≠ 0) (hn : 1 ≤ n) :
    arithGeomBinet x₀ a 0 r (arithGeomRootPos a 0 r) (arithGeomRootNeg a 0 r) n =
      a * x₀ * (a + r) ^ (n - 1) := by
  let x := arithGeomConvSeq a 0 r x₀
  have hx : IsArithGeomConvRec a 0 r x := isArithGeomConvRec_arithGeomConvSeq a 0 r x₀
  have hx0 : x 0 = x₀ := arithGeomConvSeq_zero a 0 r x₀
  have hΔ : 0 < arithGeomDisc a 0 r := by rw [arithGeomDisc_zero_diff]; exact sq_pos_of_ne_zero ha
  have hbinet := (isArithGeomConvRec_real_iff_binet hΔ).mp hx n hn
  have hgeom := isGeomProgConvRec_iff_geom.mp hx n hn
  rw [hx0] at hbinet hgeom
  exact hbinet.symm.trans hgeom

end CirnuCorollaries

/-! ### 6. Discrepancy Counterexamples and Non-Vacuity Benchmarks -/

section Counterexamples

/-- Concrete counterexample to the radical `a ^ 2 - 4 * r * (r - d - 1)` printed in the statement of
the main Binet theorem (`arXiv:1503.05301v1`, line 226): on the canonical sequence
`x := arithGeomConvSeq 3 0 (1 / 2) 1`, both the true discriminant `a ^ 2 + 4 * d * r = 9` and the
printed expression `a ^ 2 - 4 * r * (r - d - 1) = 10` are strictly positive, `x 3 = 147 / 4`, yet
evaluating `arithGeomBinet` at the printed roots `μ₁, μ₂ = (4 ± √10) / 2` yields `75 / 2 ≠ x 3`. -/
theorem printed_cirnu_discriminant_counterexample :
    let x := arithGeomConvSeq (3 : ℝ) 0 (1 / 2) 1
    let μ₁ := (3 + 2 * (1 / 2 : ℝ) + √((3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1))) / 2
    let μ₂ := (3 + 2 * (1 / 2 : ℝ) - √((3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1))) / 2
    IsArithGeomConvRec 3 0 (1 / 2) x ∧
      x 0 = 1 ∧
      0 < (3 : ℝ) ^ 2 + 4 * 0 * (1 / 2) ∧
      0 < (3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1) ∧
      x 3 = 147 / 4 ∧
      μ₁ ≠ μ₂ ∧
      arithGeomBinet (x 0) 3 0 (1 / 2) μ₁ μ₂ 3 = 75 / 2 ∧
      arithGeomBinet (x 0) 3 0 (1 / 2) μ₁ μ₂ 3 ≠ x 3 := by
  intro x μ₁ μ₂
  have hx : IsArithGeomConvRec (3 : ℝ) 0 (1 / 2) x :=
    isArithGeomConvRec_arithGeomConvSeq 3 0 (1 / 2) 1
  have hx0 : x 0 = 1 := arithGeomConvSeq_zero 3 0 (1 / 2) 1
  have hx3 : x 3 = 147 / 4 := by
    rw [isGeomProgConvRec_iff_geom.mp hx 3 (by decide), hx0]; norm_num
  have hrad_eq : (3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1) = 10 := by norm_num
  have hsqrt_pos : 0 < √((3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1)) := by
    rw [hrad_eq]; positivity
  have hμ_diff : μ₁ - μ₂ = √((3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1)) := by
    dsimp only [μ₁, μ₂]; ring
  have hμ_ne : μ₁ ≠ μ₂ := fun heq ↦ by linarith [sub_eq_zero.mpr heq]
  have hμ_sum : μ₁ + μ₂ = 4 := by dsimp only [μ₁, μ₂]; ring
  have hμ_mul : μ₁ * μ₂ = 3 / 2 := by
    have hsq : √((3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1)) ^ 2 = 10 := by
      rw [hrad_eq]; exact Real.sq_sqrt (by norm_num)
    have hprod : μ₁ * μ₂ = (16 - √((3 : ℝ) ^ 2 - 4 * (1 / 2) * (1 / 2 - 0 - 1)) ^ 2) / 4 := by
      dsimp only [μ₁, μ₂]; ring
    rw [hprod, hsq]; norm_num
  have hbinet : arithGeomBinet (x 0) 3 0 (1 / 2) μ₁ μ₂ 3 = 75 / 2 := by
    have hsub_ne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ_ne
    have hB : arithGeomB (3 : ℝ) 0 (1 / 2) = 21 / 2 := by rw [arithGeomB_def]; norm_num
    have h31 : 3 - 1 = 2 := rfl
    rw [arithGeomBinet_def, hx0, hB, h31]
    have hnum : (21 / 2 - 3 * μ₂) * μ₁ ^ 2 - (21 / 2 - 3 * μ₁) * μ₂ ^ 2 =
        (μ₁ - μ₂) * ((21 / 2) * (μ₁ + μ₂) - 3 * (μ₁ * μ₂)) := by ring
    rw [hnum, hμ_sum, hμ_mul]
    field_simp [hsub_ne]; norm_num
  refine ⟨hx, hx0, by norm_num, by norm_num, hx3, hμ_ne, hbinet, ?_⟩
  rw [hbinet, hx3]; norm_num

/-- Concrete repeated-root degeneracy witness: for `(a, d, r, x₀) = (2, -1, 1, 1)`, the canonical
solution `x := arithGeomConvSeq 2 (-1) 1 1` has `arithGeomDisc 2 (-1) 1 = 0`,
`arithGeomRootPos 2 (-1) 1 = arithGeomRootNeg 2 (-1) 1 = 2`, initial values
`x 1 = 2, x 2 = 5, x 3 = 12`, and linear-times-exponential closed form
`x n = (n + 3) * 2 ^ (n - 2)` for every `n ≥ 2` (so no pure exponential `c * 2 ^ (n - 1)` fits
`x 1, x 2, x 3`). -/
theorem repeated_root_degeneracy_counterexample :
    let x := arithGeomConvSeq (2 : ℝ) (-1) 1 1
    IsArithGeomConvRec 2 (-1) 1 x ∧
      arithGeomDisc (2 : ℝ) (-1) 1 = 0 ∧
      arithGeomRootPos 2 (-1) 1 = arithGeomRootNeg 2 (-1) 1 ∧
      x 1 = 2 ∧
      x 2 = 5 ∧
      x 3 = 12 ∧
      (∀ n, 2 ≤ n → x n = ((n : ℝ) + 3) * 2 ^ (n - 2)) ∧
      ¬ ∃ c : ℝ, ∀ n, 1 ≤ n → x n = c * (arithGeomRootPos 2 (-1) 1) ^ (n - 1) := by
  intro x
  have hx : IsArithGeomConvRec (2 : ℝ) (-1) 1 x :=
    isArithGeomConvRec_arithGeomConvSeq 2 (-1) 1 1
  have hx0 : x 0 = 1 := arithGeomConvSeq_zero 2 (-1) 1 1
  have hΔ : arithGeomDisc (2 : ℝ) (-1) 1 = 0 := by rw [arithGeomDisc_def]; norm_num
  have hpos_eq : arithGeomRootPos 2 (-1) 1 = 2 := by
    rw [arithGeomRootPos_def, hΔ, Real.sqrt_zero, arithGeomP_def]; norm_num
  have hneg_eq : arithGeomRootNeg 2 (-1) 1 = 2 := by
    rw [arithGeomRootNeg_def, hΔ, Real.sqrt_zero, arithGeomP_def]; norm_num
  obtain ⟨hx1, hx_rep⟩ :=
    (isArithGeomConvRec_iff_repeated_root (x := x) two_ne_zero hΔ).mp hx
  rw [hx0] at hx1
  have hx1' : x 1 = 2 := by linarith
  have hclosed : ∀ n, 2 ≤ n → x n = ((n : ℝ) + 3) * 2 ^ (n - 2) := by
    intro n hn
    have hval := hx_rep n hn
    have hμ : arithGeomP (2 : ℝ) 1 / 2 = 2 := by rw [arithGeomP_def]; norm_num
    have hB : arithGeomB (2 : ℝ) (-1) 1 = 5 := by rw [arithGeomB_def]; norm_num
    have hpow : (2 : ℝ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have hexp : n - 2 + 1 = n - 1 := by omega
      rw [← pow_succ', hexp]
    rw [hx0, hμ, hB, hpow] at hval; linarith
  have hx2 : x 2 = 5 := by rw [hclosed 2 le_rfl]; norm_num
  have hx3 : x 3 = 12 := by rw [hclosed 3 (by decide)]; norm_num
  refine ⟨hx, hΔ, hpos_eq.trans hneg_eq.symm, hx1', hx2, hx3, hclosed, ?_⟩
  rintro ⟨c, hc⟩
  have hc1 := hc 1 le_rfl
  have hc2 := hc 2 (by decide)
  rw [hx1', hpos_eq] at hc1
  rw [hx2, hpos_eq] at hc2
  norm_num at hc1 hc2; linarith

/-- Negative-discriminant complex Binet benchmark: for `(a, d, r, x₀) = (0, -1, 1, 1)`, the real
discriminant is `-4 < 0` while over `ℂ` the square root `s = 2 * I` gives roots `1 + I` and
`1 - I` and reproduces `x 1 = 0, x 2 = -1, x 3 = -2`. -/
example :
    let x := arithGeomConvSeq (0 : ℂ) (-1) 1 1
    let s : ℂ := 2 * Complex.I
    arithGeomDisc (0 : ℝ) (-1) 1 < 0 ∧
      s ^ 2 = arithGeomDisc (0 : ℂ) (-1) 1 ∧
      x 2 = arithGeomBinet 1 0 (-1) 1 ((arithGeomP 0 1 + s) / 2) ((arithGeomP 0 1 - s) / 2) 2 ∧
      x 3 = -2 := by
  intro x s
  have hx : IsArithGeomConvRec (0 : ℂ) (-1) 1 x :=
    isArithGeomConvRec_arithGeomConvSeq 0 (-1) 1 1
  have hx0 : x 0 = 1 := arithGeomConvSeq_zero 0 (-1) 1 1
  have hΔ_real : arithGeomDisc (0 : ℝ) (-1) 1 < 0 := by rw [arithGeomDisc_def]; norm_num
  have hΔ_complex : arithGeomDisc (0 : ℂ) (-1) 1 = -4 := by rw [arithGeomDisc_def]; norm_num
  have hs : s ^ 2 = arithGeomDisc (0 : ℂ) (-1) 1 := by
    rw [hΔ_complex]; dsimp only [s]
    calc
      (2 * Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; norm_num
  have hΔ_ne : arithGeomDisc (0 : ℂ) (-1) 1 ≠ 0 := by rw [hΔ_complex]; norm_num
  have hbinet2 := (isArithGeomConvRec_complex_iff_binet hΔ_ne hs).mp hx 2 (by decide)
  rw [hx0] at hbinet2
  have hx3 : x 3 = -2 := by
    rw [hx.apply_three, hx0, arithGeomB_def, arithGeomP_def, arithGeomQ_def]; norm_num
  exact ⟨hΔ_real, hs, hbinet2, hx3⟩

end Counterexamples

end Papers.arxiv_1503_05301

end
