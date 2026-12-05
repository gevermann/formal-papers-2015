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

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Progressions and Order-Two Reduction for Arithmetic-Geometric Convolution Recurrences

This module formalizes the foundational progressions, first-order affine recurrences, and the
reduction of full-history arithmetic-geometric convolution recurrences to homogeneous second-order
linear recurrences from `arXiv:1503.05301v1` (Sections 1, 2.1, and the algebraic reduction of
Section 2.2).

Specifically, we formalize:
1. General `k`-th order inhomogeneous and homogeneous linear recurrences (`IsInhomLinearRec`,
   `IsHomLinearRec`) and their equivalence with `LinearRecurrence.IsSolution`, together with
   one-based classical arithmetic and geometric progressions (`IsArithProgOneBased`,
   `IsGeomProgOneBased`), their closed forms, finite partial sums, and contractive geometric series
   limits.
2. Arithmetic-geometric coefficients `arithGeomCoeff a d r k = (a + k * d) * r ^ k`, their finite
   partial sums, convergent series and partial-sum limits on `(-1, 1)`, series and partial-sum
   divergence on `ℝ \ (-1, 1)` whenever `a ≠ 0 ∨ d ≠ 0`, dual geometric-arithmetic terms
   `geomArithTerm a d r k = a * r ^ k + k * d` and their partial sums, and the two first-order
   affine recurrences `IsAffineGeomArithRec` and `IsAffineArithGeomRec` in both generic (`r ≠ 1`)
   and unit-ratio (`r = 1`) regimes.
3. The full-history arithmetic-geometric convolution recurrence `IsArithGeomConvRec`, its canonical
   recursive constructor `arithGeomConvSeq`, the companion parameters `arithGeomB`, `arithGeomP`,
   `arithGeomQ`, and `arithGeomDisc`, the telescoping step identity `IsArithGeomConvRec.sub_mul_eq`,
   the unconditional equivalence `isArithGeomConvRec_iff_orderTwo` over any commutative ring, and
   the initial-index defect `x 2 - (P * x 1 + Q * x 0) = r ^ 2 * x 0` explaining why the
   second-order relation starts at `n ≥ 2`.

## Main declarations

* `Papers.arxiv_1503_05301.IsInhomLinearRec`, `Papers.arxiv_1503_05301.IsHomLinearRec`,
  `Papers.arxiv_1503_05301.isHomLinearRec_iff_isSolution`: `k`-th order linear recurrences and their
  bridge to `LinearRecurrence.IsSolution`.
* `Papers.arxiv_1503_05301.IsArithProgOneBased`,
  `Papers.arxiv_1503_05301.isArithProgOneBased_iff_closed`,
  `Papers.arxiv_1503_05301.two_mul_sum_Icc_arithProg`, `Papers.arxiv_1503_05301.sum_Icc_arithProg`:
  one-based arithmetic progressions, closed form, and finite partial sums.
* `Papers.arxiv_1503_05301.IsGeomProgOneBased`,
  `Papers.arxiv_1503_05301.isGeomProgOneBased_iff_closed`,
  `Papers.arxiv_1503_05301.sum_Icc_geomProg`, `Papers.arxiv_1503_05301.summable_geomProg_pow`,
  `Papers.arxiv_1503_05301.tendsto_sum_Icc_geomProg`, `Papers.arxiv_1503_05301.mul_tsum_pow_eq`:
  one-based geometric progressions, closed form, finite partial sums, and contractive infinite
  limits.
* `Papers.arxiv_1503_05301.arithGeomCoeff`, `Papers.arxiv_1503_05301.sum_range_arithGeomCoeff`,
  `Papers.arxiv_1503_05301.hasSum_arithGeomCoeff`,
  `Papers.arxiv_1503_05301.tendsto_sum_range_arithGeomCoeff`,
  `Papers.arxiv_1503_05301.not_summable_arithGeomCoeff`,
  `Papers.arxiv_1503_05301.not_exists_tendsto_sum_range_arithGeomCoeff`: arithmetic-geometric
  progression terms, finite partial sums, convergence on `(-1, 1)`, and divergence outside `(-1,
  1)`.
* `Papers.arxiv_1503_05301.geomArithTerm`, `Papers.arxiv_1503_05301.sum_range_geomArithTerm`,
  `Papers.arxiv_1503_05301.IsAffineGeomArithRec`,
  `Papers.arxiv_1503_05301.isAffineGeomArithRec_iff_closed`,
  `Papers.arxiv_1503_05301.isAffineGeomArithRec_one_iff`,
  `Papers.arxiv_1503_05301.IsAffineArithGeomRec`,
  `Papers.arxiv_1503_05301.isAffineArithGeomRec_iff_closed`,
  `Papers.arxiv_1503_05301.isAffineArithGeomRec_one_iff`: geometric-arithmetic progressions and
  order-one affine recurrences.
* `Papers.arxiv_1503_05301.IsArithGeomConvRec`, `Papers.arxiv_1503_05301.arithGeomConvSeq`,
  `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_eq_arithGeomConvSeq`,
  `Papers.arxiv_1503_05301.arithGeomB`, `Papers.arxiv_1503_05301.arithGeomP`,
  `Papers.arxiv_1503_05301.arithGeomQ`, `Papers.arxiv_1503_05301.arithGeomDisc`,
  `Papers.arxiv_1503_05301.arithGeomP_sq_add_four_mul_arithGeomQ`,
  `Papers.arxiv_1503_05301.IsArithGeomConvRec.sub_mul_eq`,
  `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_orderTwo`,
  `Papers.arxiv_1503_05301.IsArithGeomConvRec.orderTwo_defect_at_one`,
  `Papers.arxiv_1503_05301.IsArithGeomConvRec.orderTwo_at_one_iff`: full-history convolution
  recurrence, canonical solution constructor, exact order-two reduction over any commutative ring,
  and initial-step defect analysis.

## Source correspondence

* Section 1 (`arXiv:1503.05301v1`, lines 129–156):
  * General `k`-th order linear recurrence (lines 129–132):
    `Papers.arxiv_1503_05301.IsInhomLinearRec`, `Papers.arxiv_1503_05301.IsHomLinearRec`,
    `Papers.arxiv_1503_05301.isHomLinearRec_iff_isSolution`.
  * Eq. (1) and partial sum (lines 134–142): `Papers.arxiv_1503_05301.IsArithProgOneBased`,
    `Papers.arxiv_1503_05301.isArithProgOneBased_iff_closed`,
    `Papers.arxiv_1503_05301.two_mul_sum_Icc_arithProg`,
    `Papers.arxiv_1503_05301.sum_Icc_arithProg`.
  * Eq. (2), partial sum, and Eq. (3) (lines 145–156): `Papers.arxiv_1503_05301.IsGeomProgOneBased`,
    `Papers.arxiv_1503_05301.isGeomProgOneBased_iff_closed`,
    `Papers.arxiv_1503_05301.sum_Icc_geomProg`, `Papers.arxiv_1503_05301.summable_geomProg_pow`,
    `Papers.arxiv_1503_05301.tendsto_sum_Icc_geomProg`, `Papers.arxiv_1503_05301.mul_tsum_pow_eq`.
* Section 2.1 (`arXiv:1503.05301v1`, lines 175–210):
  * Eq. (5), partial sum, limit, and divergence (lines 175–188):
    `Papers.arxiv_1503_05301.arithGeomCoeff`, `Papers.arxiv_1503_05301.sum_range_arithGeomCoeff`,
    `Papers.arxiv_1503_05301.hasSum_arithGeomCoeff`,
    `Papers.arxiv_1503_05301.tendsto_sum_range_arithGeomCoeff`,
    `Papers.arxiv_1503_05301.not_summable_arithGeomCoeff`,
    `Papers.arxiv_1503_05301.not_exists_tendsto_sum_range_arithGeomCoeff`.
  * Eq. (6) and Eq. (7) (lines 194–198): `Papers.arxiv_1503_05301.geomArithTerm`,
    `Papers.arxiv_1503_05301.sum_range_geomArithTerm`.
  * Eq. (8), Eq. (9), Eq. (10), Eq. (11), and `r = 1` specialization (lines 200–210):
    `Papers.arxiv_1503_05301.IsAffineGeomArithRec`,
    `Papers.arxiv_1503_05301.isAffineGeomArithRec_iff_closed`,
    `Papers.arxiv_1503_05301.isAffineGeomArithRec_one_iff`,
    `Papers.arxiv_1503_05301.IsAffineArithGeomRec`,
    `Papers.arxiv_1503_05301.isAffineArithGeomRec_iff_closed`,
    `Papers.arxiv_1503_05301.isAffineArithGeomRec_one_iff`.
* Section 2.2 (`arXiv:1503.05301v1`, lines 212–258):
  * Eq. (12), telescoping reduction to Eq. (16), and converse induction (lines 213–244, 335–373):
    `Papers.arxiv_1503_05301.IsArithGeomConvRec`, `Papers.arxiv_1503_05301.arithGeomConvSeq`,
    `Papers.arxiv_1503_05301.arithGeomB`, `Papers.arxiv_1503_05301.arithGeomP`,
    `Papers.arxiv_1503_05301.arithGeomQ`, `Papers.arxiv_1503_05301.arithGeomDisc`,
    `Papers.arxiv_1503_05301.arithGeomP_sq_add_four_mul_arithGeomQ`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.apply_one`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.apply_two`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.apply_three`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.sub_mul_eq`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_iff_orderTwo`.
  * Remark 2.2 (lines 256–258): `Papers.arxiv_1503_05301.IsArithGeomConvRec.orderTwo_defect_at_one`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.orderTwo_at_one_iff`.

## Formalization notes

* In Section 2.1 (`arXiv:1503.05301v1`, line 188), the statement that `S_n = ∑_{k=0}^n (a + k * d) *
  r ^ k` diverges for `r ∈ ℝ \ (-1, 1)` omits the identically zero case `a = 0 ∧ d = 0` (where `S_n
  = 0` for all `n`); `not_summable_arithGeomCoeff` and `not_exists_tendsto_sum_range_arithGeomCoeff`
  include the non-triviality condition `a ≠ 0 ∨ d ≠ 0`.
* In Section 2.2 (`arXiv:1503.05301v1`, Theorem 2.1, line 226), the radical in the characteristic
  roots is printed as `a ^ 2 - 4 * r * (r - d - 1)`, whereas `P ^ 2 + 4 * Q` for `P = a + 2 * r` and
  `Q = -(r ^ 2 + (a - d) * r)` (Eq. (16), lines 244 and 251) equals `a ^ 2 + 4 * d * r`
  (`Papers.arxiv_1503_05301.arithGeomP_sq_add_four_mul_arithGeomQ`).
-/

public section

namespace Papers.arxiv_1503_05301

/-! ### Section 1: General `k`-th Order Linear Recurrences and Classical Progressions -/

section GeneralRecurrence

variable {R : Type*} [CommSemiring R]

/-- A sequence `x : ℕ → R` satisfies the `k`-th order inhomogeneous linear recurrence with constant
coefficients `c : Fin k → R` and forcing sequence `f : ℕ → R` if
`x n = (∑ i : Fin k, c i * x (n - (i.val + 1))) + f n` for every `n ≥ k`. Because
`i.val + 1 ≤ k ≤ n` for every `i : Fin k`, the index subtraction `n - (i.val + 1)` is exact. -/
def IsInhomLinearRec (k : ℕ) (c : Fin k → R) (f x : ℕ → R) : Prop :=
  ∀ n, k ≤ n → x n = (∑ i : Fin k, c i * x (n - (i.val + 1))) + f n

/-- Definitional equality for `Papers.arxiv_1503_05301.IsInhomLinearRec`. -/
theorem isInhomLinearRec_def (k : ℕ) (c : Fin k → R) (f x : ℕ → R) :
    IsInhomLinearRec k c f x =
      (∀ n, k ≤ n → x n = (∑ i : Fin k, c i * x (n - (i.val + 1))) + f n) := by rfl

/-- Unfolding characterization of `Papers.arxiv_1503_05301.IsInhomLinearRec`. -/
@[grind =]
theorem isInhomLinearRec_iff {k : ℕ} {c : Fin k → R} {f x : ℕ → R} :
    IsInhomLinearRec k c f x ↔
      ∀ n, k ≤ n → x n = (∑ i : Fin k, c i * x (n - (i.val + 1))) + f n := Iff.rfl

/-- A sequence `x : ℕ → R` satisfies the `k`-th order homogeneous linear recurrence with constant
coefficients `c : Fin k → R` when it satisfies `IsInhomLinearRec k c 0 x`. -/
def IsHomLinearRec (k : ℕ) (c : Fin k → R) (x : ℕ → R) : Prop := IsInhomLinearRec k c 0 x

/-- Definitional equality for `Papers.arxiv_1503_05301.IsHomLinearRec`. -/
theorem isHomLinearRec_def (k : ℕ) (c : Fin k → R) (x : ℕ → R) :
    IsHomLinearRec k c x = IsInhomLinearRec k c 0 x := by rfl

/-- Unfolding characterization of `Papers.arxiv_1503_05301.IsHomLinearRec`. -/
@[grind =]
theorem isHomLinearRec_iff {k : ℕ} {c : Fin k → R} {x : ℕ → R} :
    IsHomLinearRec k c x ↔ ∀ n, k ≤ n → x n = ∑ i : Fin k, c i * x (n - (i.val + 1)) := by
  simp [IsHomLinearRec, isInhomLinearRec_iff]

/-- An inhomogeneous linear recurrence with zero forcing term is equivalent to the corresponding
homogeneous linear recurrence. -/
theorem isInhomLinearRec_zero_iff_isHomLinearRec {k : ℕ} {c : Fin k → R} {x : ℕ → R} :
    IsInhomLinearRec k c 0 x ↔ IsHomLinearRec k c x := Iff.rfl

/-- Equivalence between `IsHomLinearRec k c x` (indexed from the most recent lag `x (n - 1)` down
to `x (n - k)`) and `LinearRecurrence.IsSolution` (indexed from `x m` up to `x (m + k - 1)` via
order reversal on `Fin k`). -/
theorem isHomLinearRec_iff_isSolution {k : ℕ} {c : Fin k → R} {x : ℕ → R} :
    IsHomLinearRec k c x ↔
      (LinearRecurrence.mk k (fun j : Fin k ↦ c ⟨k - 1 - j.val, by omega⟩)).IsSolution x := by
  rw [isHomLinearRec_iff]
  let rev : Fin k ≃ Fin k :=
    { toFun := fun j ↦ ⟨k - 1 - j.val, by omega⟩
      invFun := fun i ↦ ⟨k - 1 - i.val, by omega⟩
      left_inv := fun j ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  have hsum (m : ℕ) :
      (∑ j : Fin k, c ⟨k - 1 - j.val, by omega⟩ * x (m + j.val)) =
        ∑ i : Fin k, c i * x (m + k - (i.val + 1)) := by
    refine Fintype.sum_equiv rev _ _ fun j ↦ ?_
    have hj : m + j.val = m + k - (k - 1 - j.val + 1) := by omega
    dsimp [rev]; rw [hj]
  constructor
  · intro h m; dsimp; rw [hsum m]; exact h (m + k) (Nat.le_add_left k m)
  · intro h n hn
    have hsub := h (n - k); dsimp at hsub
    rwa [hsum (n - k), Nat.sub_add_cancel hn] at hsub

end GeneralRecurrence

section ArithProgDef

variable {R : Type*} [Add R]

/-- One-based arithmetic progression predicate: `u 1 = a` and `u n = u (n - 1) + d` for every
`n ≥ 2`. -/
def IsArithProgOneBased (a d : R) (u : ℕ → R) : Prop :=
  u 1 = a ∧ ∀ n, 2 ≤ n → u n = u (n - 1) + d

/-- Definitional equality for `Papers.arxiv_1503_05301.IsArithProgOneBased`. -/
theorem isArithProgOneBased_def (a d : R) (u : ℕ → R) :
    IsArithProgOneBased a d u = (u 1 = a ∧ ∀ n, 2 ≤ n → u n = u (n - 1) + d) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_1503_05301.IsArithProgOneBased`. -/
@[grind =]
theorem isArithProgOneBased_iff {a d : R} {u : ℕ → R} :
    IsArithProgOneBased a d u ↔ u 1 = a ∧ ∀ n, 2 ≤ n → u n = u (n - 1) + d :=
  Iff.rfl

end ArithProgDef

section ArithProgCommRing

variable {R : Type*} [CommRing R]

/-- Closed-form characterization of a one-based arithmetic progression over a commutative ring:
`IsArithProgOneBased a d u` holds if and only if `u n = a + (n - 1) * d` for every `n ≥ 1` (and in
particular for every `n ≥ 2`). -/
theorem isArithProgOneBased_iff_closed {a d : R} {u : ℕ → R} :
    IsArithProgOneBased a d u ↔ ∀ n, 1 ≤ n → u n = a + ((n : R) - 1) * d := by
  rw [isArithProgOneBased_iff]
  constructor
  · rintro ⟨h1, hrec⟩ n hn
    induction n, hn using Nat.le_induction with
    | base => simp [h1]
    | succ m hm ih =>
      rw [hrec (m + 1) (by omega), Nat.add_sub_cancel, ih]
      push_cast
      ring
  · intro h
    refine ⟨by simpa using h 1 le_rfl, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n - 1 := by omega
    have hcast : ((n : R) - 1) = (((n - 1 : ℕ) : R) - 1) + 1 := by
      have hsub : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel (by omega)
      calc
        (n : R) - 1 = (((n - 1 : ℕ) + 1 : ℕ) : R) - 1 := by rw [hsub]
        _ = (((n - 1 : ℕ) : R) - 1) + 1 := by push_cast; ring
    rw [h n (by omega), h (n - 1) hn1, hcast]
    ring

/-- Division-free Gauss sum for the first `n` terms (`n ≥ 1`) of a one-based arithmetic
progression over any commutative ring. -/
theorem two_mul_sum_Icc_arithProg (a d : R) {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ k ∈ Finset.Icc 1 n, (a + ((k : R) - 1) * d) =
      (n : R) * (2 * a + ((n : R) - 1) * d) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
    push_cast
    ring

end ArithProgCommRing

section ArithProgField

variable {K : Type*} [Field K]

/-- Partial sum of the first `n` terms (`n ≥ 1`) of a one-based arithmetic progression over a field
of characteristic different from `2`. -/
theorem sum_Icc_arithProg (a d : K) (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (a + ((k : K) - 1) * d) =
      ((n : K) / 2) * (2 * a + ((n : K) - 1) * d) := by
  apply mul_left_cancel₀ h2
  rw [two_mul_sum_Icc_arithProg a d hn]
  field_simp [h2]

end ArithProgField

section GeomProgSemiring

variable {R : Type*} [Semiring R]

/-- One-based geometric progression predicate: `u 1 = a` and `u n = u (n - 1) * r` for every
`n ≥ 2`. -/
def IsGeomProgOneBased (a r : R) (u : ℕ → R) : Prop :=
  u 1 = a ∧ ∀ n, 2 ≤ n → u n = u (n - 1) * r

/-- Definitional equality for `Papers.arxiv_1503_05301.IsGeomProgOneBased`. -/
theorem isGeomProgOneBased_def (a r : R) (u : ℕ → R) :
    IsGeomProgOneBased a r u = (u 1 = a ∧ ∀ n, 2 ≤ n → u n = u (n - 1) * r) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_1503_05301.IsGeomProgOneBased`. -/
@[grind =]
theorem isGeomProgOneBased_iff {a r : R} {u : ℕ → R} :
    IsGeomProgOneBased a r u ↔ u 1 = a ∧ ∀ n, 2 ≤ n → u n = u (n - 1) * r :=
  Iff.rfl

/-- Closed-form characterization of a one-based geometric progression over a semiring:
`IsGeomProgOneBased a r u` holds if and only if `u n = a * r ^ (n - 1)` for every `n ≥ 1`. -/
theorem isGeomProgOneBased_iff_closed {a r : R} {u : ℕ → R} :
    IsGeomProgOneBased a r u ↔ ∀ n, 1 ≤ n → u n = a * r ^ (n - 1) := by
  rw [isGeomProgOneBased_iff]
  constructor
  · rintro ⟨h1, hrec⟩ n hn
    induction n, hn using Nat.le_induction with
    | base => simp [h1]
    | succ m hm ih =>
      have hexp : m = m - 1 + 1 := (Nat.sub_add_cancel hm).symm
      rw [hrec (m + 1) (by omega), Nat.add_sub_cancel, ih, mul_assoc, ← pow_succ]
      exact congrArg (fun t ↦ a * r ^ t) hexp.symm
  · intro h
    refine ⟨by simpa using h 1 le_rfl, fun n hn ↦ ?_⟩
    have hexp : n - 1 = n - 1 - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n - 1)).symm
    rw [h n (by omega), h (n - 1) (by omega), mul_assoc, ← pow_succ]
    exact congrArg (fun t ↦ a * r ^ t) hexp

end GeomProgSemiring

section GeomProgField

variable {K : Type*} [Field K]

/-- Partial sum of the first `n` terms (`n ≥ 1`) of a one-based geometric progression with ratio
`r ≠ 1` over a field. -/
theorem sum_Icc_geomProg (a : K) {r : K} (hr : r ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, a * r ^ (k - 1) = a * (1 - r ^ n) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n, hn using Nat.le_induction with
  | base =>
    simp [mul_div_cancel_right₀ _ h1r]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, ih]
    field_simp [h1r]
    ring

end GeomProgField

section GeomProgReal

/-- Summability of the geometric power series `n ↦ r ^ n` over `ℝ` when `|r| < 1`. -/
theorem summable_geomProg_pow {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ r ^ n) :=
  summable_geometric_of_abs_lt_one hr

/-- For `|r| < 1`, the partial sums `∑ k ∈ Finset.Icc 1 n, a * r ^ (k - 1)` of the one-based
geometric progression converge to `a / (1 - r)` as `n → ∞`. -/
theorem tendsto_sum_Icc_geomProg (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a * r ^ (k - 1))
      Filter.atTop (nhds (a / (1 - r))) := by
  have hr1 : r ≠ 1 := by
    rintro rfl
    norm_num at hr
  have hpow : Filter.Tendsto (fun n : ℕ ↦ a * (1 - r ^ n) / (1 - r))
      Filter.atTop (nhds (a * (1 - 0) / (1 - r))) :=
    (((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr)).const_mul a).div_const
      (1 - r))
  rw [sub_zero, mul_one] at hpow
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (sum_Icc_geomProg a hr1 hn).symm

/-- Closed form `a * ∑' n : ℕ, r ^ n = a / (1 - r)` for the scaled contractive geometric series
when `|r| < 1`. -/
theorem mul_tsum_pow_eq (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    a * (∑' n : ℕ, r ^ n) = a / (1 - r) := by
  rw [tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]

end GeomProgReal

/-! ### Section 2.1: Arithmetic-Geometric and Geometric-Arithmetic Progressions -/

section ArithGeomSemiring

variable {R : Type*} [Semiring R]

/-- The `k`-th term `(a + k * d) * r ^ k` of an arithmetic-geometric progression over a semiring. -/
def arithGeomCoeff (a d r : R) (k : ℕ) : R :=
  (a + (k : R) * d) * r ^ k

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomCoeff`. -/
theorem arithGeomCoeff_def (a d r : R) (k : ℕ) :
    arithGeomCoeff a d r k = (a + (k : R) * d) * r ^ k := by
  rfl

@[simp, grind =]
theorem arithGeomCoeff_zero (a d r : R) : arithGeomCoeff a d r 0 = a := by simp [arithGeomCoeff]

@[simp, grind =]
theorem arithGeomCoeff_one (a d r : R) : arithGeomCoeff a d r 1 = (a + d) * r := by
  simp [arithGeomCoeff]

@[simp, grind =]
theorem arithGeomCoeff_one_ratio (a d : R) (k : ℕ) : arithGeomCoeff a d 1 k = a + (k : R) * d := by
  simp [arithGeomCoeff]

@[simp, grind =]
theorem arithGeomCoeff_zero_diff (a r : R) (k : ℕ) : arithGeomCoeff a 0 r k = a * r ^ k := by
  simp [arithGeomCoeff]

/-- The `k`-th term `a * r ^ k + k * d` of a geometric-arithmetic progression over a semiring. -/
def geomArithTerm (a d r : R) (k : ℕ) : R := a * r ^ k + (k : R) * d

/-- Definitional formula for `Papers.arxiv_1503_05301.geomArithTerm`. -/
theorem geomArithTerm_def (a d r : R) (k : ℕ) :
    geomArithTerm a d r k = a * r ^ k + (k : R) * d := by rfl

@[simp, grind =]
theorem geomArithTerm_zero (a d r : R) : geomArithTerm a d r 0 = a := by simp [geomArithTerm]

@[simp, grind =]
theorem geomArithTerm_one (a d r : R) : geomArithTerm a d r 1 = a * r + d := by
  simp [geomArithTerm]

/-- Order-one affine recurrence `u 0 = a`, `u n = u (n - 1) * r + d` (`n ≥ 1`) motivated by
geometric-arithmetic progressions. -/
def IsAffineGeomArithRec (a d r : R) (u : ℕ → R) : Prop :=
  u 0 = a ∧ ∀ n, 1 ≤ n → u n = u (n - 1) * r + d

/-- Definitional equality for `Papers.arxiv_1503_05301.IsAffineGeomArithRec`. -/
theorem isAffineGeomArithRec_def (a d r : R) (u : ℕ → R) :
    IsAffineGeomArithRec a d r u = (u 0 = a ∧ ∀ n, 1 ≤ n → u n = u (n - 1) * r + d) := by
  rfl

@[grind =]
theorem isAffineGeomArithRec_iff {a d r : R} {u : ℕ → R} :
    IsAffineGeomArithRec a d r u ↔ u 0 = a ∧ ∀ n, 1 ≤ n → u n = u (n - 1) * r + d :=
  Iff.rfl

/-- At `r = 1`, `IsAffineGeomArithRec a d 1 u` reduces to the arithmetic progression
`u n = a + n * d`. -/
theorem isAffineGeomArithRec_one_iff {a d : R} {u : ℕ → R} :
    IsAffineGeomArithRec a d 1 u ↔ ∀ n, u n = a + (n : R) * d := by
  rw [isAffineGeomArithRec_iff]
  constructor
  · rintro ⟨h0, hrec⟩ n
    induction n with
    | zero => simp [h0]
    | succ m ih =>
      rw [hrec (m + 1) (Nat.le_add_left 1 m), Nat.add_sub_cancel, mul_one, ih, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_assoc]
  · intro h
    refine ⟨by simpa using h 0, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [h (m + 1), Nat.add_sub_cancel, h m, mul_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_assoc]

/-- Order-one affine recurrence `u 0 = a`, `u n = (u (n - 1) + d) * r` (`n ≥ 1`) motivated by
arithmetic-geometric progressions. -/
def IsAffineArithGeomRec (a d r : R) (u : ℕ → R) : Prop :=
  u 0 = a ∧ ∀ n, 1 ≤ n → u n = (u (n - 1) + d) * r

/-- Definitional equality for `Papers.arxiv_1503_05301.IsAffineArithGeomRec`. -/
theorem isAffineArithGeomRec_def (a d r : R) (u : ℕ → R) :
    IsAffineArithGeomRec a d r u = (u 0 = a ∧ ∀ n, 1 ≤ n → u n = (u (n - 1) + d) * r) := by
  rfl

@[grind =]
theorem isAffineArithGeomRec_iff {a d r : R} {u : ℕ → R} :
    IsAffineArithGeomRec a d r u ↔ u 0 = a ∧ ∀ n, 1 ≤ n → u n = (u (n - 1) + d) * r :=
  Iff.rfl

/-- Over any semiring, `IsAffineArithGeomRec a d r u` coincides with
`IsAffineGeomArithRec a (d * r) r u` by right-distributivity. -/
theorem isAffineArithGeomRec_iff_isAffineGeomArithRec {a d r : R} {u : ℕ → R} :
    IsAffineArithGeomRec a d r u ↔ IsAffineGeomArithRec a (d * r) r u := by
  simp only [isAffineArithGeomRec_iff, isAffineGeomArithRec_iff, add_mul]

/-- At `r = 1`, `IsAffineArithGeomRec a d 1 u` likewise reduces to the arithmetic progression
`u n = a + n * d`. -/
theorem isAffineArithGeomRec_one_iff {a d : R} {u : ℕ → R} :
    IsAffineArithGeomRec a d 1 u ↔ ∀ n, u n = a + (n : R) * d := by
  rw [isAffineArithGeomRec_iff_isAffineGeomArithRec, mul_one, isAffineGeomArithRec_one_iff]

end ArithGeomSemiring

section ArithGeomField

variable {K : Type*} [Field K]

/-- Closed-form partial sum `∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k` over a field when
`r ≠ 1`. -/
theorem sum_range_arithGeomCoeff (a d : K) {r : K} (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k =
      (a - (a + (n : K) * d) * r ^ (n + 1)) / (1 - r) +
        d * r * (1 - r ^ n) / (1 - r) ^ 2 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, arithGeomCoeff_zero,
      Nat.cast_zero, zero_mul, add_zero, pow_one, pow_zero, sub_self, mul_zero, zero_div]
    field_simp [h1r]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, arithGeomCoeff_def]
    push_cast
    field_simp [h1r]
    ring

/-- Closed-form partial sum of the first `n` terms `∑ k ∈ Finset.range n, geomArithTerm a d r k` of
a geometric-arithmetic progression over a field with `2 ≠ 0` and `r ≠ 1`. -/
theorem sum_range_geomArithTerm (a d : K) {r : K} (h2 : (2 : K) ≠ 0) (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, geomArithTerm a d r k =
      a * (1 - r ^ n) / (1 - r) + ((n : K) * ((n : K) - 1) / 2) * d := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, geomArithTerm_def]
    push_cast
    field_simp [h2, h1r]
    ring

/-- Closed-form characterization of the order-one recurrence `u 0 = a`, `u n = u (n - 1) * r + d`
(`n ≥ 1`) over a field when `r ≠ 1`. -/
theorem isAffineGeomArithRec_iff_closed {a d r : K} {u : ℕ → K} (hr : r ≠ 1) :
    IsAffineGeomArithRec a d r u ↔
      ∀ n, u n = a * r ^ n + d * (1 - r ^ n) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [isAffineGeomArithRec_iff]
  constructor
  · rintro ⟨h0, hrec⟩ n
    induction n with
    | zero => simp [h0]
    | succ m ih =>
      rw [hrec (m + 1) (Nat.le_add_left 1 m), Nat.add_sub_cancel, ih]
      field_simp [h1r]
      ring
  · intro h
    refine ⟨by simpa using h 0, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [h (m + 1), Nat.add_sub_cancel, h m]
    field_simp [h1r]
    ring

/-- Closed-form characterization of the order-one recurrence `u 0 = a`, `u n = (u (n - 1) + d) * r`
(`n ≥ 1`) over a field when `r ≠ 1`. -/
theorem isAffineArithGeomRec_iff_closed {a d r : K} {u : ℕ → K} (hr : r ≠ 1) :
    IsAffineArithGeomRec a d r u ↔
      ∀ n, u n = a * r ^ n + d * r * (1 - r ^ n) / (1 - r) := by
  rw [isAffineArithGeomRec_iff_isAffineGeomArithRec, isAffineGeomArithRec_iff_closed hr]

end ArithGeomField

section ArithGeomReal

/-- For `r ∈ (-1, 1)`, the arithmetic-geometric series `∑' k, (a + k * d) * r ^ k` converges to
`a / (1 - r) + d * r / (1 - r) ^ 2`. -/
theorem hasSum_arithGeomCoeff (a d : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (arithGeomCoeff a d r) (a / (1 - r) + d * r / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact abs_lt.mpr hr
  have h1 : HasSum (fun k : ℕ ↦ a * r ^ k) (a / (1 - r)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hnorm).mul_left a
  have h2 : HasSum (fun k : ℕ ↦ d * ((k : ℝ) * r ^ k)) (d * r / (1 - r) ^ 2) := by
    simpa only [mul_div_assoc] using (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left d
  refine (h1.add h2).congr_fun fun k ↦ ?_
  rw [arithGeomCoeff_def]
  ring

/-- For `r ∈ (-1, 1)`, the partial sums `∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k`
converge to `a / (1 - r) + d * r / (1 - r) ^ 2` as `n → ∞`. -/
theorem tendsto_sum_range_arithGeomCoeff (a d : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k)
      Filter.atTop (nhds (a / (1 - r) + d * r / (1 - r) ^ 2)) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mpr (hasSum_arithGeomCoeff a d hr).tendsto_sum_nat

private lemma not_tendsto_arithGeomCoeff_zero {a d r : ℝ} (hr : r ∉ Set.Ioo (-1 : ℝ) 1)
    (had : a ≠ 0 ∨ d ≠ 0) :
    ¬ Filter.Tendsto (arithGeomCoeff a d r) Filter.atTop (nhds 0) := by
  have habs_r : 1 ≤ |r| := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hr
    rcases hr with hr_le | hr_ge
    · exact (by linarith : 1 ≤ -r).trans (le_abs_self (-r) |>.trans_eq (abs_neg r))
    · exact hr_ge.trans (le_abs_self r)
  have hex_pos : ∃ ε > 0, ∃ N : ℕ, ∀ k, N ≤ k → ε ≤ |arithGeomCoeff a d r k| := by
    by_cases hd : d = 0
    · have ha : a ≠ 0 := had.resolve_right (not_not.mpr hd)
      refine ⟨|a|, abs_pos.mpr ha, 0, fun k _ ↦ ?_⟩
      rw [hd, arithGeomCoeff_zero_diff, abs_mul, abs_pow]
      exact le_mul_of_one_le_right (abs_nonneg a) (one_le_pow₀ habs_r)
    · have hd_pos : 0 < |d| := abs_pos.mpr hd
      obtain ⟨N, hN⟩ := exists_nat_ge ((|a| + |d|) / |d|)
      refine ⟨|d|, hd_pos, N, fun k hk ↦ ?_⟩
      have hk_mul : |a| + |d| ≤ (k : ℝ) * |d| := by
        have hle : (|a| + |d|) / |d| ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
        exact (div_le_iff₀ hd_pos).mp hle
      have htri : |d| ≤ |a + (k : ℝ) * d| := by
        have hsub := abs_sub_abs_le_abs_sub ((k : ℝ) * d) (-a)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_neg, sub_neg_eq_add,
          add_comm _ a] at hsub
        linarith
      rw [arithGeomCoeff_def, abs_mul, abs_pow]
      exact htri.trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ habs_r))
  rcases hex_pos with ⟨ε, hε, N, hN⟩
  intro htend
  have hev := (Metric.tendsto_atTop.mp htend) ε hε
  rcases hev with ⟨M, hM⟩
  have hlt := hM (max N M) (le_max_right N M)
  rw [Real.dist_eq, sub_zero] at hlt
  exact not_lt_of_ge (hN (max N M) (le_max_left N M)) hlt

/-- For `r ∈ ℝ \ (-1, 1)` and `(a, d) ≠ (0, 0)`, the arithmetic-geometric series is not summable. -/
theorem not_summable_arithGeomCoeff {a d r : ℝ} (hr : r ∉ Set.Ioo (-1 : ℝ) 1)
    (had : a ≠ 0 ∨ d ≠ 0) :
    ¬ Summable (arithGeomCoeff a d r) :=
  fun hs ↦ not_tendsto_arithGeomCoeff_zero hr had hs.tendsto_atTop_zero

/-- For `r ∈ ℝ \ (-1, 1)` and `(a, d) ≠ (0, 0)`, the partial sums
`∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k` have no finite limit in `ℝ`. -/
theorem not_exists_tendsto_sum_range_arithGeomCoeff {a d r : ℝ}
    (hr : r ∉ Set.Ioo (-1 : ℝ) 1) (had : a ≠ 0 ∨ d ≠ 0) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hshift : Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 2), arithGeomCoeff a d r k) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hL
  have hdiff : Filter.Tendsto (fun n ↦ arithGeomCoeff a d r (n + 1)) Filter.atTop (nhds 0) := by
    have hsub := hshift.sub hL
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  exact not_tendsto_arithGeomCoeff_zero hr had ((Filter.tendsto_add_atTop_iff_nat 1).mp hdiff)

end ArithGeomReal

/-! ### Section 2.2: Full-History Arithmetic-Geometric Convolution Recurrence and Reduction -/

section ConvRecSemiring

variable {R : Type*} [Semiring R]

/-- Full-history arithmetic-geometric convolution recurrence:
`x (n + 1) = ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k)` for all `n : ℕ`. -/
def IsArithGeomConvRec (a d r : R) (x : ℕ → R) : Prop :=
  ∀ n, x (n + 1) = ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k)

/-- Definitional equality for `Papers.arxiv_1503_05301.IsArithGeomConvRec`. -/
theorem isArithGeomConvRec_def (a d r : R) (x : ℕ → R) :
    IsArithGeomConvRec a d r x =
      (∀ n, x (n + 1) = ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k)) := by
  rfl

@[grind =]
theorem isArithGeomConvRec_iff {a d r : R} {x : ℕ → R} :
    IsArithGeomConvRec a d r x ↔
      ∀ n, x (n + 1) = ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k) :=
  Iff.rfl

/-- Canonical sequence generated from initial value `x₀` by the full-history arithmetic-geometric
convolution recurrence. -/
def arithGeomConvSeq (a d r x₀ : R) : ℕ → R
  | 0 => x₀
  | n + 1 =>
    ∑ k ∈ Finset.range (n + 1),
      arithGeomCoeff a d r k * arithGeomConvSeq a d r x₀ (n - k)
decreasing_by
  exact Nat.lt_succ_of_le (Nat.sub_le n k)

/-- Recursive unfolding equation for `Papers.arxiv_1503_05301.arithGeomConvSeq`. -/
theorem arithGeomConvSeq_def (a d r x₀ : R) (n : ℕ) :
    arithGeomConvSeq a d r x₀ n = match n with
      | 0 => x₀
      | m + 1 =>
        ∑ k ∈ Finset.range (m + 1),
          arithGeomCoeff a d r k * arithGeomConvSeq a d r x₀ (m - k) := by
  cases n <;> rw [arithGeomConvSeq]

@[simp, grind =]
theorem arithGeomConvSeq_zero (a d r x₀ : R) :
    arithGeomConvSeq a d r x₀ 0 = x₀ := by
  rw [arithGeomConvSeq]

@[simp, grind =]
theorem arithGeomConvSeq_succ (a d r x₀ : R) (n : ℕ) :
    arithGeomConvSeq a d r x₀ (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        arithGeomCoeff a d r k * arithGeomConvSeq a d r x₀ (n - k) := by
  rw [arithGeomConvSeq]

/-- `arithGeomConvSeq a d r x₀` satisfies `IsArithGeomConvRec a d r`. -/
theorem isArithGeomConvRec_arithGeomConvSeq (a d r x₀ : R) :
    IsArithGeomConvRec a d r (arithGeomConvSeq a d r x₀) :=
  arithGeomConvSeq_succ a d r x₀

/-- Existence and uniqueness characterization: a sequence `x` satisfies `IsArithGeomConvRec a d r x`
if and only if `x = arithGeomConvSeq a d r (x 0)`. -/
theorem isArithGeomConvRec_iff_eq_arithGeomConvSeq {a d r : R} {x : ℕ → R} :
    IsArithGeomConvRec a d r x ↔ x = arithGeomConvSeq a d r (x 0) := by
  constructor
  · intro hx
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
        rw [hx m, arithGeomConvSeq_succ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ih (m - k) (Nat.lt_succ_of_le (Nat.sub_le m k))]
  · intro h
    rw [h]
    exact isArithGeomConvRec_arithGeomConvSeq a d r (x 0)

end ConvRecSemiring

section ConvRecCommRing

variable {R : Type*} [CommRing R]

/-- Second-term multiplier `B = a ^ 2 + (a + d) * r` for an arithmetic-geometric convolution
recurrence (`x 2 = B * x 0`). -/
def arithGeomB (a d r : R) : R :=
  a ^ 2 + (a + d) * r

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomB`. -/
@[grind =]
theorem arithGeomB_def (a d r : R) : arithGeomB a d r = a ^ 2 + (a + d) * r := by rfl

@[simp, grind =]
theorem arithGeomB_zero_ratio (a d : R) : arithGeomB a d 0 = a ^ 2 := by simp [arithGeomB]

@[simp, grind =]
theorem arithGeomB_one_ratio (a d : R) : arithGeomB a d 1 = a ^ 2 + (a + d) := by simp [arithGeomB]

@[simp, grind =]
theorem arithGeomB_zero_diff (a r : R) : arithGeomB a 0 r = a ^ 2 + a * r := by simp [arithGeomB]

/-- First-lag coefficient `P = a + 2 * r` of the reduced order-two recurrence
`x (n + 1) = P * x n + Q * x (n - 1)`. -/
def arithGeomP (a r : R) : R := a + 2 * r

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomP`. -/
@[grind =]
theorem arithGeomP_def (a r : R) : arithGeomP a r = a + 2 * r := by rfl

@[simp, grind =]
theorem arithGeomP_zero_right (a : R) : arithGeomP a 0 = a := by simp [arithGeomP]

@[simp, grind =]
theorem arithGeomP_one_right (a : R) : arithGeomP a 1 = a + 2 := by simp [arithGeomP]

/-- Second-lag coefficient `Q = -(r ^ 2 + (a - d) * r)` of the reduced order-two recurrence
`x (n + 1) = P * x n + Q * x (n - 1)`. -/
def arithGeomQ (a d r : R) : R := -(r ^ 2 + (a - d) * r)

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomQ`. -/
@[grind =]
theorem arithGeomQ_def (a d r : R) : arithGeomQ a d r = -(r ^ 2 + (a - d) * r) := by rfl

@[simp, grind =]
theorem arithGeomQ_zero_ratio (a d : R) : arithGeomQ a d 0 = 0 := by simp [arithGeomQ]

@[simp, grind =]
theorem arithGeomQ_one_ratio (a d : R) : arithGeomQ a d 1 = -(1 + (a - d)) := by simp [arithGeomQ]

@[simp, grind =]
theorem arithGeomQ_zero_diff (a r : R) : arithGeomQ a 0 r = -(r ^ 2 + a * r) := by simp [arithGeomQ]

/-- Characteristic discriminant `Δ = a ^ 2 + 4 * d * r` of the reduced order-two recurrence
`X ^ 2 - P * X - Q`. -/
def arithGeomDisc (a d r : R) : R := a ^ 2 + 4 * d * r

/-- Definitional formula for `Papers.arxiv_1503_05301.arithGeomDisc`. -/
@[grind =]
theorem arithGeomDisc_def (a d r : R) : arithGeomDisc a d r = a ^ 2 + 4 * d * r := by rfl

@[simp, grind =]
theorem arithGeomDisc_zero_diff (a r : R) : arithGeomDisc a 0 r = a ^ 2 := by simp [arithGeomDisc]

@[simp, grind =]
theorem arithGeomDisc_zero_ratio (a d : R) : arithGeomDisc a d 0 = a ^ 2 := by simp [arithGeomDisc]

@[simp, grind =]
theorem arithGeomDisc_one_ratio (a d : R) : arithGeomDisc a d 1 = a ^ 2 + 4 * d := by
  simp [arithGeomDisc]

/-- Exact algebraic cancellation `P ^ 2 + 4 * Q = a ^ 2 + 4 * d * r` for the characteristic
discriminant of the reduced order-two recurrence. -/
@[simp, grind =]
theorem arithGeomP_sq_add_four_mul_arithGeomQ (a d r : R) :
    arithGeomP a r ^ 2 + 4 * arithGeomQ a d r = arithGeomDisc a d r := by
  rw [arithGeomP_def, arithGeomQ_def, arithGeomDisc_def]
  ring

/-- First term `x 1 = a * x 0` of any sequence satisfying `IsArithGeomConvRec a d r x`. -/
theorem IsArithGeomConvRec.apply_one {a d r : R} {x : ℕ → R}
    (h : IsArithGeomConvRec a d r x) :
    x 1 = a * x 0 := by
  simpa using h 0

/-- Second term `x 2 = arithGeomB a d r * x 0` of any sequence satisfying
`IsArithGeomConvRec a d r x`. -/
theorem IsArithGeomConvRec.apply_two {a d r : R} {x : ℕ → R}
    (h : IsArithGeomConvRec a d r x) :
    x 2 = arithGeomB a d r * x 0 := by
  have h1 := h 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, arithGeomCoeff_zero, Nat.sub_self, arithGeomCoeff_one,
    h.apply_one] at h1
  rw [h1, arithGeomB_def]
  ring

/-- Third term `x 3 = (B * P + a * Q) * x 0` of any sequence satisfying
`IsArithGeomConvRec a d r x`. -/
theorem IsArithGeomConvRec.apply_three {a d r : R} {x : ℕ → R}
    (h : IsArithGeomConvRec a d r x) :
    x 3 = (arithGeomB a d r * arithGeomP a r + a * arithGeomQ a d r) * x 0 := by
  have h2 := h 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [Nat.sub_zero, Nat.sub_self, arithGeomCoeff_def, h.apply_one, h.apply_two,
    arithGeomB_def, arithGeomP_def, arithGeomQ_def, Nat.cast_ofNat] at h2 ⊢
  rw [h2]
  ring

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, g k = ∑ j ∈ Finset.range n, g (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih]

/-- First telescoping identity for `IsArithGeomConvRec`: for every `n ≥ 1`, subtracting `r * x n`
from `x (n + 1)` eliminates the `a`-linear geometric part of the tail and leaves
`a * x n + ∑ k ∈ Finset.Icc 1 n, d * r ^ k * x (n - k)`. -/
theorem IsArithGeomConvRec.sub_mul_eq {a d r : R} {x : ℕ → R}
    (h : IsArithGeomConvRec a d r x) {n : ℕ} (hn : 1 ≤ n) :
    x (n + 1) - r * x n = a * x n + ∑ k ∈ Finset.Icc 1 n, d * r ^ k * x (n - k) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hm1 := h (m + 1)
    have hm := h m
    rw [Finset.sum_range_succ'] at hm1
    simp only [Nat.sub_zero, arithGeomCoeff_zero, Nat.succ_sub_succ_eq_sub] at hm1
    have hdiff :
        (∑ j ∈ Finset.range (m + 1), arithGeomCoeff a d r (j + 1) * x (m - j)) -
          r * (∑ j ∈ Finset.range (m + 1), arithGeomCoeff a d r j * x (m - j)) =
        ∑ j ∈ Finset.range (m + 1), d * r ^ (j + 1) * x (m - j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [arithGeomCoeff_def, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [sum_Icc_one_eq_sum_range]
    simp only [Nat.succ_sub_succ_eq_sub]
    calc
      x (m + 2) - r * x (m + 1)
        = (∑ j ∈ Finset.range (m + 1), arithGeomCoeff a d r (j + 1) * x (m - j) +
            a * x (m + 1)) -
          r * (∑ j ∈ Finset.range (m + 1), arithGeomCoeff a d r j * x (m - j)) := by
          rw [hm1, hm]
      _ = a * x (m + 1) +
          ((∑ j ∈ Finset.range (m + 1), arithGeomCoeff a d r (j + 1) * x (m - j)) -
            r * (∑ j ∈ Finset.range (m + 1), arithGeomCoeff a d r j * x (m - j))) := by
          ring
      _ = a * x (m + 1) + ∑ j ∈ Finset.range (m + 1), d * r ^ (j + 1) * x (m - j) := by
          rw [hdiff]

private lemma orderTwo_step_of_isArithGeomConvRec {a d r : R} {x : ℕ → R}
    (h : IsArithGeomConvRec a d r x) {n : ℕ} (hn : 2 ≤ n) :
    x (n + 1) = arithGeomP a r * x n + arithGeomQ a d r * x (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm⟩
  have hm : 1 ≤ m := by omega
  have h1 := h.sub_mul_eq (Nat.le_add_left 1 m)
  have h2 := h.sub_mul_eq hm
  rw [sum_Icc_one_eq_sum_range] at h1 h2
  rw [Finset.sum_range_succ'] at h1
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at h1
  have hscale :
      ∑ i ∈ Finset.range m, d * r ^ (i + 1 + 1) * x (m - (i + 1)) =
        r * ∑ i ∈ Finset.range m, d * r ^ (i + 1) * x (m - (i + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hscale] at h1
  rw [Nat.add_sub_cancel, arithGeomP_def, arithGeomQ_def]
  calc
    x (m + 1 + 1) = (x (m + 1 + 1) - r * x (m + 1)) + r * x (m + 1) := by ring
    _ = (a * x (m + 1) +
          (r * ∑ i ∈ Finset.range m, d * r ^ (i + 1) * x (m - (i + 1)) +
            d * r ^ (0 + 1) * x m)) + r * x (m + 1) := by rw [h1]
    _ = a * x (m + 1) + r * (a * x m +
          ∑ i ∈ Finset.range m, d * r ^ (i + 1) * x (m - (i + 1))) -
          r * a * x m + d * r ^ (0 + 1) * x m + r * x (m + 1) := by ring
    _ = a * x (m + 1) + r * (x (m + 1) - r * x m) -
          r * a * x m + d * r ^ (0 + 1) * x m + r * x (m + 1) := by rw [← h2]
    _ = (a + 2 * r) * x (m + 1) + -(r ^ 2 + (a - d) * r) * x m := by ring

/-- **Unconditional order-two reduction over any commutative ring.** A sequence `x : ℕ → R`
satisfies the full-history arithmetic-geometric convolution recurrence `IsArithGeomConvRec a d r x`
if and only if `x 1 = a * x 0`, `x 2 = arithGeomB a d r * x 0`, and `x` satisfies the homogeneous
second-order recurrence `x (n + 1) = arithGeomP a r * x n + arithGeomQ a d r * x (n - 1)` for every
`n ≥ 2`. -/
theorem isArithGeomConvRec_iff_orderTwo {a d r : R} {x : ℕ → R} :
    IsArithGeomConvRec a d r x ↔
      x 1 = a * x 0 ∧
      x 2 = arithGeomB a d r * x 0 ∧
      ∀ n, 2 ≤ n → x (n + 1) = arithGeomP a r * x n + arithGeomQ a d r * x (n - 1) := by
  constructor
  · intro h
    exact ⟨h.apply_one, h.apply_two, fun n hn ↦ orderTwo_step_of_isArithGeomConvRec h hn⟩
  · rintro ⟨hx1, hx2, hrec⟩
    rw [isArithGeomConvRec_iff_eq_arithGeomConvSeq]
    set y := arithGeomConvSeq a d r (x 0)
    have hy : IsArithGeomConvRec a d r y := isArithGeomConvRec_arithGeomConvSeq a d r (x 0)
    have hy0 : y 0 = x 0 := arithGeomConvSeq_zero a d r (x 0)
    have hy1 : y 1 = a * x 0 := by rw [hy.apply_one, hy0]
    have hy2 : y 2 = arithGeomB a d r * x 0 := by rw [hy.apply_two, hy0]
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | m
      · exact hy0.symm
      · exact hx1.trans hy1.symm
      · exact hx2.trans hy2.symm
      · have hm2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
        have hm1 : m + 2 - 1 = m + 1 := rfl
        rw [hrec (m + 2) hm2, orderTwo_step_of_isArithGeomConvRec hy hm2, hm1]
        rw [ih (m + 2) (Nat.lt_succ_self (m + 2)),
          ih (m + 1) (Nat.lt_trans (Nat.lt_succ_self (m + 1)) (Nat.lt_succ_self (m + 2)))]

/-- Initial-index defect of the reduced second-order recurrence: for any solution `x` of
`IsArithGeomConvRec a d r x`, `x 2 - (P * x 1 + Q * x 0) = r ^ 2 * x 0`. -/
theorem IsArithGeomConvRec.orderTwo_defect_at_one {a d r : R} {x : ℕ → R}
    (h : IsArithGeomConvRec a d r x) :
    x 2 - (arithGeomP a r * x 1 + arithGeomQ a d r * x 0) = r ^ 2 * x 0 := by
  rw [h.apply_one, h.apply_two, arithGeomB_def, arithGeomP_def, arithGeomQ_def]
  ring

/-- Over a commutative ring without zero divisors, the reduced second-order relation holds down to
`n = 1` (`x 2 = P * x 1 + Q * x 0`) if and only if `r = 0` or `x 0 = 0`. -/
theorem IsArithGeomConvRec.orderTwo_at_one_iff [NoZeroDivisors R] {a d r : R} {x : ℕ → R}
    (h : IsArithGeomConvRec a d r x) :
    x 2 = arithGeomP a r * x 1 + arithGeomQ a d r * x 0 ↔ r = 0 ∨ x 0 = 0 := by
  rw [← sub_eq_zero, h.orderTwo_defect_at_one, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)]

end ConvRecCommRing

/-! ### Canonical Benchmark Sanity Checks -/

/-- The positive integers `u n = n` (`n ≥ 1`) form a one-based arithmetic progression with `a = 1`
and `d = 1`. -/
example : IsArithProgOneBased (1 : ℤ) 1 (fun n : ℕ ↦ (n : ℤ)) := by
  rw [isArithProgOneBased_iff_closed]
  intro n _
  ring

/-- The powers `3, 9, 27, ...` (`u n = 3 ^ n` for `n ≥ 1`) form a one-based geometric progression
with first term `3` and common ratio `3`. -/
example : IsGeomProgOneBased (3 : ℤ) 3 (fun n : ℕ ↦ (3 : ℤ) ^ n) := by
  rw [isGeomProgOneBased_iff_closed]
  intro n hn
  have hexp : n - 1 + 1 = n := Nat.sub_add_cancel hn
  calc
    (3 : ℤ) ^ n = 3 ^ (n - 1 + 1) := by rw [hexp]
    _ = 3 * 3 ^ (n - 1) := by rw [pow_succ']

/-- Non-vacuity benchmark on `ℤ`: for `a = 1, d = 1, r = 1, x₀ = 1`, `arithGeomConvSeq` generates
`x 1 = 1, x 2 = 3, x 3 = 8` (even-index Fibonacci numbers) and exhibits a nonzero order-two defect
`x 2 - (P * x 1 + Q * x 0) = 1` at `n = 1`. -/
example :
    let x := arithGeomConvSeq (1 : ℤ) 1 1 1
    x 1 = 1 ∧ x 2 = 3 ∧ x 3 = 8 ∧
      x 2 - (arithGeomP 1 1 * x 1 + arithGeomQ 1 1 1 * x 0) = 1 := by
  intro x
  have hx : IsArithGeomConvRec (1 : ℤ) 1 1 x := isArithGeomConvRec_arithGeomConvSeq 1 1 1 1
  have hx0 : x 0 = 1 := arithGeomConvSeq_zero 1 1 1 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx.apply_one, hx0]; norm_num
  · rw [hx.apply_two, hx0, arithGeomB_def]; norm_num
  · rw [hx.apply_three, hx0, arithGeomB_def, arithGeomP_def, arithGeomQ_def]; norm_num
  · rw [hx.orderTwo_defect_at_one, hx0]; norm_num

/-- Sharpness witness for `not_summable_arithGeomCoeff`: when `a = 0` and `d = 0`,
`arithGeomCoeff 0 0 2` is summable even though `2 ∉ Set.Ioo (-1 : ℝ) 1`. -/
example : (2 : ℝ) ∉ Set.Ioo (-1 : ℝ) 1 ∧ Summable (arithGeomCoeff (0 : ℝ) 0 2) := by
  refine ⟨by simp, ?_⟩
  have hzero : arithGeomCoeff (0 : ℝ) 0 2 = 0 := by
    ext k
    simp [arithGeomCoeff_def]
  rw [hzero]
  exact summable_zero

end Papers.arxiv_1503_05301

end
