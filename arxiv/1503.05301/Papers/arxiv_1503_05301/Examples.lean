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

public import Papers.arxiv_1503_05301.MainTheorem
public import Papers.arxiv_1503_05301.SpecialSequences

/-!
# Classical Sequence Realizations: Fibonacci, Jacobsthal, Pell, and Balancing Numbers

This module formalizes under standard Lean axioms the classical sequence realizations, impossibility
theorems, explicit full-history sum recurrences, Diophantine bridges, and statement-discrepancy
checks from Section 2 of Jerico B. Bacani and Julius Fergy T. Rabago, *On Linear Recursive Sequences
with Coefficients in Arithmetic-Geometric Progressions* (`arXiv:1503.05301v1`, lines 376–431 and
458–469).

Specifically, every positive realization is deduced directly from the Binet characterizations
`Papers.arxiv_1503_05301.isArithGeomConvRec_real_iff_binet` and
`Papers.arxiv_1503_05301.isArithProgConvRec_real_iff_binet` together with the classical integer
sequences and Binet formulas in `SpecialSequences`:

1. **Fibonacci impossibility at `r = 1` and realizations at `r = 1 / 2` (lines 376–395)**:
   * No arithmetic-progression convolution recurrence (`r = 1`) realizes the Fibonacci sequence
     under any of the standard index conventions `F_{n - 1}`, `F_n` (full or tail `n ≥ 1`), or `F_{n
     + 1}`.
   * At `r = 1 / 2, a = 0, d = 5 / 2` with initial data `x 0 = 4 / 5`, the characteristic roots are
     `Real.goldenRatio` and `1 - Real.goldenRatio`, and `IsArithGeomConvRec 0 (5 / 2) (1 / 2) x`
     holds if and only if `x n = F_{n - 1}` for every `n ≥ 1`.
   * At `r = 1 / 2, a = 0, d = 9 / 2` with initial data `x 0 = 4 / 9`, the characteristic roots are
     `2` and `-1`, and `IsArithGeomConvRec 0 (9 / 2) (1 / 2) x` holds if and only if `x n = J_{n -
     1}` (`jacobsthal (n - 1)`) for every `n ≥ 1`.
2. **Pell numbers and Behera–Panda balancing numbers at `r = 1` (lines 398–430)**:
   * At `r = 1, a = 0, d = 2` with initial data `x 0 = 1 / 2`, the characteristic roots are
     `silverRatio = 1 + √2` and `silverConj = 1 - √2`, and `IsArithGeomConvRec 0 2 1 x` holds if and
     only if `x n = P_{n - 1}` (`pellNum (n - 1)`) for every `n ≥ 1`.
   * At `r = 1, a = 4, d = 4` with initial data `x 0 = 1 / 4`, the characteristic roots are
     `balancingRootPos = 3 + 2 * √2` and `balancingRootNeg = 3 - 2 * √2`, and `IsArithGeomConvRec 4
     4 1 x` holds if and only if `x n = B_n` (`balancingNum n`) for every `n ≥ 1`, bridging directly
     to the Behera–Panda Diophantine relation `IsBalancingPair`.
3. **Even-indexed Fibonacci sequence and initial-data scaling at `r = 1` (lines 458–468)**:
   * At `r = 1, a = 1, d = 1` (Eq. (21)), the characteristic roots are `(3 ± √5) / 2`; for `x 0 = 1`
     the unique solution for `n ≥ 1` is `F_{2 * n}` (Eq. (22)), while for `x 0 = 2` linearity scales
     every term to `2 * F_{2 * n}` rather than `F_{2 * n + 1}` (which admits no realization by
     `IsArithGeomConvRec 1 1 1` for any initial value `x 0`).

## Main declarations

* **Fibonacci `r = 1` impossibility and `r = 1 / 2` realization**:
  * `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib_pred`,
    `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib`,
    `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib_tail`,
    `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib_succ`: Cîrnu's `r = 1` impossibility
    across shifted and unshifted Fibonacci indexings.
  * `Papers.arxiv_1503_05301.arithGeomRootPos_fib`, `Papers.arxiv_1503_05301.arithGeomRootNeg_fib`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_fib_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_fib_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_fib_eq_nat_fib`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.fib_sum_eq`,
    `Papers.arxiv_1503_05301.printed_fib_last_term_counterexample`: Fibonacci realization at `(0, 5
    / 2, 1 / 2, 4 / 5)`, explicit sum recurrence, and printed last-term check.
* **Jacobsthal `r = 1 / 2` realization**:
  * `Papers.arxiv_1503_05301.arithGeomRootPos_jacobsthal`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_jacobsthal`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_jacobsthal_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_jacobsthal_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_jacobsthal_eq_nat`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.jacobsthal_sum_eq`,
    `Papers.arxiv_1503_05301.printed_jacobsthal_last_term_counterexample`: Jacobsthal realization at
    `(0, 9 / 2, 1 / 2, 4 / 9)`, explicit sum recurrence, and printed last-term check.
* **Pell and Behera–Panda balancing realizations at `r = 1`**:
  * `Papers.arxiv_1503_05301.arithGeomRootPos_pell`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_pell`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_pell_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_pell_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_pell_eq_nat`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.pell_sum_eq`,
    `Papers.arxiv_1503_05301.pell_printed_formula_and_sign_counterexample`: Pell realization at `(0,
    2, 1, 1 / 2)`, explicit sum recurrence, and printed formula/sign check.
  * `Papers.arxiv_1503_05301.arithGeomRootPos_balancing`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_balancing`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_balancing_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_balancing_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_balancing_eq_nat`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.balancing_sum_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_balancing_isBalancingPair`,
    `Papers.arxiv_1503_05301.balancing_printed_shift_counterexample`: balancing number realization
    at `(4, 4, 1, 1 / 4)`, Diophantine bridge, and printed exponent-shift check.
* **Even-indexed Fibonacci realization and initial-data scaling**:
  * `Papers.arxiv_1503_05301.arithGeomRootPos_even_fib`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_even_fib`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_even_fib_rec_iff`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_even_fib_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_even_fib_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_even_fib_eq_nat`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_even_fib_two_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_even_fib_two_eq`,
    `Papers.arxiv_1503_05301.even_fib_init_two_not_odd_fib`,
    `Papers.arxiv_1503_05301.not_exists_isArithGeomConvRec_odd_fib`: even-index Fibonacci
    realization for Eq. (21) and Eq. (22), `x 0 = 2` scaling, and odd-index impossibility.

## Source correspondence

* Section 2 (`arXiv:1503.05301v1`, lines 376–431 and 458–469):
  * Fibonacci `r = 1` non-existence and `r = 1 / 2` realization (lines 376–385):
    `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib_pred`,
    `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib`,
    `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib_tail`,
    `Papers.arxiv_1503_05301.not_isArithGeomConvRec_one_fib_succ`,
    `Papers.arxiv_1503_05301.arithGeomRootPos_fib`, `Papers.arxiv_1503_05301.arithGeomRootNeg_fib`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_fib_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_fib_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_fib_eq_nat_fib`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.fib_sum_eq`.
  * Jacobsthal `r = 1 / 2` realization (lines 387–395):
    `Papers.arxiv_1503_05301.arithGeomRootPos_jacobsthal`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_jacobsthal`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_jacobsthal_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_jacobsthal_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_jacobsthal_eq_nat`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.jacobsthal_sum_eq`.
  * Pell `r = 1` realization (lines 398–410): `Papers.arxiv_1503_05301.arithGeomRootPos_pell`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_pell`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_pell_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_pell_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_pell_eq_nat`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.pell_sum_eq`.
  * Behera–Panda balancing `r = 1` realization (lines 411–430):
    `Papers.arxiv_1503_05301.arithGeomRootPos_balancing`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_balancing`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_balancing_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_balancing_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_balancing_eq_nat`,
    `Papers.arxiv_1503_05301.IsArithGeomConvRec.balancing_sum_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_balancing_isBalancingPair`.
  * Even-indexed Fibonacci specialization Eq. (21) and Eq. (22) (lines 458–468):
    `Papers.arxiv_1503_05301.arithGeomRootPos_even_fib`,
    `Papers.arxiv_1503_05301.arithGeomRootNeg_even_fib`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_even_fib_rec_iff`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_even_fib_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_even_fib_eq`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_even_fib_eq_nat`,
    `Papers.arxiv_1503_05301.isArithGeomConvRec_even_fib_two_iff`,
    `Papers.arxiv_1503_05301.arithGeomConvSeq_even_fib_two_eq`.

## Formalization notes

Four minor printed-formula discrepancies in the examples of Section 2 of `arXiv:1503.05301v1` are
documented with explicit counterexamples alongside the repaired statements:
* On lines 379 and 389 (`a = 0, r = 1 / 2`), the `k`-th convolution weight is `(k * d) * (1 / 2) ^ k
  = c * k / 2 ^ (k + 1)` (`c ∈ {5, 9}`), whereas the last displayed term omits `(1 / 2) ^ n` and
  writes `(c * n / 2) * x_0`; at `n = 2`, the printed two-term sum equals `4 ≠ 1 = x 3`
  (`Papers.arxiv_1503_05301.printed_fib_last_term_counterexample`,
  `Papers.arxiv_1503_05301.printed_jacobsthal_last_term_counterexample`), while
  `Papers.arxiv_1503_05301.IsArithGeomConvRec.fib_sum_eq` and
  `Papers.arxiv_1503_05301.IsArithGeomConvRec.jacobsthal_sum_eq` state the exact `1 / 2 ^ (k + 1)`
  weights.
* On lines 402 and 408–410, the Pell recurrence satisfies `x 4 = 2 * x 3 + x 2` rather than the
  printed `2 * x 3 - x 2`, and the silver-ratio Binet formula uses `silverRatio = 1 + √2`,
  `silverConj = 1 - √2`, and denominator `2 * √2` rather than `σ = (1 + √2) / 2` and `√2`
  (`Papers.arxiv_1503_05301.pell_printed_formula_and_sign_counterexample`).
* On lines 425–427 (`a = d = 4, r = 1, x 0 = 1 / 4`), because `x 1 = 1 = B_1` and `x 2 = 6 = B_2`
  and `x 0 * (B - a * λ_{2,1}) = λ_{1,2}`, the solution is `x n = B_n = (λ_1 ^ n - λ_2 ^ n) / (λ_1 -
  λ_2)` without the `- 1` exponent shift printed on line 425
  (`Papers.arxiv_1503_05301.balancing_printed_shift_counterexample`).
* On line 467 (`a = d = r = 1`), replacing `x 0 = 1` by `x 0 = 2` scales the linear recurrence Eq.
  (21) to `x n = 2 * F_{2 * n}` (`x 1 = 2 = F_3`, `x 2 = 6 ≠ 5 = F_5`), and no initial datum `x 0`
  yields `F_{2 * n + 1}` for all `n ≥ 2` (`Papers.arxiv_1503_05301.even_fib_init_two_not_odd_fib`,
  `Papers.arxiv_1503_05301.not_exists_isArithGeomConvRec_odd_fib`).
-/

public section

namespace Papers.arxiv_1503_05301

/-! ### 1. Fibonacci Impossibility at `r = 1`, Fibonacci at `r = 1 / 2`, and Jacobsthal -/

section FibonacciImpossibility

/-- No arithmetic-progression convolution recurrence (`r = 1`) realizes the shifted Fibonacci
sequence `x n = F_{n - 1}` for `n ≥ 1`, regardless of the parameters `a, d : ℝ` and initial value
`x 0`. -/
theorem not_isArithGeomConvRec_one_fib_pred (a d : ℝ) (x : ℕ → ℝ)
    (hx : ∀ n, 1 ≤ n → x n = (Nat.fib (n - 1) : ℝ)) :
    ¬ IsArithGeomConvRec a d 1 x := by
  intro hrec
  obtain ⟨hx1, hx2, hstep⟩ := isArithGeomConvRec_iff_orderTwo.mp hrec
  have h1 : x 1 = 0 := by rw [hx 1 le_rfl]; norm_num
  have h2 : x 2 = 1 := by rw [hx 2 (by decide)]; norm_num
  have h3 : x 3 = 1 := by rw [hx 3 (by decide)]; norm_num
  have hs2 := hstep 2 le_rfl
  rw [arithGeomB_one_ratio] at hx2
  rw [arithGeomP_one_right, arithGeomQ_one_ratio, h1, h2, h3] at hs2
  rw [h1] at hx1
  rw [h2] at hx2
  have ha : a = -1 := by linarith
  rw [ha] at hx1
  have hx0 : x 0 = 0 := by linarith
  rw [hx0, mul_zero] at hx2
  norm_num at hx2

/-- No arithmetic-progression convolution recurrence (`r = 1`) realizes the Fibonacci sequence
`x n = F_n` on `n ≥ 1`, regardless of the parameters `a, d : ℝ` and initial value `x 0`. -/
theorem not_isArithGeomConvRec_one_fib_tail (a d : ℝ) (x : ℕ → ℝ)
    (hx : ∀ n, 1 ≤ n → x n = (Nat.fib n : ℝ)) :
    ¬ IsArithGeomConvRec a d 1 x := by
  intro hrec
  obtain ⟨hx1, hx2, hstep⟩ := isArithGeomConvRec_iff_orderTwo.mp hrec
  have h1 : x 1 = 1 := by rw [hx 1 le_rfl]; norm_num
  have h2 : x 2 = 1 := by rw [hx 2 (by decide)]; norm_num
  have h3 : x 3 = 2 := by rw [hx 3 (by decide)]; norm_num
  have h4 : x 4 = 3 := by rw [hx 4 (by decide)]; norm_num
  have hs2 := hstep 2 le_rfl
  have hs3 := hstep 3 (by decide)
  rw [arithGeomB_one_ratio, h2] at hx2
  rw [h1] at hx1
  rw [arithGeomP_one_right, arithGeomQ_one_ratio, h1, h2, h3] at hs2
  rw [arithGeomP_one_right, arithGeomQ_one_ratio, h2, h3, h4] at hs3
  nlinarith

/-- The standard Fibonacci sequence `n ↦ (Nat.fib n : ℝ)` cannot satisfy
`IsArithGeomConvRec a d 1` for any `a, d : ℝ`. -/
theorem not_isArithGeomConvRec_one_fib (a d : ℝ) :
    ¬ IsArithGeomConvRec a d 1 (fun n ↦ (Nat.fib n : ℝ)) :=
  not_isArithGeomConvRec_one_fib_tail a d _ (fun _ _ ↦ rfl)

/-- No arithmetic-progression convolution recurrence (`r = 1`) realizes the forward-shifted
Fibonacci sequence `x n = F_{n + 1}` for `n ≥ 1`, regardless of `a, d : ℝ` and `x 0`. -/
theorem not_isArithGeomConvRec_one_fib_succ (a d : ℝ) (x : ℕ → ℝ)
    (hx : ∀ n, 1 ≤ n → x n = (Nat.fib (n + 1) : ℝ)) :
    ¬ IsArithGeomConvRec a d 1 x := by
  intro hrec
  obtain ⟨hx1, hx2, hstep⟩ := isArithGeomConvRec_iff_orderTwo.mp hrec
  have h1 : x 1 = 1 := by rw [hx 1 le_rfl]; norm_num
  have h2 : x 2 = 2 := by rw [hx 2 (by decide)]; norm_num
  have h3 : x 3 = 3 := by rw [hx 3 (by decide)]; norm_num
  have h4 : x 4 = 5 := by rw [hx 4 (by decide)]; norm_num
  have hs2 := hstep 2 le_rfl
  have hs3 := hstep 3 (by decide)
  rw [arithGeomB_one_ratio, h2] at hx2
  rw [h1] at hx1
  rw [arithGeomP_one_right, arithGeomQ_one_ratio, h1, h2, h3] at hs2
  rw [arithGeomP_one_right, arithGeomQ_one_ratio, h2, h3, h4] at hs3
  nlinarith

end FibonacciImpossibility

section ZeroInitSumHelper

private lemma sum_Icc_one_eq_sum_range_succ (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), g k = ∑ j ∈ Finset.range (m + 1), g (j + 1) := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (d + 1)), Finset.sum_range_succ, ih]

private lemma isArithGeomConvRec_zero_half_sum_eq {c : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec (0 : ℝ) (c / 2) (1 / 2) x) {n : ℕ} (hn : 1 ≤ n) :
    x (n + 1) = ∑ k ∈ Finset.Icc 1 n, (c * (k : ℝ) / 2 ^ (k + 1)) * x (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [isArithGeomConvRec_iff.mp hx (m + 1), Finset.sum_range_succ', arithGeomCoeff_zero,
    zero_mul, add_zero, sum_Icc_one_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  rw [arithGeomCoeff_def, div_pow, one_pow, pow_succ]
  field_simp [hpow]
  ring

end ZeroInitSumHelper

section FibonacciHalf

/-- Upper characteristic root `arithGeomRootPos 0 (5 / 2) (1 / 2) = φ` for the Fibonacci
arithmetic-geometric convolution recurrence (`r = 1 / 2, a = 0, d = 5 / 2`). -/
theorem arithGeomRootPos_fib :
    arithGeomRootPos 0 (5 / 2) (1 / 2) = Real.goldenRatio := by
  have hdisc : arithGeomDisc (0 : ℝ) (5 / 2) (1 / 2) = 5 := by
    rw [arithGeomDisc_def]; norm_num
  have hP : arithGeomP (0 : ℝ) (1 / 2) = 1 := by
    rw [arithGeomP_def]; norm_num
  rw [arithGeomRootPos_def, hP, hdisc]

/-- Lower characteristic root `arithGeomRootNeg 0 (5 / 2) (1 / 2) = 1 - φ` for the Fibonacci
arithmetic-geometric convolution recurrence (`r = 1 / 2, a = 0, d = 5 / 2`). -/
theorem arithGeomRootNeg_fib :
    arithGeomRootNeg 0 (5 / 2) (1 / 2) = 1 - Real.goldenRatio := by
  have hdisc : arithGeomDisc (0 : ℝ) (5 / 2) (1 / 2) = 5 := by
    rw [arithGeomDisc_def]; norm_num
  have hP : arithGeomP (0 : ℝ) (1 / 2) = 1 := by
    rw [arithGeomP_def]; norm_num
  rw [arithGeomRootNeg_def, hP, hdisc, Real.one_sub_goldenConj]

/-- Characterization of the Fibonacci realization at `r = 1 / 2, a = 0, d = 5 / 2`: a sequence
`x : ℕ → ℝ` with `x 0 = 4 / 5` satisfies `IsArithGeomConvRec 0 (5 / 2) (1 / 2) x` if and only if
`x n = (Nat.fib (n - 1) : ℝ)` for every `n ≥ 1`. -/
theorem isArithGeomConvRec_fib_iff {x : ℕ → ℝ} (hx₀ : x 0 = 4 / 5) :
    IsArithGeomConvRec 0 (5 / 2) (1 / 2) x ↔
      ∀ n, 1 ≤ n → x n = (Nat.fib (n - 1) : ℝ) := by
  have hΔ : 0 < arithGeomDisc (0 : ℝ) (5 / 2) (1 / 2) := by
    rw [arithGeomDisc_def]; norm_num
  rw [isArithGeomConvRec_real_iff_binet hΔ]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hB : arithGeomB (0 : ℝ) (5 / 2) (1 / 2) = 5 / 4 := by
    rw [arithGeomB_def]; norm_num
  have hdiff : Real.goldenRatio - (1 - Real.goldenRatio) = √5 := by
    rw [Real.one_sub_goldenConj, Real.goldenRatio_sub_goldenConj]
  have hbinet :
      arithGeomBinet (x 0) 0 (5 / 2) (1 / 2)
          (arithGeomRootPos 0 (5 / 2) (1 / 2)) (arithGeomRootNeg 0 (5 / 2) (1 / 2)) n =
        (Nat.fib (n - 1) : ℝ) := by
    rw [arithGeomRootPos_fib, arithGeomRootNeg_fib, arithGeomBinet_def, hx₀, hB, hdiff,
      Real.one_sub_goldenConj, Real.coe_fib_eq]
    ring
  rw [hbinet]

/-- Canonical Fibonacci sequence evaluation in `ℝ`: for every `n ≥ 1`,
`arithGeomConvSeq 0 (5 / 2) (1 / 2) (4 / 5) n = (Nat.fib (n - 1) : ℝ)`. -/
theorem arithGeomConvSeq_fib_eq_nat_fib {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (0 : ℝ) (5 / 2) (1 / 2) (4 / 5) n = (Nat.fib (n - 1) : ℝ) :=
  (isArithGeomConvRec_fib_iff (arithGeomConvSeq_zero 0 (5 / 2) (1 / 2) (4 / 5))).mp
    (isArithGeomConvRec_arithGeomConvSeq 0 (5 / 2) (1 / 2) (4 / 5)) n hn

/-- Golden-ratio Binet closed form `(φ ^ (n - 1) - (1 - φ) ^ (n - 1)) / √5` for
`arithGeomConvSeq 0 (5 / 2) (1 / 2) (4 / 5) n` (`n ≥ 1`). -/
theorem arithGeomConvSeq_fib_eq {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (0 : ℝ) (5 / 2) (1 / 2) (4 / 5) n =
      (Real.goldenRatio ^ (n - 1) - (1 - Real.goldenRatio) ^ (n - 1)) / √5 := by
  rw [arithGeomConvSeq_fib_eq_nat_fib hn, Real.coe_fib_eq, ← Real.one_sub_goldenConj]

/-- Explicit positive-lag convolution recurrence for the Fibonacci specialization
`(a, d, r) = (0, 5 / 2, 1 / 2)`: for every `n ≥ 1`,
`x (n + 1) = ∑ k ∈ Finset.Icc 1 n, (5 * k / 2 ^ (k + 1)) * x (n - k)`. -/
theorem IsArithGeomConvRec.fib_sum_eq {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec (0 : ℝ) (5 / 2) (1 / 2) x) {n : ℕ} (hn : 1 ≤ n) :
    x (n + 1) = ∑ k ∈ Finset.Icc 1 n, (5 * (k : ℝ) / 2 ^ (k + 1)) * x (n - k) :=
  isArithGeomConvRec_zero_half_sum_eq hx hn

/-- Discrepancy witness for the unscaled last term `(5 * n / 2) * x 0` printed in the Fibonacci
recurrence display: on `x := arithGeomConvSeq 0 (5 / 2) (1 / 2) (4 / 5)` at `n = 2`, `x 3 = 1 =
F_2` whereas `(5 / 4) * x 1 + (5 * 2 / 2) * x 0 = 4 ≠ x 3`. -/
theorem printed_fib_last_term_counterexample :
    let x := arithGeomConvSeq (0 : ℝ) (5 / 2) (1 / 2) (4 / 5)
    x 3 = 1 ∧
      (Nat.fib 2 : ℝ) = 1 ∧
      (5 / 4 : ℝ) * x 1 + (5 * 2 / 2 : ℝ) * x 0 = 4 ∧
      (5 / 4 : ℝ) * x 1 + (5 * 2 / 2 : ℝ) * x 0 ≠ x 3 := by
  intro x
  have hx0 : x 0 = 4 / 5 := arithGeomConvSeq_zero 0 (5 / 2) (1 / 2) (4 / 5)
  have hx1 : x 1 = 0 := by
    dsimp only [x]
    rw [arithGeomConvSeq_fib_eq_nat_fib (le_rfl : 1 ≤ 1)]; norm_num
  have hx3 : x 3 = 1 := by
    dsimp only [x]
    rw [arithGeomConvSeq_fib_eq_nat_fib (by decide : 1 ≤ 3)]; norm_num
  have hsum : (5 / 4 : ℝ) * x 1 + (5 * 2 / 2 : ℝ) * x 0 = 4 := by
    rw [hx0, hx1]; norm_num
  refine ⟨hx3, by norm_num, hsum, ?_⟩
  rw [hsum, hx3]; norm_num

end FibonacciHalf

section JacobsthalHalf

private lemma sqrt_disc_jacobsthal :
    √(arithGeomDisc (0 : ℝ) (9 / 2) (1 / 2)) = 3 := by
  rw [arithGeomDisc_def, show (0 : ℝ) ^ 2 + 4 * (9 / 2) * (1 / 2) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Upper characteristic root `arithGeomRootPos 0 (9 / 2) (1 / 2) = 2` for the Jacobsthal
arithmetic-geometric convolution recurrence (`r = 1 / 2, a = 0, d = 9 / 2`). -/
theorem arithGeomRootPos_jacobsthal :
    arithGeomRootPos 0 (9 / 2) (1 / 2) = 2 := by
  rw [arithGeomRootPos_def, arithGeomP_def, sqrt_disc_jacobsthal]
  norm_num

/-- Lower characteristic root `arithGeomRootNeg 0 (9 / 2) (1 / 2) = -1` for the Jacobsthal
arithmetic-geometric convolution recurrence (`r = 1 / 2, a = 0, d = 9 / 2`). -/
theorem arithGeomRootNeg_jacobsthal :
    arithGeomRootNeg 0 (9 / 2) (1 / 2) = -1 := by
  rw [arithGeomRootNeg_def, arithGeomP_def, sqrt_disc_jacobsthal]
  norm_num

/-- Characterization of the Jacobsthal realization at `r = 1 / 2, a = 0, d = 9 / 2`: a sequence
`x : ℕ → ℝ` with `x 0 = 4 / 9` satisfies `IsArithGeomConvRec 0 (9 / 2) (1 / 2) x` if and only if
`x n = (jacobsthal (n - 1) : ℝ)` for every `n ≥ 1`. -/
theorem isArithGeomConvRec_jacobsthal_iff {x : ℕ → ℝ} (hx₀ : x 0 = 4 / 9) :
    IsArithGeomConvRec 0 (9 / 2) (1 / 2) x ↔
      ∀ n, 1 ≤ n → x n = (jacobsthal (n - 1) : ℝ) := by
  have hΔ : 0 < arithGeomDisc (0 : ℝ) (9 / 2) (1 / 2) := by
    rw [arithGeomDisc_def]; norm_num
  rw [isArithGeomConvRec_real_iff_binet hΔ]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hB : arithGeomB (0 : ℝ) (9 / 2) (1 / 2) = 9 / 4 := by
    rw [arithGeomB_def]; norm_num
  have hbinet :
      arithGeomBinet (x 0) 0 (9 / 2) (1 / 2)
          (arithGeomRootPos 0 (9 / 2) (1 / 2)) (arithGeomRootNeg 0 (9 / 2) (1 / 2)) n =
        (jacobsthal (n - 1) : ℝ) := by
    rw [arithGeomRootPos_jacobsthal, arithGeomRootNeg_jacobsthal, arithGeomBinet_def, hx₀, hB,
      cast_jacobsthal_real]
    ring
  rw [hbinet]

/-- Canonical Jacobsthal sequence evaluation in `ℝ`: for every `n ≥ 1`,
`arithGeomConvSeq 0 (9 / 2) (1 / 2) (4 / 9) n = (jacobsthal (n - 1) : ℝ)`. -/
theorem arithGeomConvSeq_jacobsthal_eq_nat {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (0 : ℝ) (9 / 2) (1 / 2) (4 / 9) n = (jacobsthal (n - 1) : ℝ) :=
  (isArithGeomConvRec_jacobsthal_iff (arithGeomConvSeq_zero 0 (9 / 2) (1 / 2) (4 / 9))).mp
    (isArithGeomConvRec_arithGeomConvSeq 0 (9 / 2) (1 / 2) (4 / 9)) n hn

/-- Closed-form Binet identity `(2 ^ (n - 1) - (-1) ^ (n - 1)) / 3` for
`arithGeomConvSeq 0 (9 / 2) (1 / 2) (4 / 9) n` (`n ≥ 1`). -/
theorem arithGeomConvSeq_jacobsthal_eq {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (0 : ℝ) (9 / 2) (1 / 2) (4 / 9) n =
      (2 ^ (n - 1) - (-1 : ℝ) ^ (n - 1)) / 3 := by
  rw [arithGeomConvSeq_jacobsthal_eq_nat hn, cast_jacobsthal_real]

/-- Explicit positive-lag convolution recurrence for the Jacobsthal specialization
`(a, d, r) = (0, 9 / 2, 1 / 2)`: for every `n ≥ 1`,
`x (n + 1) = ∑ k ∈ Finset.Icc 1 n, (9 * k / 2 ^ (k + 1)) * x (n - k)`. -/
theorem IsArithGeomConvRec.jacobsthal_sum_eq {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec (0 : ℝ) (9 / 2) (1 / 2) x) {n : ℕ} (hn : 1 ≤ n) :
    x (n + 1) = ∑ k ∈ Finset.Icc 1 n, (9 * (k : ℝ) / 2 ^ (k + 1)) * x (n - k) :=
  isArithGeomConvRec_zero_half_sum_eq hx hn

/-- Discrepancy witness for the unscaled last term `(9 * n / 2) * x 0` printed in the Jacobsthal
recurrence display: on `x := arithGeomConvSeq 0 (9 / 2) (1 / 2) (4 / 9)` at `n = 2`, `x 3 = 1 =
J_2` whereas `(9 / 4) * x 1 + (9 * 2 / 2) * x 0 = 4 ≠ x 3`. -/
theorem printed_jacobsthal_last_term_counterexample :
    let x := arithGeomConvSeq (0 : ℝ) (9 / 2) (1 / 2) (4 / 9)
    x 3 = 1 ∧
      (jacobsthal 2 : ℝ) = 1 ∧
      (9 / 4 : ℝ) * x 1 + (9 * 2 / 2 : ℝ) * x 0 = 4 ∧
      (9 / 4 : ℝ) * x 1 + (9 * 2 / 2 : ℝ) * x 0 ≠ x 3 := by
  intro x
  have hx0 : x 0 = 4 / 9 := arithGeomConvSeq_zero 0 (9 / 2) (1 / 2) (4 / 9)
  have hx1 : x 1 = 0 := by
    dsimp only [x]
    rw [arithGeomConvSeq_jacobsthal_eq_nat (le_rfl : 1 ≤ 1), Nat.sub_self, jacobsthal_zero]
    norm_num
  have hj2 : (jacobsthal 2 : ℝ) = 1 := by
    rw [jacobsthal_two]; norm_num
  have hx3 : x 3 = 1 := by
    dsimp only [x]
    rw [arithGeomConvSeq_jacobsthal_eq_nat (by decide : 1 ≤ 3)]
    exact hj2
  have hsum : (9 / 4 : ℝ) * x 1 + (9 * 2 / 2 : ℝ) * x 0 = 4 := by
    rw [hx0, hx1]; norm_num
  refine ⟨hx3, hj2, hsum, ?_⟩
  rw [hsum, hx3]; norm_num

end JacobsthalHalf

/-! ### 2. Pell Numbers and Behera–Panda Balancing Numbers at `r = 1` -/

section PellRealization

private lemma sqrt_eight_eq : √((0 : ℝ) ^ 2 + 4 * 2) = 2 * √2 := by
  rw [show (0 : ℝ) ^ 2 + 4 * 2 = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Upper characteristic root `arithGeomRootPos 0 2 1 = silverRatio` (`1 + √2`) for the Pell
arithmetic-progression convolution recurrence (`r = 1, a = 0, d = 2`). -/
theorem arithGeomRootPos_pell :
    arithGeomRootPos 0 2 1 = silverRatio := by
  rw [arithGeomRootPos_def, arithGeomP_one_right, arithGeomDisc_one_ratio, sqrt_eight_eq,
    silverRatio_def]
  ring

/-- Lower characteristic root `arithGeomRootNeg 0 2 1 = silverConj` (`1 - √2`) for the Pell
arithmetic-progression convolution recurrence (`r = 1, a = 0, d = 2`). -/
theorem arithGeomRootNeg_pell :
    arithGeomRootNeg 0 2 1 = silverConj := by
  rw [arithGeomRootNeg_def, arithGeomP_one_right, arithGeomDisc_one_ratio, sqrt_eight_eq,
    silverConj_def]
  ring

/-- Characterization of the Pell realization at `r = 1, a = 0, d = 2`: a sequence `x : ℕ → ℝ`
with `x 0 = 1 / 2` satisfies `IsArithGeomConvRec 0 2 1 x` if and only if
`x n = (pellNum (n - 1) : ℝ)` for every `n ≥ 1`. -/
theorem isArithGeomConvRec_pell_iff {x : ℕ → ℝ} (hx₀ : x 0 = 1 / 2) :
    IsArithGeomConvRec 0 2 1 x ↔
      ∀ n, 1 ≤ n → x n = (pellNum (n - 1) : ℝ) := by
  have hΔ : 0 < (0 : ℝ) ^ 2 + 4 * 2 := by norm_num
  rw [isArithProgConvRec_real_iff_binet hΔ]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hpos : (0 + 2 + √((0 : ℝ) ^ 2 + 4 * 2)) / 2 = silverRatio := by
    rw [sqrt_eight_eq, silverRatio_def]; ring
  have hneg : (0 + 2 - √((0 : ℝ) ^ 2 + 4 * 2)) / 2 = silverConj := by
    rw [sqrt_eight_eq, silverConj_def]; ring
  have hB : arithGeomB (0 : ℝ) 2 1 = 2 := by
    rw [arithGeomB_one_ratio]; norm_num
  have hbinet :
      arithGeomBinet (x 0) 0 2 1
          ((0 + 2 + √((0 : ℝ) ^ 2 + 4 * 2)) / 2)
          ((0 + 2 - √((0 : ℝ) ^ 2 + 4 * 2)) / 2) n =
        (pellNum (n - 1) : ℝ) := by
    rw [hpos, hneg, arithGeomBinet_def, hx₀, hB, silverRatio_sub_silverConj, cast_pellNum_real]
    ring
  rw [hbinet]

/-- Canonical Pell sequence evaluation in `ℝ`: for every `n ≥ 1`,
`arithGeomConvSeq 0 2 1 (1 / 2) n = (pellNum (n - 1) : ℝ)`. -/
theorem arithGeomConvSeq_pell_eq_nat {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (0 : ℝ) 2 1 (1 / 2) n = (pellNum (n - 1) : ℝ) :=
  (isArithGeomConvRec_pell_iff (arithGeomConvSeq_zero 0 2 1 (1 / 2))).mp
    (isArithGeomConvRec_arithGeomConvSeq 0 2 1 (1 / 2)) n hn

/-- Silver-ratio Binet closed form `(silverRatio ^ (n - 1) - silverConj ^ (n - 1)) / (2 * √2)` for
`arithGeomConvSeq 0 2 1 (1 / 2) n` (`n ≥ 1`). -/
theorem arithGeomConvSeq_pell_eq {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (0 : ℝ) 2 1 (1 / 2) n =
      (silverRatio ^ (n - 1) - silverConj ^ (n - 1)) / (2 * √2) := by
  rw [arithGeomConvSeq_pell_eq_nat hn, cast_pellNum_real]

/-- Explicit positive-lag convolution recurrence for the Pell specialization
`(a, d, r) = (0, 2, 1)`: for every `n ≥ 1`,
`x (n + 1) = ∑ k ∈ Finset.Icc 1 n, (2 * k) * x (n - k)`. -/
theorem IsArithGeomConvRec.pell_sum_eq {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec (0 : ℝ) 2 1 x) {n : ℕ} (hn : 1 ≤ n) :
    x (n + 1) = ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℝ)) * x (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [isArithGeomConvRec_iff.mp hx (m + 1), Finset.sum_range_succ', arithGeomCoeff_zero,
    zero_mul, add_zero, sum_Icc_one_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [arithGeomCoeff_one_ratio]
  ring

/-- Discrepancy witness for the Pell example: for `x := arithGeomConvSeq 0 2 1 (1 / 2)` and
`σ := (1 + √2) / 2`, `x` satisfies `x 4 = 2 * x 3 + x 2` (`5 = 2 * 2 + 1`) rather than
`2 * x 3 - x 2`, and `(σ ^ 2 - (1 - σ) ^ 2) / √2 = 1 ≠ 2 = x 3`. -/
theorem pell_printed_formula_and_sign_counterexample :
    let x := arithGeomConvSeq (0 : ℝ) 2 1 (1 / 2)
    let σ : ℝ := (1 + √2) / 2
    IsArithGeomConvRec 0 2 1 x ∧
      x 0 = 1 / 2 ∧
      x 3 = 2 ∧
      x 4 = 5 ∧
      x 4 = 2 * x 3 + x 2 ∧
      x 4 ≠ 2 * x 3 - x 2 ∧
      (σ ^ 2 - (1 - σ) ^ 2) / √2 = 1 ∧
      (σ ^ 2 - (1 - σ) ^ 2) / √2 ≠ x 3 := by
  intro x σ
  have hx : IsArithGeomConvRec (0 : ℝ) 2 1 x :=
    isArithGeomConvRec_arithGeomConvSeq 0 2 1 (1 / 2)
  have hx0 : x 0 = 1 / 2 := arithGeomConvSeq_zero 0 2 1 (1 / 2)
  have hx2 : x 2 = 1 := by
    dsimp only [x]
    rw [arithGeomConvSeq_pell_eq_nat (by decide : 1 ≤ 2), show 2 - 1 = 1 from rfl, pellNum_one]
    norm_num
  have hx3 : x 3 = 2 := by
    dsimp only [x]
    rw [arithGeomConvSeq_pell_eq_nat (by decide : 1 ≤ 3), show 3 - 1 = 2 from rfl, pellNum_two]
    norm_num
  have hx4 : x 4 = 5 := by
    dsimp only [x]
    rw [arithGeomConvSeq_pell_eq_nat (by decide : 1 ≤ 4), show 4 - 1 = 3 from rfl, pellNum_three]
    norm_num
  have hσ : (σ ^ 2 - (1 - σ) ^ 2) / √2 = 1 := printed_pell_formula_counterexample.1
  refine ⟨hx, hx0, hx3, hx4, ?_, ?_, hσ, ?_⟩
  · rw [hx2, hx3, hx4]; norm_num
  · rw [hx2, hx3, hx4]; norm_num
  · rw [hσ, hx3]; norm_num

end PellRealization

section BalancingRealization

private lemma sqrt_thirty_two_eq : √((4 : ℝ) ^ 2 + 4 * 4) = 4 * √2 := by
  rw [show (4 : ℝ) ^ 2 + 4 * 4 = 4 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Upper characteristic root `arithGeomRootPos 4 4 1 = balancingRootPos` (`3 + 2 * √2`) for the
balancing-number arithmetic-progression convolution recurrence (`r = 1, a = 4, d = 4`). -/
theorem arithGeomRootPos_balancing :
    arithGeomRootPos 4 4 1 = balancingRootPos := by
  rw [arithGeomRootPos_def, arithGeomP_one_right, arithGeomDisc_one_ratio, sqrt_thirty_two_eq,
    balancingRootPos_def]
  ring

/-- Lower characteristic root `arithGeomRootNeg 4 4 1 = balancingRootNeg` (`3 - 2 * √2`) for the
balancing-number arithmetic-progression convolution recurrence (`r = 1, a = 4, d = 4`). -/
theorem arithGeomRootNeg_balancing :
    arithGeomRootNeg 4 4 1 = balancingRootNeg := by
  rw [arithGeomRootNeg_def, arithGeomP_one_right, arithGeomDisc_one_ratio, sqrt_thirty_two_eq,
    balancingRootNeg_def]
  ring

/-- Characterization of the Behera–Panda balancing-number realization at `r = 1, a = 4, d = 4`: a
sequence `x : ℕ → ℝ` with `x 0 = 1 / 4` satisfies `IsArithGeomConvRec 4 4 1 x` if and only if
`x n = (balancingNum n : ℝ)` for every `n ≥ 1`. -/
theorem isArithGeomConvRec_balancing_iff {x : ℕ → ℝ} (hx₀ : x 0 = 1 / 4) :
    IsArithGeomConvRec 4 4 1 x ↔
      ∀ n, 1 ≤ n → x n = (balancingNum n : ℝ) := by
  have hΔ : 0 < arithGeomDisc (4 : ℝ) 4 1 := by
    rw [arithGeomDisc_one_ratio]; norm_num
  rw [isArithGeomConvRec_real_iff_binet hΔ]
  refine forall_congr' fun n ↦ imp_congr_right fun hn ↦ ?_
  have hB : arithGeomB (4 : ℝ) 4 1 = 24 := by
    rw [arithGeomB_one_ratio]; norm_num
  have hc1 : (24 : ℝ) - 4 * balancingRootNeg = 4 * balancingRootPos := by
    linarith [balancingRootPos_add_neg]
  have hc2 : (24 : ℝ) - 4 * balancingRootPos = 4 * balancingRootNeg := by
    linarith [balancingRootPos_add_neg]
  have hp1 : balancingRootPos * balancingRootPos ^ (n - 1) = balancingRootPos ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hp2 : balancingRootNeg * balancingRootNeg ^ (n - 1) = balancingRootNeg ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hbinet :
      arithGeomBinet (x 0) 4 4 1
          (arithGeomRootPos 4 4 1) (arithGeomRootNeg 4 4 1) n =
        (balancingNum n : ℝ) := by
    rw [arithGeomRootPos_balancing, arithGeomRootNeg_balancing, arithGeomBinet_def, hx₀, hB,
      hc1, hc2, cast_balancingNum_real]
    calc
      (1 / 4 / (balancingRootPos - balancingRootNeg)) *
          (4 * balancingRootPos * balancingRootPos ^ (n - 1) -
            4 * balancingRootNeg * balancingRootNeg ^ (n - 1))
        = (balancingRootPos * balancingRootPos ^ (n - 1) -
            balancingRootNeg * balancingRootNeg ^ (n - 1)) /
          (balancingRootPos - balancingRootNeg) := by ring
      _ = (balancingRootPos ^ n - balancingRootNeg ^ n) /
          (balancingRootPos - balancingRootNeg) := by rw [hp1, hp2]
  rw [hbinet]

/-- Canonical balancing-number sequence evaluation in `ℝ`: for every `n ≥ 1`,
`arithGeomConvSeq 4 4 1 (1 / 4) n = (balancingNum n : ℝ)`. -/
theorem arithGeomConvSeq_balancing_eq_nat {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (4 : ℝ) 4 1 (1 / 4) n = (balancingNum n : ℝ) :=
  (isArithGeomConvRec_balancing_iff (arithGeomConvSeq_zero 4 4 1 (1 / 4))).mp
    (isArithGeomConvRec_arithGeomConvSeq 4 4 1 (1 / 4)) n hn

/-- Closed-form Binet identity `(balancingRootPos ^ n - balancingRootNeg ^ n) /
(balancingRootPos - balancingRootNeg)` for `arithGeomConvSeq 4 4 1 (1 / 4) n` (`n ≥ 1`). -/
theorem arithGeomConvSeq_balancing_eq {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (4 : ℝ) 4 1 (1 / 4) n =
      (balancingRootPos ^ n - balancingRootNeg ^ n) /
        (balancingRootPos - balancingRootNeg) := by
  rw [arithGeomConvSeq_balancing_eq_nat hn, cast_balancingNum_real]

/-- Explicit full-history convolution recurrence for the balancing-number specialization
`(a, d, r) = (4, 4, 1)`: `x (n + 1) = ∑ k ∈ Finset.range (n + 1), 4 * (k + 1) * x (n - k)`. -/
theorem IsArithGeomConvRec.balancing_sum_eq {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec (4 : ℝ) 4 1 x) (n : ℕ) :
    x (n + 1) = ∑ k ∈ Finset.range (n + 1), (4 * ((k : ℝ) + 1)) * x (n - k) := by
  rw [isArithGeomConvRec_iff.mp hx n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [arithGeomCoeff_one_ratio]
  ring

/-- Diophantine bridge for `arithGeomConvSeq 4 4 1 (1 / 4)`: for every `n ≥ 1`, `(balancingNum n,
balancerNum n)` satisfies the Behera–Panda Diophantine equation `IsBalancingPair` and
`arithGeomConvSeq 4 4 1 (1 / 4) n = (balancingNum n : ℝ)`. -/
theorem arithGeomConvSeq_balancing_isBalancingPair {n : ℕ} (hn : 1 ≤ n) :
    IsBalancingPair (balancingNum n) (balancerNum n) ∧
      arithGeomConvSeq (4 : ℝ) 4 1 (1 / 4) n = (balancingNum n : ℝ) :=
  ⟨isBalancingPair_balancingNum hn, arithGeomConvSeq_balancing_eq_nat hn⟩

/-- Discrepancy witness for the `- 1` exponent shift printed in the balancing-number closed form:
for `x := arithGeomConvSeq 4 4 1 (1 / 4)`, `x 1 = 1` and `x 2 = 6`, whereas
`(λ₁ ^ (n - 1) - λ₂ ^ (n - 1)) / (λ₁ - λ₂)` evaluates to `0 ≠ x 1` at `n = 1` and `1 ≠ x 2` at
`n = 2`. -/
theorem balancing_printed_shift_counterexample :
    let x := arithGeomConvSeq (4 : ℝ) 4 1 (1 / 4)
    IsArithGeomConvRec 4 4 1 x ∧
      x 0 = 1 / 4 ∧
      x 1 = 1 ∧
      x 2 = 6 ∧
      (balancingRootPos ^ (1 - 1) - balancingRootNeg ^ (1 - 1)) /
          (balancingRootPos - balancingRootNeg) = 0 ∧
      (balancingRootPos ^ (1 - 1) - balancingRootNeg ^ (1 - 1)) /
          (balancingRootPos - balancingRootNeg) ≠ x 1 ∧
      (balancingRootPos ^ (2 - 1) - balancingRootNeg ^ (2 - 1)) /
          (balancingRootPos - balancingRootNeg) = 1 ∧
      (balancingRootPos ^ (2 - 1) - balancingRootNeg ^ (2 - 1)) /
          (balancingRootPos - balancingRootNeg) ≠ x 2 := by
  intro x
  have hx : IsArithGeomConvRec (4 : ℝ) 4 1 x :=
    isArithGeomConvRec_arithGeomConvSeq 4 4 1 (1 / 4)
  have hx0 : x 0 = 1 / 4 := arithGeomConvSeq_zero 4 4 1 (1 / 4)
  have hx1 : x 1 = 1 := by
    dsimp only [x]
    rw [arithGeomConvSeq_balancing_eq_nat (le_rfl : 1 ≤ 1), balancingNum_one]; norm_num
  have hx2 : x 2 = 6 := by
    dsimp only [x]
    rw [arithGeomConvSeq_balancing_eq_nat (by decide : 1 ≤ 2), balancingNum_two]; norm_num
  have hshift1 :
      (balancingRootPos ^ (1 - 1) - balancingRootNeg ^ (1 - 1)) /
        (balancingRootPos - balancingRootNeg) = 0 := by
    simp only [Nat.sub_self, pow_zero, sub_self, zero_div]
  have hshift2 :
      (balancingRootPos ^ (2 - 1) - balancingRootNeg ^ (2 - 1)) /
        (balancingRootPos - balancingRootNeg) = 1 := by
    rw [show 2 - 1 = 1 from rfl, pow_one, pow_one,
      div_self (sub_ne_zero.mpr balancingRootPos_ne_neg)]
  refine ⟨hx, hx0, hx1, hx2, hshift1, ?_, hshift2, ?_⟩
  · rw [hshift1, hx1]; norm_num
  · rw [hshift2, hx2]; norm_num

end BalancingRealization

/-! ### 3. Even-Indexed Fibonacci Sequence and Initial-Data Scaling (Eq. (21), Eq. (22)) -/

section EvenFibonacci

/-- Upper characteristic root `arithGeomRootPos 1 1 1 = (3 + √5) / 2` for the arithmetic-progression
convolution recurrence `IsArithGeomConvRec 1 1 1`. -/
theorem arithGeomRootPos_even_fib :
    arithGeomRootPos 1 1 1 = (3 + √5) / 2 := by
  have h5 : (1 : ℝ) ^ 2 + 4 * 1 = 5 := by norm_num
  rw [arithGeomRootPos_def, arithGeomP_one_right, arithGeomDisc_one_ratio, h5]
  ring

/-- Lower characteristic root `arithGeomRootNeg 1 1 1 = (3 - √5) / 2` for the arithmetic-progression
convolution recurrence `IsArithGeomConvRec 1 1 1`. -/
theorem arithGeomRootNeg_even_fib :
    arithGeomRootNeg 1 1 1 = (3 - √5) / 2 := by
  have h5 : (1 : ℝ) ^ 2 + 4 * 1 = 5 := by norm_num
  rw [arithGeomRootNeg_def, arithGeomP_one_right, arithGeomDisc_one_ratio, h5]
  ring

/-- Explicit arithmetic-progression convolution form `x (n + 1) = ∑ k ∈ Finset.range (n + 1),
(k + 1) * x (n - k)` characterizing `IsArithGeomConvRec 1 1 1 x`. -/
theorem isArithGeomConvRec_even_fib_rec_iff {x : ℕ → ℝ} :
    IsArithGeomConvRec (1 : ℝ) 1 1 x ↔
      ∀ n, x (n + 1) = ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * x (n - k) := by
  rw [isArithGeomConvRec_iff]
  refine forall_congr' fun n ↦ ?_
  have hsum :
      (∑ k ∈ Finset.range (n + 1), arithGeomCoeff (1 : ℝ) 1 1 k * x (n - k)) =
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * x (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [arithGeomCoeff_one_ratio]
    ring
  rw [hsum]

private lemma isArithGeomConvRec_one_one_one_iff {x : ℕ → ℝ} :
    IsArithGeomConvRec 1 1 1 x ↔
      ∀ n, 1 ≤ n → x n = x 0 * (Nat.fib (2 * n) : ℝ) := by
  have hΔ : 0 < (1 : ℝ) ^ 2 + 4 * 1 := by norm_num
  rw [isArithProgConvRec_real_iff_binet hΔ]
  refine forall_congr' fun n ↦ imp_congr_right fun hn ↦ ?_
  have h5 : (1 : ℝ) ^ 2 + 4 * 1 = 5 := by norm_num
  have hB : arithGeomB (1 : ℝ) 1 1 = 3 := by
    rw [arithGeomB_one_ratio]; norm_num
  have hp1 : ((3 + √5) / 2 : ℝ) * ((3 + √5) / 2) ^ (n - 1) = ((3 + √5) / 2) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hp2 : ((3 - √5) / 2 : ℝ) * ((3 - √5) / 2) ^ (n - 1) = ((3 - √5) / 2) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hbinet :
      arithGeomBinet (x 0) 1 1 1
          ((1 + 2 + √((1 : ℝ) ^ 2 + 4 * 1)) / 2)
          ((1 + 2 - √((1 : ℝ) ^ 2 + 4 * 1)) / 2) n =
        x 0 * (Nat.fib (2 * n) : ℝ) := by
    rw [h5, arithGeomBinet_def, hB, cast_fib_two_mul_real]
    calc
      x 0 / ((1 + 2 + √5) / 2 - (1 + 2 - √5) / 2) *
          ((3 - 1 * ((1 + 2 - √5) / 2)) * ((1 + 2 + √5) / 2) ^ (n - 1) -
            (3 - 1 * ((1 + 2 + √5) / 2)) * ((1 + 2 - √5) / 2) ^ (n - 1))
        = x 0 * ((((3 + √5) / 2) * ((3 + √5) / 2) ^ (n - 1) -
            ((3 - √5) / 2) * ((3 - √5) / 2) ^ (n - 1)) / √5) := by ring
      _ = x 0 * ((((3 + √5) / 2) ^ n - ((3 - √5) / 2) ^ n) / √5) := by rw [hp1, hp2]
  rw [hbinet]

/-- Characterization of the even-indexed Fibonacci realization (`x 0 = 1`): a sequence `x : ℕ → ℝ`
with `x 0 = 1` satisfies `IsArithGeomConvRec 1 1 1 x` if and only if `x n = (Nat.fib (2 * n) : ℝ)`
for every `n ≥ 1`. -/
theorem isArithGeomConvRec_even_fib_iff {x : ℕ → ℝ} (hx₀ : x 0 = 1) :
    IsArithGeomConvRec 1 1 1 x ↔
      ∀ n, 1 ≤ n → x n = (Nat.fib (2 * n) : ℝ) := by
  rw [isArithGeomConvRec_one_one_one_iff, hx₀]
  simp only [one_mul]

/-- Canonical even-indexed Fibonacci evaluation in `ℝ`: for every `n ≥ 1`,
`arithGeomConvSeq 1 1 1 1 n = (Nat.fib (2 * n) : ℝ)`. -/
theorem arithGeomConvSeq_even_fib_eq_nat {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (1 : ℝ) 1 1 1 n = (Nat.fib (2 * n) : ℝ) :=
  (isArithGeomConvRec_even_fib_iff (arithGeomConvSeq_zero 1 1 1 1)).mp
    (isArithGeomConvRec_arithGeomConvSeq 1 1 1 1) n hn

/-- Radical Binet closed form `(((3 + √5) / 2) ^ n - ((3 - √5) / 2) ^ n) / √5` for
`arithGeomConvSeq 1 1 1 1 n` (`n ≥ 1`). -/
theorem arithGeomConvSeq_even_fib_eq {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (1 : ℝ) 1 1 1 n =
      (((3 + √5) / 2) ^ n - ((3 - √5) / 2) ^ n) / √5 := by
  rw [arithGeomConvSeq_even_fib_eq_nat hn, cast_fib_two_mul_real]

/-- Initial-data scaling at `x 0 = 2`: a sequence `x : ℕ → ℝ` with `x 0 = 2` satisfies
`IsArithGeomConvRec 1 1 1 x` if and only if `x n = 2 * (Nat.fib (2 * n) : ℝ)` for every `n ≥ 1`. -/
theorem isArithGeomConvRec_even_fib_two_iff {x : ℕ → ℝ} (hx₀ : x 0 = 2) :
    IsArithGeomConvRec 1 1 1 x ↔
      ∀ n, 1 ≤ n → x n = 2 * (Nat.fib (2 * n) : ℝ) := by
  rw [isArithGeomConvRec_one_one_one_iff, hx₀]

/-- Evaluation of `arithGeomConvSeq 1 1 1 2` for `n ≥ 1`: doubling `x 0` from `1` to `2` doubles
every positive-index term to `2 * F_{2 * n}`. -/
theorem arithGeomConvSeq_even_fib_two_eq {n : ℕ} (hn : 1 ≤ n) :
    arithGeomConvSeq (1 : ℝ) 1 1 2 n = 2 * (Nat.fib (2 * n) : ℝ) :=
  (isArithGeomConvRec_even_fib_two_iff (arithGeomConvSeq_zero 1 1 1 2)).mp
    (isArithGeomConvRec_arithGeomConvSeq 1 1 1 2) n hn

/-- Discrepancy witness for `x 0 = 2` in `IsArithGeomConvRec 1 1 1`: on
`x := arithGeomConvSeq 1 1 1 2`, although `x 1 = 2 = F_3`, at `n = 2` one has `x 2 = 6` whereas
`F_{2 * 2 + 1} = F_5 = 5 ≠ x 2`. -/
theorem even_fib_init_two_not_odd_fib :
    let x := arithGeomConvSeq (1 : ℝ) 1 1 2
    IsArithGeomConvRec 1 1 1 x ∧
      x 0 = 2 ∧
      x 1 = (Nat.fib 3 : ℝ) ∧
      x 2 = 6 ∧
      (Nat.fib (2 * 2 + 1) : ℝ) = 5 ∧
      x 2 ≠ (Nat.fib (2 * 2 + 1) : ℝ) := by
  intro x
  have hx : IsArithGeomConvRec (1 : ℝ) 1 1 x := isArithGeomConvRec_arithGeomConvSeq 1 1 1 2
  have hx0 : x 0 = 2 := arithGeomConvSeq_zero 1 1 1 2
  have hx1 : x 1 = (Nat.fib 3 : ℝ) := by
    dsimp only [x]
    rw [arithGeomConvSeq_even_fib_two_eq (le_rfl : 1 ≤ 1)]; norm_num
  have hx2 : x 2 = 6 := by
    dsimp only [x]
    rw [arithGeomConvSeq_even_fib_two_eq (by decide : 1 ≤ 2)]; norm_num
  have hf5 : (Nat.fib (2 * 2 + 1) : ℝ) = 5 := by norm_num
  refine ⟨hx, hx0, hx1, hx2, hf5, ?_⟩
  rw [hx2, hf5]; norm_num

/-- Universal impossibility for the odd-indexed Fibonacci tail: no sequence `x : ℕ → ℝ` (for any
choice of initial value `x 0`) can satisfy `IsArithGeomConvRec 1 1 1 x` while agreeing with
`F_{2 * n + 1}` for all `n ≥ 2`. -/
theorem not_exists_isArithGeomConvRec_odd_fib :
    ¬ ∃ x : ℕ → ℝ,
      IsArithGeomConvRec 1 1 1 x ∧ ∀ n, 2 ≤ n → x n = (Nat.fib (2 * n + 1) : ℝ) := by
  rintro ⟨x, hx, hodd⟩
  have hbin := isArithGeomConvRec_one_one_one_iff.mp hx
  have h2 := (hbin 2 (by decide)).symm.trans (hodd 2 le_rfl)
  have h3 := (hbin 3 (by decide)).symm.trans (hodd 3 (by decide))
  norm_num at h2 h3
  linarith

end EvenFibonacci

end Papers.arxiv_1503_05301

end
