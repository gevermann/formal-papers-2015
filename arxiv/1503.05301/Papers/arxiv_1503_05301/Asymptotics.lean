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
# Asymptotic Ratio Convergence and Periodic Extensions

This module formalizes under standard Lean axioms the asymptotic ratio-convergence property from
Section 2 (lines 470–476) and the parity-alternating and `m`-periodic arithmetic-geometric
convolution recurrences from Section 3 (lines 481–498) of Jerico B. Bacani and Julius Fergy T.
Rabago, *On Linear Recursive Sequences with Coefficients in Arithmetic-Geometric Progressions*
(`arXiv:1503.05301v1`).

Specifically, we formalize:
1. **Dominant-root modulus analysis and asymptotic ratio convergence**:
   - In the positive-discriminant, positive-trace regime (`0 < arithGeomDisc a d r` and `0 <
     arithGeomP a r`), the upper root `arithGeomRootPos a d r` is strictly positive and strictly
     dominates `|arithGeomRootNeg a d r|`, so the root ratio power `(arithGeomRootNeg a d r /
     arithGeomRootPos a d r) ^ n` converges to `0`.
   - Under `x 0 ≠ 0` and non-vanishing of the dominant Binet numerator `arithGeomB a d r ≠ a *
     arithGeomRootNeg a d r`, any solution `x` of `IsArithGeomConvRec a d r x` is eventually nonzero
     (`∀ᶠ n in Filter.atTop, x n ≠ 0`), the shifted ratios `x (n + ρ) / x n` converge to
     `arithGeomRootPos a d r ^ ρ` for every `ρ : ℕ`, and the predecessor-shifted ratios `x (n + ρ -
     1) / x n` (`1 ≤ ρ`) converge to `arithGeomRootPos a d r ^ (ρ - 1)`.
   - In the negative-trace companion regime (`arithGeomP a r < 0` with `0 < arithGeomDisc a d r` and
     `arithGeomB a d r ≠ a * arithGeomRootPos a d r`), the lower root `arithGeomRootNeg a d r` is
     strictly dominant in absolute value, `x n` is eventually nonzero, and `x (n + ρ) / x n`
     converges to `arithGeomRootNeg a d r ^ ρ`.
2. **Concrete statement-discrepancy and hypothesis-sharpness counterexamples**:
   - `ratio_pred_shift_counterexample` witnessing that at `ρ = 1` on `arithGeomConvSeq 1 1 1 1`, the
     literal display `x (n + ρ - 1) / x n` converges to `1` rather than `arithGeomRootPos 1 1 1 ^ 1
     = (3 + √5) / 2`.
   - `ratio_limit_neg_trace_counterexample` witnessing sharpness of `0 < arithGeomP a r`: on
     `arithGeomConvSeq (-4) 1 1 1`, `x (n + 1) / x n` converges to `arithGeomRootNeg (-4) 1 1 = -1 -
     √5` rather than `arithGeomRootPos (-4) 1 1 = -1 + √5`.
   - `ratio_limit_vanishing_coeff_counterexample` witnessing sharpness of `arithGeomB a d r ≠ a *
     arithGeomRootNeg a d r`: on `arithGeomConvSeq (-1) 0 2 1`, the dominant coefficient vanishes,
     `x n = -1` for `n ≥ 1`, and `x (n + 1) / x n` converges to `1 = arithGeomRootNeg (-1) 0 2`
     rather than `arithGeomRootPos (-1) 0 2 = 2`.
3. **Concrete ratio-convergence corollaries on classical sequences**:
   - Joint non-vacuity instantiations of `tendsto_shift_div_of_isArithGeomConvRec` on the paper's
     Fibonacci (`Real.goldenRatio ^ ρ`), Pell (`silverRatio ^ ρ`), and Behera--Panda balancing
     (`balancingRootPos ^ ρ`) convolution sequences.
4. **Alternating and `m`-periodic generalizations (Section 3)**:
   - The parity-alternating convolution recurrence `IsParityAltArithGeomConvRec`, its canonical
     sequence constructor `parityAltArithGeomConvSeq`, uniqueness characterization, and collapse to
     `IsArithGeomConvRec` when the even and odd parameters coincide.
   - The `m`-periodic convolution recurrence `IsPeriodicArithGeomConvRec` (`[NeZero m]`), its
     canonical sequence constructor `periodicArithGeomConvSeq`, uniqueness characterization,
     reductions to `IsArithGeomConvRec` for constant parameter families and at `m = 1`, and
     reduction to `IsParityAltArithGeomConvRec` at `m = 2`.

## Main declarations

* `Papers.arxiv_1503_05301.arithGeomRootPos_pos_of_pos_trace`,
  `Papers.arxiv_1503_05301.abs_arithGeomRootNeg_lt_pos`,
  `Papers.arxiv_1503_05301.abs_arithGeomRootNeg_div_pos_lt_one`,
  `Papers.arxiv_1503_05301.tendsto_arithGeomRootNeg_div_pos_pow`: dominant-root positivity, strict
  modulus dominance, and contractive ratio power limit for `0 < arithGeomP a r`.
* `Papers.arxiv_1503_05301.eventually_ne_zero_of_isArithGeomConvRec`,
  `Papers.arxiv_1503_05301.tendsto_shift_div_of_isArithGeomConvRec`,
  `Papers.arxiv_1503_05301.tendsto_pred_shift_div_of_isArithGeomConvRec`: eventual non-vanishing and
  asymptotic convergence of `x (n + ρ) / x n` and `x (n + ρ - 1) / x n`.
* `Papers.arxiv_1503_05301.arithGeomRootNeg_neg_of_neg_trace`,
  `Papers.arxiv_1503_05301.abs_arithGeomRootPos_lt_abs_neg`,
  `Papers.arxiv_1503_05301.abs_arithGeomRootPos_div_neg_lt_one`,
  `Papers.arxiv_1503_05301.tendsto_arithGeomRootPos_div_neg_pow`,
  `Papers.arxiv_1503_05301.eventually_ne_zero_of_arithGeomP_neg`,
  `Papers.arxiv_1503_05301.tendsto_shift_div_of_arithGeomP_neg`: negative-trace companion dominance,
  eventual non-vanishing, and ratio limit `arithGeomRootNeg a d r ^ ρ`.
* `Papers.arxiv_1503_05301.ratio_pred_shift_counterexample`,
  `Papers.arxiv_1503_05301.ratio_limit_neg_trace_counterexample`,
  `Papers.arxiv_1503_05301.ratio_limit_vanishing_coeff_counterexample`: concrete counterexamples for
  the index shift and for omitting `0 < arithGeomP a r` or `arithGeomB a d r ≠ a *
  arithGeomRootNeg`.
* `Papers.arxiv_1503_05301.tendsto_fib_conv_shift_div`,
  `Papers.arxiv_1503_05301.tendsto_pell_conv_shift_div`,
  `Papers.arxiv_1503_05301.tendsto_balancing_conv_shift_div`: concrete ratio-limit specializations
  to the Fibonacci, Pell, and balancing convolution sequences.
* `Papers.arxiv_1503_05301.IsParityAltArithGeomConvRec`,
  `Papers.arxiv_1503_05301.parityAltArithGeomConvSeq`,
  `Papers.arxiv_1503_05301.isParityAltArithGeomConvRec_iff_eq_seq`,
  `Papers.arxiv_1503_05301.isParityAltArithGeomConvRec_self_iff`: parity-alternating convolution
  recurrence, canonical constructor, uniqueness, and diagonal specialization.
* `Papers.arxiv_1503_05301.IsPeriodicArithGeomConvRec`,
  `Papers.arxiv_1503_05301.periodicArithGeomConvSeq`,
  `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_iff_eq_seq`,
  `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_const_iff`,
  `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_one_iff`,
  `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_two_iff`,
  `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_two_vec_iff`: `m`-periodic convolution
  recurrence, canonical constructor, uniqueness, and `m = 1` / `m = 2` reductions.

## Source correspondence

* Section 2, Convergence Property (`arXiv:1503.05301v1`, lines 470–476):
  * Dominant-root contraction `(λ₂ / λ₁) ^ n → 0` and shifted-ratio limit `x_{n+ρ} / x_n → λ₁^ρ`:
    `Papers.arxiv_1503_05301.abs_arithGeomRootNeg_div_pos_lt_one`,
    `Papers.arxiv_1503_05301.tendsto_arithGeomRootNeg_div_pos_pow`,
    `Papers.arxiv_1503_05301.eventually_ne_zero_of_isArithGeomConvRec`,
    `Papers.arxiv_1503_05301.tendsto_shift_div_of_isArithGeomConvRec`,
    `Papers.arxiv_1503_05301.tendsto_pred_shift_div_of_isArithGeomConvRec`,
    `Papers.arxiv_1503_05301.tendsto_shift_div_of_arithGeomP_neg`.
* Section 3, Open Problem (`arXiv:1503.05301v1`, lines 481–498):
  * Even/odd alternating arithmetic-geometric convolution recurrence (lines 483–488):
    `Papers.arxiv_1503_05301.IsParityAltArithGeomConvRec`,
    `Papers.arxiv_1503_05301.parityAltArithGeomConvSeq`,
    `Papers.arxiv_1503_05301.isParityAltArithGeomConvRec_iff_eq_seq`,
    `Papers.arxiv_1503_05301.isParityAltArithGeomConvRec_self_iff`.
  * Modulo-`m` periodic arithmetic-geometric convolution recurrence (lines 490–496):
    `Papers.arxiv_1503_05301.IsPeriodicArithGeomConvRec`,
    `Papers.arxiv_1503_05301.periodicArithGeomConvSeq`,
    `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_iff_eq_seq`,
    `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_one_iff`,
    `Papers.arxiv_1503_05301.isPeriodicArithGeomConvRec_two_iff`.

## Formalization notes

* In the Convergence Property display (`arXiv:1503.05301v1`, lines 471–474), prose introduces the
  shifted ratio `x_{n+ρ} / x_n` for a positive integer `ρ`, whereas line 473 writes `lim_{n → ∞}
  x_{n+ρ-1} / x_n = λ₁^ρ` (repeating exponent `n + ρ - 1` from the Binet formula for `x_{n+ρ}`). At
  `ρ = 1`, `x_{n+ρ-1} / x_n = x_n / x_n` tends to `1` rather than `λ₁`
  (`Papers.arxiv_1503_05301.ratio_pred_shift_counterexample`). Both the prose-aligned ratio limit `x
  (n + ρ) / x n → λ₁ ^ ρ` (`Papers.arxiv_1503_05301.tendsto_shift_div_of_isArithGeomConvRec`) and
  the literal display LHS limit `x (n + ρ - 1) / x n → λ₁ ^ (ρ - 1)` for `1 ≤ ρ`
  (`Papers.arxiv_1503_05301.tendsto_pred_shift_div_of_isArithGeomConvRec`) are formalized.
* Evaluating the ratio limit via `(λ₂ / λ₁) ^ n → 0` and canceling `B - a * λ₂` requires positive
  discriminant `0 < arithGeomDisc a d r`, positive trace `0 < arithGeomP a r` (so `|λ₂| < λ₁`),
  nonzero initial value `x 0 ≠ 0`, and non-vanishing dominant numerator `arithGeomB a d r ≠ a *
  arithGeomRootNeg a d r`. When `arithGeomP a r < 0`, `λ₂` dominates in modulus and the ratio
  converges to `λ₂ ^ ρ` (`Papers.arxiv_1503_05301.tendsto_shift_div_of_arithGeomP_neg`,
  `Papers.arxiv_1503_05301.ratio_limit_neg_trace_counterexample`); when `B = a * λ₂`, the `λ₁` term
  drops out and the ratio converges to `λ₂ ^ ρ`
  (`Papers.arxiv_1503_05301.ratio_limit_vanishing_coeff_counterexample`).
-/

public section

namespace Papers.arxiv_1503_05301

/-! ### 1. Dominant-Root Modulus Bounds and Asymptotic Ratio Convergence -/

section DominantRootAnalysis

/-- When `0 < arithGeomDisc a d r` and `0 < arithGeomP a r`, the upper characteristic root
`arithGeomRootPos a d r` is strictly positive. -/
theorem arithGeomRootPos_pos_of_pos_trace {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : 0 < arithGeomP a r) :
    0 < arithGeomRootPos a d r := by
  have hsqrt : 0 < √(arithGeomDisc a d r) := Real.sqrt_pos.mpr hΔ
  rw [arithGeomRootPos_def]
  linarith

/-- When `0 < arithGeomDisc a d r` and `0 < arithGeomP a r`, the upper characteristic root
strictly dominates the lower root in absolute value:
`|arithGeomRootNeg a d r| < arithGeomRootPos a d r`. -/
theorem abs_arithGeomRootNeg_lt_pos {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : 0 < arithGeomP a r) :
    |arithGeomRootNeg a d r| < arithGeomRootPos a d r := by
  have hsqrt : 0 < √(arithGeomDisc a d r) := Real.sqrt_pos.mpr hΔ
  rw [abs_lt, arithGeomRootPos_def, arithGeomRootNeg_def]
  constructor <;> linarith

/-- When `0 < arithGeomDisc a d r` and `0 < arithGeomP a r`, the characteristic root ratio
`arithGeomRootNeg a d r / arithGeomRootPos a d r` has absolute value strictly less than `1`. -/
theorem abs_arithGeomRootNeg_div_pos_lt_one {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : 0 < arithGeomP a r) :
    |arithGeomRootNeg a d r / arithGeomRootPos a d r| < 1 := by
  have hpos : 0 < arithGeomRootPos a d r := arithGeomRootPos_pos_of_pos_trace hΔ hP
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  exact abs_arithGeomRootNeg_lt_pos hΔ hP

/-- When `0 < arithGeomDisc a d r` and `0 < arithGeomP a r`, the geometric powers
`(arithGeomRootNeg a d r / arithGeomRootPos a d r) ^ n` converge to `0` as `n → ∞`. -/
theorem tendsto_arithGeomRootNeg_div_pos_pow {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : 0 < arithGeomP a r) :
    Filter.Tendsto
      (fun n : ℕ ↦ (arithGeomRootNeg a d r / arithGeomRootPos a d r) ^ n)
      Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_arithGeomRootNeg_div_pos_lt_one hΔ hP)

private lemma tendsto_binet_factor_of_abs_lt {c₁ c₂ μ₁ μ₂ : ℝ} (h : |μ₂| < |μ₁|) :
    Filter.Tendsto (fun n : ℕ ↦ c₁ + c₂ * (μ₂ / μ₁) ^ (n - 1)) Filter.atTop (nhds c₁) := by
  have hμ₁_pos : 0 < |μ₁| := (abs_nonneg μ₂).trans_lt h
  have hq : |μ₂ / μ₁| < 1 := by
    rw [abs_div]
    exact (div_lt_one hμ₁_pos).mpr h
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (μ₂ / μ₁) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
  have hsucc : Filter.Tendsto
      (fun n : ℕ ↦ c₁ + c₂ * (μ₂ / μ₁) ^ (n + 1 - 1)) Filter.atTop (nhds c₁) := by
    simpa only [Nat.add_sub_cancel, mul_zero, add_zero] using
      tendsto_const_nhds.add (hpow.const_mul c₂)
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc

private lemma binet_factor_eq_of_ne_zero {K c₁ c₂ μ₁ μ₂ : ℝ} {x : ℕ → ℝ}
    (hμ₁ : μ₁ ≠ 0)
    (hx : ∀ n, 1 ≤ n → x n = K * (c₁ * μ₁ ^ (n - 1) + c₂ * μ₂ ^ (n - 1)))
    {n : ℕ} (hn : 1 ≤ n) :
    x n = K * μ₁ ^ (n - 1) * (c₁ + c₂ * (μ₂ / μ₁) ^ (n - 1)) := by
  rw [hx n hn, div_pow]
  have hpow : μ₁ ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hμ₁
  field_simp [hpow]

private lemma eventually_ne_zero_of_binet_dom {K c₁ μ₁ μ₂ : ℝ} (c₂ : ℝ) {x : ℕ → ℝ}
    (hK : K ≠ 0) (hc₁ : c₁ ≠ 0) (hμ₁ : μ₁ ≠ 0) (h : |μ₂| < |μ₁|)
    (hx : ∀ n, 1 ≤ n → x n = K * (c₁ * μ₁ ^ (n - 1) + c₂ * μ₂ ^ (n - 1))) :
    ∀ᶠ n in Filter.atTop, x n ≠ 0 := by
  have hg := tendsto_binet_factor_of_abs_lt (c₁ := c₁) (c₂ := c₂) h
  have hg_ne : ∀ᶠ n in Filter.atTop, c₁ + c₂ * (μ₂ / μ₁) ^ (n - 1) ≠ 0 :=
    hg.eventually_ne hc₁
  filter_upwards [Filter.eventually_ge_atTop 1, hg_ne] with n hn hgn
  rw [binet_factor_eq_of_ne_zero hμ₁ hx hn]
  exact mul_ne_zero (mul_ne_zero hK (pow_ne_zero (n - 1) hμ₁)) hgn

private lemma tendsto_shift_div_of_binet_dom {K c₁ μ₁ μ₂ : ℝ} (c₂ : ℝ) {x : ℕ → ℝ}
    (hK : K ≠ 0) (hc₁ : c₁ ≠ 0) (hμ₁ : μ₁ ≠ 0) (h : |μ₂| < |μ₁|)
    (hx : ∀ n, 1 ≤ n → x n = K * (c₁ * μ₁ ^ (n - 1) + c₂ * μ₂ ^ (n - 1))) (ρ : ℕ) :
    Filter.Tendsto (fun n ↦ x (n + ρ) / x n) Filter.atTop (nhds (μ₁ ^ ρ)) := by
  let g : ℕ → ℝ := fun n ↦ c₁ + c₂ * (μ₂ / μ₁) ^ (n - 1)
  have hg : Filter.Tendsto g Filter.atTop (nhds c₁) :=
    tendsto_binet_factor_of_abs_lt h
  have hg_shift : Filter.Tendsto (fun n ↦ g (n + ρ)) Filter.atTop (nhds c₁) :=
    (Filter.tendsto_add_atTop_iff_nat ρ).mpr hg
  have hlim : Filter.Tendsto (fun n ↦ μ₁ ^ ρ * g (n + ρ) / g n) Filter.atTop
      (nhds (μ₁ ^ ρ * c₁ / c₁)) :=
    (hg_shift.const_mul (μ₁ ^ ρ)).div hg hc₁
  rw [mul_div_cancel_right₀ (μ₁ ^ ρ) hc₁] at hlim
  have hg_ne : ∀ᶠ n in Filter.atTop, g n ≠ 0 := hg.eventually_ne hc₁
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hg_ne] with n hn hgn
  have hnρ : 1 ≤ n + ρ := hn.trans (Nat.le_add_right n ρ)
  have hexp : n + ρ - 1 = n - 1 + ρ := by omega
  have h1 := binet_factor_eq_of_ne_zero hμ₁ hx hnρ
  have h2 := binet_factor_eq_of_ne_zero hμ₁ hx hn
  change μ₁ ^ ρ * g (n + ρ) / g n = x (n + ρ) / x n
  rw [h1, h2]
  change μ₁ ^ ρ * g (n + ρ) / g n =
    K * μ₁ ^ (n + ρ - 1) * g (n + ρ) / (K * μ₁ ^ (n - 1) * g n)
  rw [hexp, pow_add]
  have hpow : μ₁ ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hμ₁
  field_simp [hK, hpow, hgn]

/-- **Eventual non-vanishing in the positive-trace dominant-root regime.** If `x` satisfies
`IsArithGeomConvRec a d r x` with `x 0 ≠ 0`, `0 < arithGeomDisc a d r`, `0 < arithGeomP a r`, and
`arithGeomB a d r ≠ a * arithGeomRootNeg a d r`, then `x n ≠ 0` for all sufficiently large `n`. -/
theorem eventually_ne_zero_of_isArithGeomConvRec {a d r : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hx₀ : x 0 ≠ 0)
    (hΔ : 0 < arithGeomDisc a d r) (hP : 0 < arithGeomP a r)
    (hB : arithGeomB a d r ≠ a * arithGeomRootNeg a d r) :
    ∀ᶠ n in Filter.atTop, x n ≠ 0 := by
  have hpos : 0 < arithGeomRootPos a d r := arithGeomRootPos_pos_of_pos_trace hΔ hP
  have hne : arithGeomRootPos a d r - arithGeomRootNeg a d r ≠ 0 :=
    sub_ne_zero.mpr (arithGeomRootPos_ne_neg hΔ)
  have habs : |arithGeomRootNeg a d r| < |arithGeomRootPos a d r| := by
    rw [abs_of_pos hpos]
    exact abs_arithGeomRootNeg_lt_pos hΔ hP
  have hbinet := (isArithGeomConvRec_real_iff_binet hΔ).mp hx
  refine eventually_ne_zero_of_binet_dom (-(arithGeomB a d r - a * arithGeomRootPos a d r))
    (div_ne_zero hx₀ hne) (sub_ne_zero.mpr hB) hpos.ne' habs fun n hn ↦ ?_
  rw [hbinet n hn, arithGeomBinet_def]
  ring

/-- **Asymptotic ratio convergence (positive-trace regime).** If `x` satisfies
`IsArithGeomConvRec a d r x` with `x 0 ≠ 0`, `0 < arithGeomDisc a d r`, `0 < arithGeomP a r`, and
`arithGeomB a d r ≠ a * arithGeomRootNeg a d r`, then for every shift `ρ : ℕ`,
`x (n + ρ) / x n` converges to `arithGeomRootPos a d r ^ ρ` as `n → ∞`. -/
theorem tendsto_shift_div_of_isArithGeomConvRec {a d r : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hx₀ : x 0 ≠ 0)
    (hΔ : 0 < arithGeomDisc a d r) (hP : 0 < arithGeomP a r)
    (hB : arithGeomB a d r ≠ a * arithGeomRootNeg a d r) (ρ : ℕ) :
    Filter.Tendsto (fun n ↦ x (n + ρ) / x n)
      Filter.atTop (nhds (arithGeomRootPos a d r ^ ρ)) := by
  have hpos : 0 < arithGeomRootPos a d r := arithGeomRootPos_pos_of_pos_trace hΔ hP
  have hne : arithGeomRootPos a d r - arithGeomRootNeg a d r ≠ 0 :=
    sub_ne_zero.mpr (arithGeomRootPos_ne_neg hΔ)
  have habs : |arithGeomRootNeg a d r| < |arithGeomRootPos a d r| := by
    rw [abs_of_pos hpos]
    exact abs_arithGeomRootNeg_lt_pos hΔ hP
  have hbinet := (isArithGeomConvRec_real_iff_binet hΔ).mp hx
  refine tendsto_shift_div_of_binet_dom (-(arithGeomB a d r - a * arithGeomRootPos a d r))
    (div_ne_zero hx₀ hne) (sub_ne_zero.mpr hB) hpos.ne' habs (fun n hn ↦ ?_) ρ
  rw [hbinet n hn, arithGeomBinet_def]
  ring

/-- **Predecessor-shifted ratio limit.** Under the hypotheses of
`tendsto_shift_div_of_isArithGeomConvRec` and `1 ≤ ρ`, the ratio `x (n + ρ - 1) / x n` converges to
`arithGeomRootPos a d r ^ (ρ - 1)` as `n → ∞`. -/
theorem tendsto_pred_shift_div_of_isArithGeomConvRec {a d r : ℝ} {x : ℕ → ℝ} {ρ : ℕ}
    (hx : IsArithGeomConvRec a d r x) (hx₀ : x 0 ≠ 0)
    (hΔ : 0 < arithGeomDisc a d r) (hP : 0 < arithGeomP a r)
    (hB : arithGeomB a d r ≠ a * arithGeomRootNeg a d r) (hρ : 1 ≤ ρ) :
    Filter.Tendsto (fun n ↦ x (n + ρ - 1) / x n)
      Filter.atTop (nhds (arithGeomRootPos a d r ^ (ρ - 1))) := by
  refine (tendsto_shift_div_of_isArithGeomConvRec hx hx₀ hΔ hP hB (ρ - 1)).congr fun n ↦ ?_
  rw [Nat.add_sub_assoc hρ n]

/-- When `0 < arithGeomDisc a d r` and `arithGeomP a r < 0`, the lower characteristic root
`arithGeomRootNeg a d r` is strictly negative. -/
theorem arithGeomRootNeg_neg_of_neg_trace {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : arithGeomP a r < 0) :
    arithGeomRootNeg a d r < 0 := by
  have hsqrt : 0 < √(arithGeomDisc a d r) := Real.sqrt_pos.mpr hΔ
  rw [arithGeomRootNeg_def]
  linarith

/-- When `0 < arithGeomDisc a d r` and `arithGeomP a r < 0`, the lower characteristic root
strictly dominates the upper root in absolute value:
`|arithGeomRootPos a d r| < |arithGeomRootNeg a d r|`. -/
theorem abs_arithGeomRootPos_lt_abs_neg {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : arithGeomP a r < 0) :
    |arithGeomRootPos a d r| < |arithGeomRootNeg a d r| := by
  have hneg : arithGeomRootNeg a d r < 0 := arithGeomRootNeg_neg_of_neg_trace hΔ hP
  have hsqrt : 0 < √(arithGeomDisc a d r) := Real.sqrt_pos.mpr hΔ
  rw [abs_of_neg hneg, abs_lt, neg_neg, arithGeomRootPos_def, arithGeomRootNeg_def]
  constructor <;> linarith

/-- When `0 < arithGeomDisc a d r` and `arithGeomP a r < 0`, the inverted root ratio
`arithGeomRootPos a d r / arithGeomRootNeg a d r` has absolute value strictly less than `1`. -/
theorem abs_arithGeomRootPos_div_neg_lt_one {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : arithGeomP a r < 0) :
    |arithGeomRootPos a d r / arithGeomRootNeg a d r| < 1 := by
  have hneg : arithGeomRootNeg a d r < 0 := arithGeomRootNeg_neg_of_neg_trace hΔ hP
  have habs_pos : 0 < |arithGeomRootNeg a d r| := abs_pos.mpr hneg.ne
  rw [abs_div, div_lt_one habs_pos]
  exact abs_arithGeomRootPos_lt_abs_neg hΔ hP

/-- When `0 < arithGeomDisc a d r` and `arithGeomP a r < 0`, the geometric powers
`(arithGeomRootPos a d r / arithGeomRootNeg a d r) ^ n` converge to `0` as `n → ∞`. -/
theorem tendsto_arithGeomRootPos_div_neg_pow {a d r : ℝ}
    (hΔ : 0 < arithGeomDisc a d r) (hP : arithGeomP a r < 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ (arithGeomRootPos a d r / arithGeomRootNeg a d r) ^ n)
      Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_arithGeomRootPos_div_neg_lt_one hΔ hP)

/-- **Eventual non-vanishing in the negative-trace regime.** If `x` satisfies
`IsArithGeomConvRec a d r x` with `x 0 ≠ 0`, `0 < arithGeomDisc a d r`, `arithGeomP a r < 0`, and
`arithGeomB a d r ≠ a * arithGeomRootPos a d r`, then `x n ≠ 0` for all sufficiently large `n`. -/
theorem eventually_ne_zero_of_arithGeomP_neg {a d r : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hx₀ : x 0 ≠ 0)
    (hΔ : 0 < arithGeomDisc a d r) (hP : arithGeomP a r < 0)
    (hB : arithGeomB a d r ≠ a * arithGeomRootPos a d r) :
    ∀ᶠ n in Filter.atTop, x n ≠ 0 := by
  have hneg : arithGeomRootNeg a d r < 0 := arithGeomRootNeg_neg_of_neg_trace hΔ hP
  have hne : arithGeomRootPos a d r - arithGeomRootNeg a d r ≠ 0 :=
    sub_ne_zero.mpr (arithGeomRootPos_ne_neg hΔ)
  have hc₁ : -(arithGeomB a d r - a * arithGeomRootPos a d r) ≠ 0 :=
    neg_ne_zero.mpr (sub_ne_zero.mpr hB)
  have habs := abs_arithGeomRootPos_lt_abs_neg hΔ hP
  have hbinet := (isArithGeomConvRec_real_iff_binet hΔ).mp hx
  refine eventually_ne_zero_of_binet_dom (arithGeomB a d r - a * arithGeomRootNeg a d r)
    (div_ne_zero hx₀ hne) hc₁ hneg.ne habs fun n hn ↦ ?_
  rw [hbinet n hn, arithGeomBinet_def]
  ring

/-- **Asymptotic ratio convergence (negative-trace companion regime).** If `x` satisfies
`IsArithGeomConvRec a d r x` with `x 0 ≠ 0`, `0 < arithGeomDisc a d r`, `arithGeomP a r < 0`, and
`arithGeomB a d r ≠ a * arithGeomRootPos a d r`, then for every shift `ρ : ℕ`,
`x (n + ρ) / x n` converges to `arithGeomRootNeg a d r ^ ρ` as `n → ∞`. -/
theorem tendsto_shift_div_of_arithGeomP_neg {a d r : ℝ} {x : ℕ → ℝ}
    (hx : IsArithGeomConvRec a d r x) (hx₀ : x 0 ≠ 0)
    (hΔ : 0 < arithGeomDisc a d r) (hP : arithGeomP a r < 0)
    (hB : arithGeomB a d r ≠ a * arithGeomRootPos a d r) (ρ : ℕ) :
    Filter.Tendsto (fun n ↦ x (n + ρ) / x n)
      Filter.atTop (nhds (arithGeomRootNeg a d r ^ ρ)) := by
  have hneg : arithGeomRootNeg a d r < 0 := arithGeomRootNeg_neg_of_neg_trace hΔ hP
  have hne : arithGeomRootPos a d r - arithGeomRootNeg a d r ≠ 0 :=
    sub_ne_zero.mpr (arithGeomRootPos_ne_neg hΔ)
  have hc₁ : -(arithGeomB a d r - a * arithGeomRootPos a d r) ≠ 0 :=
    neg_ne_zero.mpr (sub_ne_zero.mpr hB)
  have habs := abs_arithGeomRootPos_lt_abs_neg hΔ hP
  have hbinet := (isArithGeomConvRec_real_iff_binet hΔ).mp hx
  refine tendsto_shift_div_of_binet_dom (arithGeomB a d r - a * arithGeomRootNeg a d r)
    (div_ne_zero hx₀ hne) hc₁ hneg.ne habs (fun n hn ↦ ?_) ρ
  rw [hbinet n hn, arithGeomBinet_def]
  ring

end DominantRootAnalysis

/-! ### 2. Discrepancy and Hypothesis-Sharpness Counterexamples -/

section Counterexamples

/-- Concrete witness for the predecessor-shift index discrepancy: on
`x := arithGeomConvSeq (1 : ℝ) 1 1 1` at `ρ = 1`, all hypotheses of
`tendsto_shift_div_of_isArithGeomConvRec` hold, `x (n + 1 - 1) / x n` converges to `1`, whereas
`arithGeomRootPos 1 1 1 ^ 1 = (3 + √5) / 2 ≠ 1`. -/
theorem ratio_pred_shift_counterexample :
    let x := arithGeomConvSeq (1 : ℝ) 1 1 1
    IsArithGeomConvRec 1 1 1 x ∧
      x 0 ≠ 0 ∧
      0 < arithGeomDisc (1 : ℝ) 1 1 ∧
      0 < arithGeomP (1 : ℝ) 1 ∧
      arithGeomB (1 : ℝ) 1 1 ≠ 1 * arithGeomRootNeg 1 1 1 ∧
      Filter.Tendsto (fun n ↦ x (n + 1 - 1) / x n) Filter.atTop (nhds 1) ∧
      arithGeomRootPos 1 1 1 ^ 1 = (3 + √5) / 2 ∧
      ¬ Filter.Tendsto (fun n ↦ x (n + 1 - 1) / x n) Filter.atTop
          (nhds (arithGeomRootPos 1 1 1 ^ 1)) := by
  intro x
  have hx : IsArithGeomConvRec (1 : ℝ) 1 1 x := isArithGeomConvRec_arithGeomConvSeq 1 1 1 1
  have hx0 : x 0 = 1 := arithGeomConvSeq_zero 1 1 1 1
  have hx₀ : x 0 ≠ 0 := by rw [hx0]; norm_num
  have hΔ : 0 < arithGeomDisc (1 : ℝ) 1 1 := by rw [arithGeomDisc_def]; norm_num
  have hP : 0 < arithGeomP (1 : ℝ) 1 := by rw [arithGeomP_def]; norm_num
  have hB : arithGeomB (1 : ℝ) 1 1 ≠ 1 * arithGeomRootNeg 1 1 1 := by
    rw [arithGeomB_def, arithGeomRootNeg_def, arithGeomP_def, arithGeomDisc_def]
    have hsqrt : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg 5
    intro heq
    linarith
  have htend : Filter.Tendsto (fun n ↦ x (n + 1 - 1) / x n) Filter.atTop (nhds 1) := by
    simpa using tendsto_pred_shift_div_of_isArithGeomConvRec hx hx₀ hΔ hP hB le_rfl
  have hroot : arithGeomRootPos 1 1 1 ^ 1 = (3 + √5) / 2 := by
    rw [pow_one, arithGeomRootPos_def, arithGeomP_def, arithGeomDisc_def]
    norm_num
  refine ⟨hx, hx₀, hΔ, hP, hB, htend, hroot, fun hbad ↦ ?_⟩
  have heq : (1 : ℝ) = arithGeomRootPos 1 1 1 ^ 1 := tendsto_nhds_unique htend hbad
  rw [hroot] at heq
  have hsqrt : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg 5
  linarith

/-- Sharpness witness for `0 < arithGeomP a r`: on `x := arithGeomConvSeq (-4 : ℝ) 1 1 1`, the
discriminant is `20 > 0` and `arithGeomB (-4) 1 1 ≠ (-4) * arithGeomRootNeg (-4) 1 1`, yet the
trace is `-2 < 0` so `x (n + 1) / x n` converges to `arithGeomRootNeg (-4) 1 1 = -1 - √5` rather
than `arithGeomRootPos (-4) 1 1 = -1 + √5`. -/
theorem ratio_limit_neg_trace_counterexample :
    let x := arithGeomConvSeq (-4 : ℝ) 1 1 1
    IsArithGeomConvRec (-4) 1 1 x ∧
      x 0 = 1 ∧
      0 < arithGeomDisc (-4 : ℝ) 1 1 ∧
      arithGeomB (-4 : ℝ) 1 1 ≠ (-4) * arithGeomRootNeg (-4) 1 1 ∧
      Filter.Tendsto (fun n ↦ x (n + 1) / x n) Filter.atTop (nhds (-1 - √5)) ∧
      arithGeomRootPos (-4) 1 1 = -1 + √5 ∧
      ¬ Filter.Tendsto (fun n ↦ x (n + 1) / x n) Filter.atTop
          (nhds (arithGeomRootPos (-4) 1 1 ^ 1)) := by
  intro x
  have hx : IsArithGeomConvRec (-4 : ℝ) 1 1 x :=
    isArithGeomConvRec_arithGeomConvSeq (-4) 1 1 1
  have hx0 : x 0 = 1 := arithGeomConvSeq_zero (-4) 1 1 1
  have hx₀ : x 0 ≠ 0 := by rw [hx0]; norm_num
  have hΔ_eq : arithGeomDisc (-4 : ℝ) 1 1 = 20 := by rw [arithGeomDisc_def]; norm_num
  have hΔ : 0 < arithGeomDisc (-4 : ℝ) 1 1 := by rw [hΔ_eq]; norm_num
  have hP : arithGeomP (-4 : ℝ) 1 < 0 := by rw [arithGeomP_def]; norm_num
  have hsqrt20 : √(20 : ℝ) = 2 * √5 := by
    have h20 : (20 : ℝ) = 2 ^ 2 * 5 := by norm_num
    rw [h20, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hpos : arithGeomRootPos (-4) 1 1 = -1 + √5 := by
    rw [arithGeomRootPos_def, arithGeomP_def, hΔ_eq, hsqrt20]
    ring
  have hneg : arithGeomRootNeg (-4) 1 1 = -1 - √5 := by
    rw [arithGeomRootNeg_def, arithGeomP_def, hΔ_eq, hsqrt20]
    ring
  have hB_neg : arithGeomB (-4 : ℝ) 1 1 ≠ (-4) * arithGeomRootNeg (-4) 1 1 := by
    rw [arithGeomB_def, hneg]
    intro heq
    have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hlin : 4 * √(5 : ℝ) = 9 := by linarith
    nlinarith
  have hB_pos : arithGeomB (-4 : ℝ) 1 1 ≠ (-4) * arithGeomRootPos (-4) 1 1 := by
    rw [arithGeomB_def, hpos]
    have hsqrt : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg 5
    intro heq
    linarith
  have htend : Filter.Tendsto (fun n ↦ x (n + 1) / x n) Filter.atTop (nhds (-1 - √5)) := by
    have h1 := tendsto_shift_div_of_arithGeomP_neg hx hx₀ hΔ hP hB_pos 1
    rwa [pow_one, hneg] at h1
  refine ⟨hx, hx0, hΔ, hB_neg, htend, hpos, fun hbad ↦ ?_⟩
  have heq : -1 - √(5 : ℝ) = arithGeomRootPos (-4) 1 1 ^ 1 := tendsto_nhds_unique htend hbad
  rw [pow_one, hpos] at heq
  have hsqrt : 0 < √(5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Sharpness witness for `arithGeomB a d r ≠ a * arithGeomRootNeg a d r`: on
`x := arithGeomConvSeq (-1 : ℝ) 0 2 1`, both `0 < arithGeomDisc (-1) 0 2` and
`0 < arithGeomP (-1) 2` hold, but `arithGeomB (-1) 0 2 = (-1) * arithGeomRootNeg (-1) 0 2`, so the
coefficient of `arithGeomRootPos (-1) 0 2 = 2` vanishes, `x n = -1` for all `n ≥ 1`, and
`x (n + 1) / x n` converges to `1` rather than `2`. -/
theorem ratio_limit_vanishing_coeff_counterexample :
    let x := arithGeomConvSeq (-1 : ℝ) 0 2 1
    IsArithGeomConvRec (-1) 0 2 x ∧
      x 0 = 1 ∧
      0 < arithGeomDisc (-1 : ℝ) 0 2 ∧
      0 < arithGeomP (-1 : ℝ) 2 ∧
      arithGeomB (-1 : ℝ) 0 2 = (-1) * arithGeomRootNeg (-1) 0 2 ∧
      (∀ n, 1 ≤ n → x n = -1) ∧
      Filter.Tendsto (fun n ↦ x (n + 1) / x n) Filter.atTop (nhds 1) ∧
      arithGeomRootPos (-1) 0 2 = 2 ∧
      ¬ Filter.Tendsto (fun n ↦ x (n + 1) / x n) Filter.atTop
          (nhds (arithGeomRootPos (-1) 0 2 ^ 1)) := by
  intro x
  have hx : IsArithGeomConvRec (-1 : ℝ) 0 2 x :=
    isArithGeomConvRec_arithGeomConvSeq (-1) 0 2 1
  have hx0 : x 0 = 1 := arithGeomConvSeq_zero (-1) 0 2 1
  have hΔ : 0 < arithGeomDisc (-1 : ℝ) 0 2 := by rw [arithGeomDisc_def]; norm_num
  have hP : 0 < arithGeomP (-1 : ℝ) 2 := by rw [arithGeomP_def]; norm_num
  obtain ⟨hpos, hneg⟩ :=
    arithGeomRootPos_zero_diff_of_nonpos (r := (2 : ℝ)) (by norm_num : (-1 : ℝ) ≤ 0)
  have hB : arithGeomB (-1 : ℝ) 0 2 = (-1) * arithGeomRootNeg (-1) 0 2 := by
    rw [arithGeomB_def, hneg]
    norm_num
  have hconst : ∀ n, 1 ≤ n → x n = -1 := by
    intro n hn
    rw [isGeomProgConvRec_iff_geom.mp hx n hn, hx0]
    norm_num
  have htend : Filter.Tendsto (fun n ↦ x (n + 1) / x n) Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hconst (n + 1) (by omega), hconst n hn]
    norm_num
  refine ⟨hx, hx0, hΔ, hP, hB, hconst, htend, hpos, fun hbad ↦ ?_⟩
  have heq : (1 : ℝ) = arithGeomRootPos (-1) 0 2 ^ 1 := tendsto_nhds_unique htend hbad
  rw [pow_one, hpos] at heq
  norm_num at heq

end Counterexamples

/-! ### 3. Concrete Ratio-Convergence Instantiations on Classical Sequences -/

section ClassicalRatioLimits

/-- On the Fibonacci arithmetic-geometric convolution sequence
`x := arithGeomConvSeq (0 : ℝ) (5 / 2) (1 / 2) (4 / 5)`, the shifted ratios `x (n + ρ) / x n`
converge to `Real.goldenRatio ^ ρ` for every `ρ : ℕ`. -/
theorem tendsto_fib_conv_shift_div (ρ : ℕ) :
    let x := arithGeomConvSeq (0 : ℝ) (5 / 2) (1 / 2) (4 / 5)
    Filter.Tendsto (fun n ↦ x (n + ρ) / x n) Filter.atTop (nhds (Real.goldenRatio ^ ρ)) := by
  intro x
  have hx : IsArithGeomConvRec (0 : ℝ) (5 / 2) (1 / 2) x :=
    isArithGeomConvRec_arithGeomConvSeq 0 (5 / 2) (1 / 2) (4 / 5)
  have hx0 : x 0 = 4 / 5 := arithGeomConvSeq_zero 0 (5 / 2) (1 / 2) (4 / 5)
  have hx₀ : x 0 ≠ 0 := by rw [hx0]; norm_num
  have hΔ : 0 < arithGeomDisc (0 : ℝ) (5 / 2) (1 / 2) := by rw [arithGeomDisc_def]; norm_num
  have hP : 0 < arithGeomP (0 : ℝ) (1 / 2) := by rw [arithGeomP_def]; norm_num
  have hB : arithGeomB (0 : ℝ) (5 / 2) (1 / 2) ≠ 0 * arithGeomRootNeg 0 (5 / 2) (1 / 2) := by
    rw [arithGeomB_def, zero_mul]
    norm_num
  have hroot : arithGeomRootPos (0 : ℝ) (5 / 2) (1 / 2) = Real.goldenRatio := by
    rw [arithGeomRootPos_def, arithGeomP_def, arithGeomDisc_def]
    norm_num
  rw [← hroot]
  exact tendsto_shift_div_of_isArithGeomConvRec hx hx₀ hΔ hP hB ρ

/-- On the Pell arithmetic-geometric convolution sequence
`x := arithGeomConvSeq (0 : ℝ) 2 1 (1 / 2)`, the shifted ratios `x (n + ρ) / x n` converge to
`silverRatio ^ ρ` for every `ρ : ℕ`. -/
theorem tendsto_pell_conv_shift_div (ρ : ℕ) :
    let x := arithGeomConvSeq (0 : ℝ) 2 1 (1 / 2)
    Filter.Tendsto (fun n ↦ x (n + ρ) / x n) Filter.atTop (nhds (silverRatio ^ ρ)) := by
  intro x
  have hx : IsArithGeomConvRec (0 : ℝ) 2 1 x :=
    isArithGeomConvRec_arithGeomConvSeq 0 2 1 (1 / 2)
  have hx0 : x 0 = 1 / 2 := arithGeomConvSeq_zero 0 2 1 (1 / 2)
  have hx₀ : x 0 ≠ 0 := by rw [hx0]; norm_num
  have hΔ_eq : arithGeomDisc (0 : ℝ) 2 1 = 8 := by rw [arithGeomDisc_def]; norm_num
  have hΔ : 0 < arithGeomDisc (0 : ℝ) 2 1 := by rw [hΔ_eq]; norm_num
  have hP : 0 < arithGeomP (0 : ℝ) 1 := by rw [arithGeomP_def]; norm_num
  have hB : arithGeomB (0 : ℝ) 2 1 ≠ 0 * arithGeomRootNeg 0 2 1 := by
    rw [arithGeomB_def, zero_mul]
    norm_num
  have hsqrt8 : √(8 : ℝ) = 2 * √2 := by
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hroot : arithGeomRootPos (0 : ℝ) 2 1 = silverRatio := by
    rw [arithGeomRootPos_def, arithGeomP_def, hΔ_eq, hsqrt8, silverRatio_def]
    ring
  rw [← hroot]
  exact tendsto_shift_div_of_isArithGeomConvRec hx hx₀ hΔ hP hB ρ

/-- On the Behera--Panda balancing arithmetic-geometric convolution sequence
`x := arithGeomConvSeq (4 : ℝ) 4 1 (1 / 4)`, the shifted ratios `x (n + ρ) / x n` converge to
`balancingRootPos ^ ρ` for every `ρ : ℕ`. -/
theorem tendsto_balancing_conv_shift_div (ρ : ℕ) :
    let x := arithGeomConvSeq (4 : ℝ) 4 1 (1 / 4)
    Filter.Tendsto (fun n ↦ x (n + ρ) / x n) Filter.atTop (nhds (balancingRootPos ^ ρ)) := by
  intro x
  have hx : IsArithGeomConvRec (4 : ℝ) 4 1 x :=
    isArithGeomConvRec_arithGeomConvSeq 4 4 1 (1 / 4)
  have hx0 : x 0 = 1 / 4 := arithGeomConvSeq_zero 4 4 1 (1 / 4)
  have hx₀ : x 0 ≠ 0 := by rw [hx0]; norm_num
  have hΔ_eq : arithGeomDisc (4 : ℝ) 4 1 = 32 := by rw [arithGeomDisc_def]; norm_num
  have hΔ : 0 < arithGeomDisc (4 : ℝ) 4 1 := by rw [hΔ_eq]; norm_num
  have hP : 0 < arithGeomP (4 : ℝ) 1 := by rw [arithGeomP_def]; norm_num
  have hsqrt32 : √(32 : ℝ) = 4 * √2 := by
    have h32 : (32 : ℝ) = 4 ^ 2 * 2 := by norm_num
    rw [h32, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hB : arithGeomB (4 : ℝ) 4 1 ≠ 4 * arithGeomRootNeg 4 4 1 := by
    rw [arithGeomB_def, arithGeomRootNeg_def, arithGeomP_def, hΔ_eq, hsqrt32]
    have hsqrt2 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
    intro heq
    linarith
  have hroot : arithGeomRootPos (4 : ℝ) 4 1 = balancingRootPos := by
    rw [arithGeomRootPos_def, arithGeomP_def, hΔ_eq, hsqrt32, balancingRootPos_def]
    ring
  rw [← hroot]
  exact tendsto_shift_div_of_isArithGeomConvRec hx hx₀ hΔ hP hB ρ

end ClassicalRatioLimits

/-! ### 4. Section 3: Parity-Alternating and `m`-Periodic Convolution Recurrences -/

section PeriodicExtensions

variable {R : Type*} [Semiring R]

/-- Parity-alternating full-history arithmetic-geometric convolution recurrence: for even `n`,
`x (n + 1)` uses parameters `(a, d, r)`, and for odd `n`, `x (n + 1)` uses parameters
`(b, c, s)`. -/
def IsParityAltArithGeomConvRec (a d r b c s : R) (x : ℕ → R) : Prop :=
  ∀ n, x (n + 1) =
    if Even n then
      ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k)
    else
      ∑ k ∈ Finset.range (n + 1), arithGeomCoeff b c s k * x (n - k)

/-- Definitional equality for `Papers.arxiv_1503_05301.IsParityAltArithGeomConvRec`. -/
theorem isParityAltArithGeomConvRec_def (a d r b c s : R) (x : ℕ → R) :
    IsParityAltArithGeomConvRec a d r b c s x =
      (∀ n, x (n + 1) =
        if Even n then
          ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k)
        else
          ∑ k ∈ Finset.range (n + 1), arithGeomCoeff b c s k * x (n - k)) := by
  rfl

@[grind =]
theorem isParityAltArithGeomConvRec_iff {a d r b c s : R} {x : ℕ → R} :
    IsParityAltArithGeomConvRec a d r b c s x ↔
      ∀ n, x (n + 1) =
        if Even n then
          ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k)
        else
          ∑ k ∈ Finset.range (n + 1), arithGeomCoeff b c s k * x (n - k) :=
  Iff.rfl

/-- Even-step unfolding of `IsParityAltArithGeomConvRec`. -/
theorem IsParityAltArithGeomConvRec.apply_even {a d r b c s : R} {x : ℕ → R}
    (h : IsParityAltArithGeomConvRec a d r b c s x) {n : ℕ} (hn : Even n) :
    x (n + 1) = ∑ k ∈ Finset.range (n + 1), arithGeomCoeff a d r k * x (n - k) := by
  rw [h n]
  simp only [hn, ↓reduceIte]

/-- Odd-step unfolding of `IsParityAltArithGeomConvRec`. -/
theorem IsParityAltArithGeomConvRec.apply_odd {a d r b c s : R} {x : ℕ → R}
    (h : IsParityAltArithGeomConvRec a d r b c s x) {n : ℕ} (hn : Odd n) :
    x (n + 1) = ∑ k ∈ Finset.range (n + 1), arithGeomCoeff b c s k * x (n - k) := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  rw [h n]
  simp only [hne, ↓reduceIte]

/-- First term `x 1 = a * x 0` of any sequence satisfying
`IsParityAltArithGeomConvRec a d r b c s x`. -/
theorem IsParityAltArithGeomConvRec.apply_one {a d r b c s : R} {x : ℕ → R}
    (h : IsParityAltArithGeomConvRec a d r b c s x) :
    x 1 = a * x 0 := by
  simpa using h.apply_even Even.zero

/-- Second term `x 2 = (b * a + (b + c) * s) * x 0` of any sequence satisfying
`IsParityAltArithGeomConvRec a d r b c s x`. -/
theorem IsParityAltArithGeomConvRec.apply_two {a d r b c s : R} {x : ℕ → R}
    (h : IsParityAltArithGeomConvRec a d r b c s x) :
    x 2 = (b * a + (b + c) * s) * x 0 := by
  have h1 := h.apply_odd (⟨0, rfl⟩ : Odd 1)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, arithGeomCoeff_zero, Nat.sub_self, arithGeomCoeff_one,
    h.apply_one] at h1
  rw [h1, ← mul_assoc b a (x 0), ← add_mul]

/-- Canonical sequence generated from initial value `x₀` by the parity-alternating
arithmetic-geometric convolution recurrence. -/
def parityAltArithGeomConvSeq (a d r b c s x₀ : R) : ℕ → R
  | 0 => x₀
  | n + 1 =>
    if Even n then
      ∑ k ∈ Finset.range (n + 1),
        arithGeomCoeff a d r k * parityAltArithGeomConvSeq a d r b c s x₀ (n - k)
    else
      ∑ k ∈ Finset.range (n + 1),
        arithGeomCoeff b c s k * parityAltArithGeomConvSeq a d r b c s x₀ (n - k)
decreasing_by
  all_goals exact Nat.lt_succ_of_le (Nat.sub_le n k)

/-- Recursive unfolding equation for `Papers.arxiv_1503_05301.parityAltArithGeomConvSeq`. -/
theorem parityAltArithGeomConvSeq_def (a d r b c s x₀ : R) (n : ℕ) :
    parityAltArithGeomConvSeq a d r b c s x₀ n = match n with
      | 0 => x₀
      | m + 1 =>
        if Even m then
          ∑ k ∈ Finset.range (m + 1),
            arithGeomCoeff a d r k * parityAltArithGeomConvSeq a d r b c s x₀ (m - k)
        else
          ∑ k ∈ Finset.range (m + 1),
            arithGeomCoeff b c s k * parityAltArithGeomConvSeq a d r b c s x₀ (m - k) := by
  cases n <;> rw [parityAltArithGeomConvSeq]

@[simp, grind =]
theorem parityAltArithGeomConvSeq_zero (a d r b c s x₀ : R) :
    parityAltArithGeomConvSeq a d r b c s x₀ 0 = x₀ := by
  rw [parityAltArithGeomConvSeq]

@[simp, grind =]
theorem parityAltArithGeomConvSeq_succ (a d r b c s x₀ : R) (n : ℕ) :
    parityAltArithGeomConvSeq a d r b c s x₀ (n + 1) =
      if Even n then
        ∑ k ∈ Finset.range (n + 1),
          arithGeomCoeff a d r k * parityAltArithGeomConvSeq a d r b c s x₀ (n - k)
      else
        ∑ k ∈ Finset.range (n + 1),
          arithGeomCoeff b c s k * parityAltArithGeomConvSeq a d r b c s x₀ (n - k) := by
  rw [parityAltArithGeomConvSeq]

/-- `parityAltArithGeomConvSeq a d r b c s x₀` satisfies
`IsParityAltArithGeomConvRec a d r b c s`. -/
theorem isParityAltArithGeomConvRec_parityAltArithGeomConvSeq (a d r b c s x₀ : R) :
    IsParityAltArithGeomConvRec a d r b c s (parityAltArithGeomConvSeq a d r b c s x₀) :=
  parityAltArithGeomConvSeq_succ a d r b c s x₀

/-- Existence and uniqueness characterization: `x` satisfies
`IsParityAltArithGeomConvRec a d r b c s x` if and only if
`x = parityAltArithGeomConvSeq a d r b c s (x 0)`. -/
theorem isParityAltArithGeomConvRec_iff_eq_seq {a d r b c s : R} {x : ℕ → R} :
    IsParityAltArithGeomConvRec a d r b c s x ↔
      x = parityAltArithGeomConvSeq a d r b c s (x 0) := by
  constructor
  · intro hx
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
        rw [hx m, parityAltArithGeomConvSeq_succ]
        split_ifs <;>
          refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
          rw [ih (m - k) (Nat.lt_succ_of_le (Nat.sub_le m k))]
  · intro h
    rw [h]
    exact isParityAltArithGeomConvRec_parityAltArithGeomConvSeq a d r b c s (x 0)

/-- When the even and odd parameter triples coincide (`b = a, c = d, s = r`),
`IsParityAltArithGeomConvRec` reduces to `IsArithGeomConvRec`. -/
theorem isParityAltArithGeomConvRec_self_iff {a d r : R} {x : ℕ → R} :
    IsParityAltArithGeomConvRec a d r a d r x ↔ IsArithGeomConvRec a d r x := by
  simp [isParityAltArithGeomConvRec_iff, isArithGeomConvRec_iff]

/-- When the even and odd parameter triples coincide, `parityAltArithGeomConvSeq` coincides with
`arithGeomConvSeq`. -/
theorem parityAltArithGeomConvSeq_self (a d r x₀ : R) :
    parityAltArithGeomConvSeq a d r a d r x₀ = arithGeomConvSeq a d r x₀ := by
  have h := isParityAltArithGeomConvRec_self_iff.mp
    (isParityAltArithGeomConvRec_parityAltArithGeomConvSeq a d r a d r x₀)
  rw [isArithGeomConvRec_iff_eq_arithGeomConvSeq.mp h, parityAltArithGeomConvSeq_zero]

/-- `m`-periodic full-history arithmetic-geometric convolution recurrence (`[NeZero m]`): at step
`n`, `x (n + 1)` is formed using the residue-class parameters
`(a (n % m), d (n % m), r (n % m))` in `Fin m`. -/
def IsPeriodicArithGeomConvRec (m : ℕ) [NeZero m] (a d r : Fin m → R) (x : ℕ → R) : Prop :=
  ∀ n, x (n + 1) =
    ∑ k ∈ Finset.range (n + 1),
      arithGeomCoeff
        (a ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
        (d ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
        (r ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) k * x (n - k)

/-- Definitional equality for `Papers.arxiv_1503_05301.IsPeriodicArithGeomConvRec`. -/
theorem isPeriodicArithGeomConvRec_def (m : ℕ) [NeZero m] (a d r : Fin m → R) (x : ℕ → R) :
    IsPeriodicArithGeomConvRec m a d r x =
      (∀ n, x (n + 1) =
        ∑ k ∈ Finset.range (n + 1),
          arithGeomCoeff
            (a ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
            (d ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
            (r ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) k * x (n - k)) := by
  rfl

@[grind =]
theorem isPeriodicArithGeomConvRec_iff {m : ℕ} [NeZero m] {a d r : Fin m → R} {x : ℕ → R} :
    IsPeriodicArithGeomConvRec m a d r x ↔
      ∀ n, x (n + 1) =
        ∑ k ∈ Finset.range (n + 1),
          arithGeomCoeff
            (a ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
            (d ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
            (r ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) k * x (n - k) :=
  Iff.rfl

/-- Canonical sequence generated from initial value `x₀` by the `m`-periodic arithmetic-geometric
convolution recurrence. -/
def periodicArithGeomConvSeq (m : ℕ) [NeZero m] (a d r : Fin m → R) (x₀ : R) : ℕ → R
  | 0 => x₀
  | n + 1 =>
    ∑ k ∈ Finset.range (n + 1),
      arithGeomCoeff
        (a ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
        (d ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
        (r ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) k *
        periodicArithGeomConvSeq m a d r x₀ (n - k)
decreasing_by
  exact Nat.lt_succ_of_le (Nat.sub_le n k)

/-- Recursive unfolding equation for `Papers.arxiv_1503_05301.periodicArithGeomConvSeq`. -/
theorem periodicArithGeomConvSeq_def (m : ℕ) [NeZero m] (a d r : Fin m → R) (x₀ : R) (n : ℕ) :
    periodicArithGeomConvSeq m a d r x₀ n = match n with
      | 0 => x₀
      | j + 1 =>
        ∑ k ∈ Finset.range (j + 1),
          arithGeomCoeff
            (a ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩)
            (d ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩)
            (r ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩) k *
            periodicArithGeomConvSeq m a d r x₀ (j - k) := by
  cases n <;> rw [periodicArithGeomConvSeq]

@[simp, grind =]
theorem periodicArithGeomConvSeq_zero (m : ℕ) [NeZero m] (a d r : Fin m → R) (x₀ : R) :
    periodicArithGeomConvSeq m a d r x₀ 0 = x₀ := by
  rw [periodicArithGeomConvSeq]

@[simp, grind =]
theorem periodicArithGeomConvSeq_succ (m : ℕ) [NeZero m] (a d r : Fin m → R) (x₀ : R) (n : ℕ) :
    periodicArithGeomConvSeq m a d r x₀ (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        arithGeomCoeff
          (a ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
          (d ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
          (r ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) k *
          periodicArithGeomConvSeq m a d r x₀ (n - k) := by
  rw [periodicArithGeomConvSeq]

/-- `periodicArithGeomConvSeq m a d r x₀` satisfies `IsPeriodicArithGeomConvRec m a d r`. -/
theorem isPeriodicArithGeomConvRec_periodicArithGeomConvSeq
    (m : ℕ) [NeZero m] (a d r : Fin m → R) (x₀ : R) :
    IsPeriodicArithGeomConvRec m a d r (periodicArithGeomConvSeq m a d r x₀) :=
  periodicArithGeomConvSeq_succ m a d r x₀

/-- Existence and uniqueness characterization: `x` satisfies `IsPeriodicArithGeomConvRec m a d r x`
if and only if `x = periodicArithGeomConvSeq m a d r (x 0)`. -/
theorem isPeriodicArithGeomConvRec_iff_eq_seq
    {m : ℕ} [NeZero m] {a d r : Fin m → R} {x : ℕ → R} :
    IsPeriodicArithGeomConvRec m a d r x ↔ x = periodicArithGeomConvSeq m a d r (x 0) := by
  constructor
  · intro hx
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ j =>
        rw [hx j, periodicArithGeomConvSeq_succ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ih (j - k) (Nat.lt_succ_of_le (Nat.sub_le j k))]
  · intro h
    rw [h]
    exact isPeriodicArithGeomConvRec_periodicArithGeomConvSeq m a d r (x 0)

/-- When the `m`-periodic parameter families are constant, `IsPeriodicArithGeomConvRec` reduces to
`IsArithGeomConvRec`. -/
theorem isPeriodicArithGeomConvRec_const_iff
    (m : ℕ) [NeZero m] {a₀ d₀ r₀ : R} {x : ℕ → R} :
    IsPeriodicArithGeomConvRec m (fun _ ↦ a₀) (fun _ ↦ d₀) (fun _ ↦ r₀) x ↔
      IsArithGeomConvRec a₀ d₀ r₀ x := by
  rw [isPeriodicArithGeomConvRec_iff, isArithGeomConvRec_iff]

/-- For constant parameter families, `periodicArithGeomConvSeq` coincides with
`arithGeomConvSeq`. -/
theorem periodicArithGeomConvSeq_const (m : ℕ) [NeZero m] (a₀ d₀ r₀ x₀ : R) :
    periodicArithGeomConvSeq m (fun _ ↦ a₀) (fun _ ↦ d₀) (fun _ ↦ r₀) x₀ =
      arithGeomConvSeq a₀ d₀ r₀ x₀ := by
  have h := (isPeriodicArithGeomConvRec_const_iff m).mp
    (isPeriodicArithGeomConvRec_periodicArithGeomConvSeq m
      (fun _ ↦ a₀) (fun _ ↦ d₀) (fun _ ↦ r₀) x₀)
  rw [isArithGeomConvRec_iff_eq_arithGeomConvSeq.mp h, periodicArithGeomConvSeq_zero]

/-- At period `m = 1`, `IsPeriodicArithGeomConvRec 1 a d r x` reduces to
`IsArithGeomConvRec (a 0) (d 0) (r 0) x`. -/
theorem isPeriodicArithGeomConvRec_one_iff {a d r : Fin 1 → R} {x : ℕ → R} :
    IsPeriodicArithGeomConvRec 1 a d r x ↔ IsArithGeomConvRec (a 0) (d 0) (r 0) x := by
  rw [isPeriodicArithGeomConvRec_iff, isArithGeomConvRec_iff]
  refine forall_congr' fun n ↦ ?_
  have h0 : (⟨n % 1, Nat.mod_lt n (NeZero.pos 1)⟩ : Fin 1) = 0 := Subsingleton.elim _ _
  rw [h0]

/-- At period `m = 1`, `periodicArithGeomConvSeq 1 a d r x₀` coincides with
`arithGeomConvSeq (a 0) (d 0) (r 0) x₀`. -/
theorem periodicArithGeomConvSeq_one (a d r : Fin 1 → R) (x₀ : R) :
    periodicArithGeomConvSeq 1 a d r x₀ = arithGeomConvSeq (a 0) (d 0) (r 0) x₀ := by
  have h := isPeriodicArithGeomConvRec_one_iff.mp
    (isPeriodicArithGeomConvRec_periodicArithGeomConvSeq 1 a d r x₀)
  rw [isArithGeomConvRec_iff_eq_arithGeomConvSeq.mp h, periodicArithGeomConvSeq_zero]

/-- At period `m = 2`, `IsPeriodicArithGeomConvRec 2 a d r x` reduces to the parity-alternating
recurrence `IsParityAltArithGeomConvRec (a 0) (d 0) (r 0) (a 1) (d 1) (r 1) x`. -/
theorem isPeriodicArithGeomConvRec_two_iff {a d r : Fin 2 → R} {x : ℕ → R} :
    IsPeriodicArithGeomConvRec 2 a d r x ↔
      IsParityAltArithGeomConvRec (a 0) (d 0) (r 0) (a 1) (d 1) (r 1) x := by
  rw [isPeriodicArithGeomConvRec_iff, isParityAltArithGeomConvRec_iff]
  refine forall_congr' fun n ↦ ?_
  by_cases hn : Even n
  · have hmod : n % 2 = 0 := Nat.even_iff.mp hn
    have hfin : (⟨n % 2, Nat.mod_lt n (NeZero.pos 2)⟩ : Fin 2) = 0 := by
      ext
      exact hmod
    simp only [hn, ↓reduceIte, hfin]
  · have hmod : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
    have hfin : (⟨n % 2, Nat.mod_lt n (NeZero.pos 2)⟩ : Fin 2) = 1 := by
      ext
      exact hmod
    simp only [hn, ↓reduceIte, hfin]

/-- Matrix-tuple form of the `m = 2` reduction from `IsPeriodicArithGeomConvRec` to
`IsParityAltArithGeomConvRec`. -/
theorem isPeriodicArithGeomConvRec_two_vec_iff {a d r b c s : R} {x : ℕ → R} :
    IsPeriodicArithGeomConvRec 2 ![a, b] ![d, c] ![r, s] x ↔
      IsParityAltArithGeomConvRec a d r b c s x := by
  simpa using (isPeriodicArithGeomConvRec_two_iff (a := ![a, b]) (d := ![d, c]) (r := ![r, s])
    (x := x))

/-- At period `m = 2`, `periodicArithGeomConvSeq 2 a d r x₀` coincides with
`parityAltArithGeomConvSeq (a 0) (d 0) (r 0) (a 1) (d 1) (r 1) x₀`. -/
theorem periodicArithGeomConvSeq_two (a d r : Fin 2 → R) (x₀ : R) :
    periodicArithGeomConvSeq 2 a d r x₀ =
      parityAltArithGeomConvSeq (a 0) (d 0) (r 0) (a 1) (d 1) (r 1) x₀ := by
  have h := isPeriodicArithGeomConvRec_two_iff.mp
    (isPeriodicArithGeomConvRec_periodicArithGeomConvSeq 2 a d r x₀)
  rw [isParityAltArithGeomConvRec_iff_eq_seq.mp h, periodicArithGeomConvSeq_zero]

/-- Non-vacuity benchmark for `parityAltArithGeomConvSeq` and `periodicArithGeomConvSeq` with
distinct non-degenerate even/odd parameters (`a = 1, d = 1, r = 2`, `b = 3, c = 1, s = 1`,
`x₀ = 1`, satisfying `a * b * r * s ≠ 0`): `x 1 = 1`, `x 2 = 7`, and `x 3 = 23`. -/
example :
    let x := parityAltArithGeomConvSeq (1 : ℤ) 1 2 3 1 1 1
    let y := periodicArithGeomConvSeq 2 ![1, 3] ![1, 1] ![2, 1] (1 : ℤ)
    (1 : ℤ) * 3 * 2 * 1 ≠ 0 ∧
      x = y ∧
      x 1 = 1 ∧
      x 2 = 7 ∧
      x 3 = 23 := by
  intro x y
  have hy : y = x := periodicArithGeomConvSeq_two ![1, 3] ![1, 1] ![2, 1] (1 : ℤ)
  have hx : IsParityAltArithGeomConvRec (1 : ℤ) 1 2 3 1 1 x :=
    isParityAltArithGeomConvRec_parityAltArithGeomConvSeq 1 1 2 3 1 1 1
  have hx0 : x 0 = 1 := parityAltArithGeomConvSeq_zero 1 1 2 3 1 1 1
  have hx1 : x 1 = 1 := by rw [hx.apply_one, hx0]; norm_num
  have hx2 : x 2 = 7 := by rw [hx.apply_two, hx0]; norm_num
  have hx3 : x 3 = 23 := by
    have hev : Even 2 := ⟨1, rfl⟩
    have hstep := hx.apply_even hev
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hstep
    simp only [Nat.sub_zero, Nat.sub_self, arithGeomCoeff_def, hx0, hx1, hx2] at hstep
    norm_num at hstep
    exact hstep
  exact ⟨by norm_num, hy.symm, hx1, hx2, hx3⟩

end PeriodicExtensions

end Papers.arxiv_1503_05301

end
