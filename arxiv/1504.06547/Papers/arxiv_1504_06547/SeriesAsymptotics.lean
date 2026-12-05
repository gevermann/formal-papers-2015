module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Hill.Asymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_1504_06547.SpectralDefs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1504_06547.HarmonicSums
import Papers.arxiv_1504_06547.IterationAlgebra
import Papers.arxiv_1504_06547.PerturbationIntegrals
import Papers.arxiv_1504_06547.PotentialRegularity
import Papers.arxiv_1504_06547.SecondOrderIntegrals

/-!
# Perturbation Series Symmetry, Denominator Replacement, and Asymptotics

Symmetry, reality, denominator-replacement, bootstrap, and `a.e.` absolutely continuous asymptotic
estimates for the Hill perturbation series `a₁`, `a₂`, `b₁`, `b₂` and `a'₁`, `a'₂`, `b'₁`, `b'₂`
in Alp Arslan Kıraç, *Some inverse problems associated with Hill operator* (`arXiv:1504.06547v1`,
public domain), proved under standard Lean axioms.

## Main declarations

* `hillSeriesA1Prime_eq_hillSeriesA1`, `hillSeriesA2Prime_eq_hillSeriesA2`,
  `im_hillSeriesA1_eq_zero`, `im_hillSeriesA2_eq_zero`, and `hillSeries*_congr_ae`.
* `isLittleO_inv_hillModeShift_sub` and `isLittleO_hillSeries*_sub_unperturbed`.
* `isBigO_hillSeriesB1_of_log_div`, `isLittleO_hillSeriesB2_of_log_div`,
  `isLittleO_hillSeriesB1_of_ae_ac`, and `isLittleO_hillSeriesB2_of_ae_ac`.
* `isLittleO_hillSeriesA1_of_ae_ac`, `isLittleO_hillSeriesA2_of_ae_ac`, `lemmaa12_periodic`,
  `lemmaa12_antiperiodic`, and `not_lemmaa12_printed_neg_sign`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1504.06547v1`, (2.11),
(2.16), (2.17), (2.20), (2.21), (2.22),
Lemma 2.2, (2.32), (2.38), (2.39)).

## Implementation notes

In (2.32) (`main.tex` line 374 of `arXiv:1504.06547v1`), the leading term of
`a₁(λ_{2m+j})` is printed with `-1 / (2π(2m + 2))² * ∫₀¹ q²(x) dx` instead of
`+1 / (2π(2m + 2))² * ∫₀¹ q²(x) dx`; `not_lemmaa12_printed_neg_sign` refutes the printed `-1`
formula on `q(x) = 2 cos(2π x)`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped ComplexConjugate Interval Real Topology

namespace Papers.arxiv_1504_06547

/-! ### 1. Symmetry, Reality, and `a.e.` Congruence -/

/-- Exact equality `a'₁(λ, K) = a₁(λ, K)` of the first-order diagonal perturbation series. -/
theorem hillSeriesA1Prime_eq_hillSeriesA1 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesA1Prime q lam K = hillSeriesA1 q lam K := by
  rw [hillSeriesA1Prime_def, hillSeriesA1_def, ← (forbidTwoNegEquiv (K : ℤ)).tsum_eq]
  exact tsum_congr fun m₁ ↦ by
    simp only [forbidTwoNegEquiv_apply, neg_neg]; rw [mul_comm (hillFourierCoeff q (-m₁.1))]

/-- Exact equality `a'₂(λ, K) = a₂(λ, K)` of the second-order diagonal perturbation series. -/
theorem hillSeriesA2Prime_eq_hillSeriesA2 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesA2Prime q lam K = hillSeriesA2 q lam K := by
  rw [hillSeriesA2Prime_def, hillSeriesA2_def, ← (forbidTwoPairSwapEquiv (K : ℤ)).tsum_eq]
  refine tsum_congr fun p ↦ ?_; simp only [forbidTwoPairSwapEquiv_apply]
  rw [show -(-p.1.1 - p.1.2) = p.1.1 + p.1.2 by ring,
    show -(-p.1.1 - p.1.2 + p.1.2) = p.1.1 by ring,
    show p.1.1 + p.1.2 - p.1.2 = p.1.1 by ring]; ring

/-- Conjugate symmetry `b'₁(λ, K) = star (b₁(λ, K))` for a real-valued potential `q`. -/
theorem hillSeriesB1Prime_eq_star_hillSeriesB1 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesB1Prime q lam K = star (hillSeriesB1 q lam K) := by
  rw [hillSeriesB1Prime_def, hillSeriesB1_def, ← (forbidTwoNegEquiv (K : ℤ)).tsum_eq,
    Complex.star_def, Complex.conj_tsum]; refine tsum_congr fun m₁ ↦ ?_
  simp only [forbidTwoNegEquiv_apply, map_div₀, map_mul, Complex.conj_ofReal, neg_neg]
  have h1 := hillFourierCoeff_neg q m₁.1; have h2 := hillFourierCoeff_neg q ((K : ℤ) - m₁.1)
  rw [Complex.star_def] at h1 h2
  rw [← h1, ← h2, show -((K : ℤ) - m₁.1) = -(K : ℤ) - -m₁.1 by ring]

private def pairNegEquiv (K : ℤ) :
    {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K} ≃
      {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -K} where
  toFun p := ⟨(-p.1.1, -p.1.2), neg_ne_zero.mpr p.2.1, fun h ↦ p.2.2.1 (by dsimp at h; omega),
    fun h ↦ p.2.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.2 (by dsimp at h; omega)⟩
  invFun p := ⟨(-p.1.1, -p.1.2), neg_ne_zero.mpr p.2.1, fun h ↦ p.2.2.1 (by dsimp at h; omega),
    fun h ↦ p.2.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.2 (by dsimp at h; omega)⟩
  left_inv _ := Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))
  right_inv _ := Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))

/-- Conjugate symmetry `b'₂(λ, K) = star (b₂(λ, K))` for a real-valued potential `q`. -/
theorem hillSeriesB2Prime_eq_star_hillSeriesB2 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesB2Prime q lam K = star (hillSeriesB2 q lam K) := by
  rw [hillSeriesB2Prime_def, hillSeriesB2_def, ← (pairNegEquiv (K : ℤ)).tsum_eq,
    Complex.star_def, Complex.conj_tsum]; refine tsum_congr fun p ↦ ?_
  dsimp [pairNegEquiv]; simp only [map_div₀, map_mul, Complex.conj_ofReal, neg_neg]
  have h1 := hillFourierCoeff_neg q p.1.1; have h2 := hillFourierCoeff_neg q p.1.2
  have h3 := hillFourierCoeff_neg q ((K : ℤ) - p.1.1 - p.1.2); rw [Complex.star_def] at h1 h2 h3
  rw [← h1, ← h2, ← h3, show -((K : ℤ) - p.1.1 - p.1.2) = -(K : ℤ) - -p.1.1 - -p.1.2 by ring,
    show -(-p.1.1 + -p.1.2) = p.1.1 + p.1.2 by ring]

/-- The first-order diagonal perturbation series `a₁(λ, K)` is real-valued. -/
theorem im_hillSeriesA1_eq_zero (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    (hillSeriesA1 q lam K).im = 0 := by
  rw [← Complex.conj_eq_iff_im, hillSeriesA1_def, Complex.conj_tsum]
  refine tsum_congr fun m₁ ↦ ?_
  have h1 := hillFourierCoeff_neg q m₁.1; have h2 := hillFourierCoeff_neg q (-m₁.1)
  rw [neg_neg] at h2; rw [Complex.star_def] at h1 h2
  rw [map_div₀, map_mul, ← h1, ← h2, Complex.conj_ofReal, mul_comm]

private def a2ConjEquiv (K : ℤ) :
    {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K} ≃
      {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K} where
  toFun p := ⟨(p.1.1 + p.1.2, -p.1.2), p.2.2.2.1, p.2.2.2.2,
    by dsimp; simpa [add_neg_cancel_right] using p.2.1,
    by dsimp; simpa [add_neg_cancel_right] using p.2.2.1⟩
  invFun p := ⟨(p.1.1 + p.1.2, -p.1.2), p.2.2.2.1, p.2.2.2.2,
    by dsimp; simpa [add_neg_cancel_right] using p.2.1,
    by dsimp; simpa [add_neg_cancel_right] using p.2.2.1⟩
  left_inv _ := Subtype.ext (Prod.ext (by ring) (by ring))
  right_inv _ := Subtype.ext (Prod.ext (by ring) (by ring))

/-- The second-order diagonal perturbation series `a₂(λ, K)` is real-valued. -/
theorem im_hillSeriesA2_eq_zero (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    (hillSeriesA2 q lam K).im = 0 := by
  rw [← Complex.conj_eq_iff_im, hillSeriesA2_def, Complex.conj_tsum]
  symm; rw [← (a2ConjEquiv (K : ℤ)).tsum_eq]; refine tsum_congr fun p ↦ ?_
  have h1 := hillFourierCoeff_neg q p.1.1; have h2 := hillFourierCoeff_neg q p.1.2
  have h3 := hillFourierCoeff_neg q (p.1.1 + p.1.2); rw [Complex.star_def] at h1 h2 h3
  dsimp [a2ConjEquiv]; rw [show -(p.1.1 + p.1.2) - -p.1.2 = -p.1.1 by ring,
    show p.1.1 + p.1.2 + -p.1.2 = p.1.1 by ring,
    show -p.1.1 - p.1.2 = -(p.1.1 + p.1.2) by ring, h3, map_div₀, map_mul, map_mul, map_mul,
    ← h1, ← h2, starRingEnd_self_apply, Complex.conj_ofReal, Complex.conj_ofReal]; ring

/-- Fourier coefficients on `[0, 1]` depend only on the `a.e.` class of `q` on `[0, 1]`. -/
theorem hillFourierCoeff_congr_ae {q₁ q₂ : ℝ → ℝ}
    (h : q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂) (n : ℤ) :
    hillFourierCoeff q₁ n = hillFourierCoeff q₂ n := by
  rw [hillFourierCoeff_eq_integral, hillFourierCoeff_eq_integral]
  have hIoc : q₁ =ᵐ[volume.restrict (uIoc 0 1)] q₂ := by
    rw [uIoc_of_le zero_le_one]; exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h
  exact intervalIntegral.integral_congr_ae
    (((ae_restrict_iff' measurableSet_uIoc).mp hIoc).mono fun x hx hmem ↦ by rw [hx hmem])

/-- `a.e.` congruence on `[0, 1]` for `hillSeriesA1`. -/
theorem hillSeriesA1_congr_ae {q₁ q₂ : ℝ → ℝ} (h : q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂)
    (lam : ℝ) (K : ℕ) : hillSeriesA1 q₁ lam K = hillSeriesA1 q₂ lam K := by
  rw [hillSeriesA1_def, hillSeriesA1_def, funext (hillFourierCoeff_congr_ae h)]

/-- `a.e.` congruence on `[0, 1]` for `hillSeriesA2`. -/
theorem hillSeriesA2_congr_ae {q₁ q₂ : ℝ → ℝ} (h : q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂)
    (lam : ℝ) (K : ℕ) : hillSeriesA2 q₁ lam K = hillSeriesA2 q₂ lam K := by
  rw [hillSeriesA2_def, hillSeriesA2_def, funext (hillFourierCoeff_congr_ae h)]

/-- `a.e.` congruence on `[0, 1]` for `hillSeriesB1`. -/
theorem hillSeriesB1_congr_ae {q₁ q₂ : ℝ → ℝ} (h : q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂)
    (lam : ℝ) (K : ℕ) : hillSeriesB1 q₁ lam K = hillSeriesB1 q₂ lam K := by
  rw [hillSeriesB1_def, hillSeriesB1_def, funext (hillFourierCoeff_congr_ae h)]

/-- `a.e.` congruence on `[0, 1]` for `hillSeriesB2`. -/
theorem hillSeriesB2_congr_ae {q₁ q₂ : ℝ → ℝ} (h : q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂)
    (lam : ℝ) (K : ℕ) : hillSeriesB2 q₁ lam K = hillSeriesB2 q₂ lam K := by
  rw [hillSeriesB2_def, hillSeriesB2_def, funext (hillFourierCoeff_congr_ae h)]

/-- `a.e.` congruence on `[0, 1]` for `hillSeriesB1Prime`. -/
theorem hillSeriesB1Prime_congr_ae {q₁ q₂ : ℝ → ℝ} (h : q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂)
    (lam : ℝ) (K : ℕ) : hillSeriesB1Prime q₁ lam K = hillSeriesB1Prime q₂ lam K := by
  rw [hillSeriesB1Prime_def, hillSeriesB1Prime_def, funext (hillFourierCoeff_congr_ae h)]

/-- `a.e.` congruence on `[0, 1]` for `hillSeriesB2Prime`. -/
theorem hillSeriesB2Prime_congr_ae {q₁ q₂ : ℝ → ℝ} (h : q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂)
    (lam : ℝ) (K : ℕ) : hillSeriesB2Prime q₁ lam K = hillSeriesB2Prime q₂ lam K := by
  rw [hillSeriesB2Prime_def, hillSeriesB2Prime_def, funext (hillFourierCoeff_congr_ae h)]

/-! ### 2. Unperturbed Series Identities and Denominator Replacement -/

/-- Evaluation of `hillSeriesA1` at the unperturbed eigenvalue `(Kπ)²`. -/
theorem hillSeriesA1_unperturbed (q : ℝ → ℝ) (K : ℕ) :
    hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K =
      (1 / (4 * (π : ℂ) ^ 2)) * ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
        hillFourierCoeff q m₁ * hillFourierCoeff q (-m₁) / ((m₁ : ℂ) * ((K : ℂ) - m₁)) := by
  rw [hillSeriesA1_def, ← tsum_mul_left]; refine tsum_congr fun _ ↦ ?_
  rw [hillModeShift_unperturbed]; push_cast; simp only [div_eq_mul_inv, mul_inv, one_mul]; ring

/-- Evaluation of `hillSeriesA2` at the unperturbed eigenvalue `(Kπ)²`. -/
theorem hillSeriesA2_unperturbed (q : ℝ → ℝ) (K : ℕ) :
    hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K = (2 * (π : ℂ)) ^ (-4 : ℤ) *
      ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
        hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 *
          hillFourierCoeff q (-p.1.1 - p.1.2) / (((p.1.1 : ℂ) * ((K : ℂ) - p.1.1)) *
            (((p.1.1 + p.1.2 : ℤ) : ℂ) * ((K : ℂ) - ((p.1.1 + p.1.2 : ℤ) : ℂ)))) := by
  rw [hillSeriesA2_def, ← tsum_mul_left]; refine tsum_congr fun _ ↦ ?_
  rw [hillModeShift_unperturbed, hillModeShift_unperturbed,
    show (2 * (π : ℂ)) ^ (-4 : ℤ) = ((4 * (π : ℂ) ^ 2) * (4 * (π : ℂ) ^ 2))⁻¹ by
      rw [zpow_neg, zpow_ofNat]; congr 1; ring]
  push_cast; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Evaluation of `hillSeriesB1` at the unperturbed eigenvalue `(Kπ)²`. -/
theorem hillSeriesB1_unperturbed (q : ℝ → ℝ) (K : ℕ) :
    hillSeriesB1 q (((K : ℝ) * Real.pi) ^ 2) K =
      (1 / (4 * (π : ℂ) ^ 2)) * ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
        hillFourierCoeff q m₁ * hillFourierCoeff q ((K : ℤ) - m₁) /
          ((m₁ : ℂ) * ((K : ℂ) - m₁)) := by
  rw [hillSeriesB1_def, ← tsum_mul_left]; refine tsum_congr fun _ ↦ ?_
  rw [hillModeShift_unperturbed]; push_cast; simp only [div_eq_mul_inv, mul_inv, one_mul]; ring

/-- Evaluation of `hillSeriesB1Prime` at the unperturbed eigenvalue `(Kπ)²`. -/
theorem hillSeriesB1Prime_unperturbed (q : ℝ → ℝ) (K : ℕ) :
    hillSeriesB1Prime q (((K : ℝ) * Real.pi) ^ 2) K =
      (1 / (4 * (π : ℂ) ^ 2)) * ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
        hillFourierCoeff q m₁ * hillFourierCoeff q (-(K : ℤ) - m₁) /
          ((m₁ : ℂ) * (-(K : ℂ) - m₁)) := by
  rw [hillSeriesB1Prime_def, ← tsum_mul_left]; refine tsum_congr fun m₁ ↦ ?_
  rw [hillModeShift_unperturbed]; push_cast
  rw [show (4 : ℂ) * (π : ℂ) ^ 2 * -(m₁.1 : ℂ) * ((K : ℂ) - -(m₁.1 : ℂ)) =
      (4 * (π : ℂ) ^ 2) * ((m₁.1 : ℂ) * (-(K : ℂ) - m₁.1)) by ring]
  simp only [div_eq_mul_inv, mul_inv, one_mul]; ring

private lemma eventually_le_two_pi_sq_mul_sub_one (C₀ : ℝ) :
    ∀ᶠ K : ℕ in atTop, C₀ ≤ 2 * Real.pi ^ 2 * ((K : ℝ) - 1) := by
  filter_upwards [eventually_ge_atTop (⌈max C₀ 0⌉₊ + 2)] with K hK
  have hK_real : (⌈max C₀ 0⌉₊ : ℝ) + 2 ≤ K := by exact_mod_cast hK
  have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [le_max_left C₀ 0, Nat.le_ceil (max C₀ 0),
    (Nat.cast_nonneg ⌈max C₀ 0⌉₊ : (0 : ℝ) ≤ ⌈max C₀ 0⌉₊)]

private lemma abs_hillModeShift_ge {K : ℕ} (hK : 1 ≤ K) {lam c : ℝ}
    (hlam : |lam - ((K : ℝ) * Real.pi) ^ 2| ≤ c) (hc_bd : c ≤ 2 * Real.pi ^ 2 * ((K : ℝ) - 1))
    {k : ℤ} (hk0 : k ≠ 0) (hkK : k ≠ (K : ℤ)) :
    2 * Real.pi ^ 2 * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k| := by
  have hsep := ODE.abs_mul_sub_ge_sub_one hK hk0 hkK
  have htri := abs_sub_abs_le_abs_sub (hillModeShift (((K : ℝ) * Real.pi) ^ 2) K k)
    (hillModeShift (((K : ℝ) * Real.pi) ^ 2) K k - hillModeShift lam K k)
  rw [sub_sub_cancel, ← neg_sub (hillModeShift lam K k), abs_neg,
    show hillModeShift lam K k - hillModeShift (((K : ℝ) * Real.pi) ^ 2) K k =
      lam - ((K : ℝ) * Real.pi) ^ 2 by rw [hillModeShift_apply, hillModeShift_apply]; ring,
    hillModeShift_unperturbed, mul_assoc (4 * Real.pi ^ 2), abs_mul,
    abs_of_pos (by positivity)] at htri
  linarith [hc_bd.trans (mul_le_mul_of_nonneg_left hsep (by positivity))]

private lemma inv_hillModeShift_sub_summary {K : ℕ} (hK : 2 ≤ K) {lam : ℝ}
    (hlam : |lam - ((K : ℝ) * Real.pi) ^ 2| ≤ 2 * Real.pi ^ 2 * ((K : ℝ) - 1)) :
    Summable (fun m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)} ↦
      |(hillModeShift lam K m₁.1)⁻¹ - (hillModeShift (((K : ℝ) * Real.pi) ^ 2) K m₁.1)⁻¹|) ∧
    (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
      |(hillModeShift lam K m₁.1)⁻¹ - (hillModeShift (((K : ℝ) * Real.pi) ^ 2) K m₁.1)⁻¹|) ≤
      (2 / Real.pi ^ 4) * |lam - ((K : ℝ) * Real.pi) ^ 2| * ((K : ℝ) ^ 2)⁻¹ := by
  let μ₀ : ℝ := ((K : ℝ) * Real.pi) ^ 2; let δ := |lam - μ₀|
  have hdom : ∀ m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
      |(hillModeShift lam K m₁.1)⁻¹ - (hillModeShift μ₀ K m₁.1)⁻¹| ≤
        (δ / (8 * Real.pi ^ 4)) * ((m₁ : ℝ) ^ 2 * ((K : ℝ) - m₁) ^ 2)⁻¹ := fun m₁ ↦ by
    have hm_pos : 0 < |(m₁.1 : ℝ) * ((K : ℝ) - m₁.1)| := abs_pos.mpr (mul_ne_zero
      (Int.cast_ne_zero.mpr m₁.2.1) (sub_ne_zero.mpr (by exact_mod_cast m₁.2.2.symm)))
    have h1 := abs_hillModeShift_ge (by omega) le_rfl hlam m₁.2.1 m₁.2.2
    have h0 : |hillModeShift μ₀ K m₁.1| = 4 * Real.pi ^ 2 * |(m₁.1 : ℝ) * ((K : ℝ) - m₁.1)| := by
      dsimp [μ₀]; rw [hillModeShift_unperturbed, mul_assoc (4 * Real.pi ^ 2), abs_mul,
        abs_of_pos (by positivity)]
    rw [inv_sub_inv (abs_pos.mp ((mul_pos (by positivity) hm_pos).trans_le h1))
        (abs_pos.mp (by rw [h0]; positivity)),
      show hillModeShift μ₀ K m₁.1 - hillModeShift lam K m₁.1 = -(lam - μ₀) by
        rw [hillModeShift_apply, hillModeShift_apply]; ring, abs_div, abs_neg, abs_mul, h0]
    have hden_pos : 0 < 8 * Real.pi ^ 4 * ((m₁.1 : ℝ) ^ 2 * ((K : ℝ) - m₁.1) ^ 2) := by
      have : 0 < (m₁.1 : ℝ) ^ 2 * ((K : ℝ) - m₁.1) ^ 2 := by rw [← mul_pow, ← sq_abs]; positivity
      positivity
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hden_pos
      ((by rw [abs_mul, ← sq_abs (m₁.1 : ℝ), ← sq_abs ((K : ℝ) - m₁.1)]; ring :
        8 * Real.pi ^ 4 * ((m₁.1 : ℝ) ^ 2 * ((K : ℝ) - m₁.1) ^ 2) =
          (2 * Real.pi ^ 2 * |(m₁.1 : ℝ) * ((K : ℝ) - m₁.1)|) *
            (4 * Real.pi ^ 2 * |(m₁.1 : ℝ) * ((K : ℝ) - m₁.1)|)).trans_le
        (mul_le_mul_of_nonneg_right h1 (by positivity)))).trans_eq
      (by rw [div_eq_mul_inv, mul_inv_rev]; ring)
  have hs_maj := (summable_inv_sq_mul_sub_sq K hK).mul_left (δ / (8 * Real.pi ^ 4))
  have hs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom hs_maj
  exact ⟨hs, (((hs.tsum_le_tsum hdom hs_maj).trans_eq tsum_mul_left).trans
    (mul_le_mul_of_nonneg_left (tsum_inv_sq_mul_sub_sq_le K hK) (by positivity))).trans_eq
    (by ring)⟩

/-- High-frequency `o(K⁻²)` estimate for the sum of shifted reciprocal denominator differences. -/
theorem isLittleO_inv_hillModeShift_sub {lam : ℕ → ℝ}
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
      |(hillModeShift (lam K) K m₁.1)⁻¹ -
        (hillModeShift (((K : ℝ) * Real.pi) ^ 2) K m₁.1)⁻¹|) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hlim : Tendsto (fun K : ℕ ↦ (2 / Real.pi ^ 4) * |lam K - ((K : ℝ) * Real.pi) ^ 2|)
      atTop (𝓝 0) := by simpa using hlam.norm.const_mul (2 / Real.pi ^ 4)
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε, Metric.tendsto_nhds.1 hlam 1 one_pos,
    eventually_ge_atTop 2, eventually_le_two_pi_sq_mul_sub_one 1] with K hKε hK1 hK2 hKtop
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hKε
  rw [dist_zero_right, Real.norm_eq_abs] at hK1
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (inv_hillModeShift_sub_summary hK2 (hK1.le.trans hKtop)).2.trans
    (mul_le_mul_of_nonneg_right hKε.le (by positivity))

/-- Reflected `-K` `o(K⁻²)` estimate for the sum of shifted reciprocal denominator differences. -/
theorem isLittleO_inv_hillModeShift_neg_sub {lam : ℕ → ℝ}
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
      |(hillModeShift (lam K) K (-m₁.1))⁻¹ -
        (hillModeShift (((K : ℝ) * Real.pi) ^ 2) K (-m₁.1))⁻¹|) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  refine (isLittleO_inv_hillModeShift_sub hlam).congr' (Eventually.of_forall fun K ↦ ?_)
    EventuallyEq.rfl
  dsimp only; symm; rw [← (forbidTwoNegEquiv (K : ℤ)).tsum_eq]
  exact tsum_congr fun _ ↦ by simp [forbidTwoNegEquiv_apply]

private lemma isLittleO_of_eq_star {f g : ℕ → ℂ} {h : ℕ → ℝ} (hfg : ∀ K, f K = star (g K))
    (ho : g =o[atTop] h) : f =o[atTop] h := by
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  exact fun ε hε ↦ (ho hε).mono fun K hK ↦ by rwa [hfg K, norm_star]
private lemma summable_and_tsum_abs_inv_hillModeShift {K : ℕ} (hK : 2 ≤ K) {μ : ℝ}
    (hμ : |μ - ((K : ℝ) * Real.pi) ^ 2| ≤ 2 * Real.pi ^ 2 * ((K : ℝ) - 1)) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ |(hillModeShift μ K m.1)⁻¹|) ∧
    (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, |(hillModeShift μ K m.1)⁻¹|) ≤ 4 / Real.pi ^ 2 := by
  have hpt : ∀ m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      |(hillModeShift μ K m.1)⁻¹| ≤ (2 * Real.pi ^ 2)⁻¹ * (|(m.1 : ℝ) * ((K : ℝ) - m.1)|)⁻¹ :=
    fun m ↦ by
      have hm_pos : 0 < |(m.1 : ℝ) * ((K : ℝ) - m.1)| := abs_pos.mpr (mul_ne_zero
        (Int.cast_ne_zero.mpr m.2.1) (sub_ne_zero.mpr (by exact_mod_cast m.2.2.symm)))
      rw [abs_inv]; exact (inv_anti₀ (by positivity)
        (abs_hillModeShift_ge (by omega) le_rfl hμ m.2.1 m.2.2)).trans_eq (by rw [mul_inv])
  have hmaj := (summable_inv_abs_mul_sub K hK).mul_left (2 * Real.pi ^ 2)⁻¹
  have hs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt hmaj
  have hdiv1 : (Real.log K + 1) / (K : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < K)])
  refine ⟨hs, (((hs.tsum_le_tsum hpt hmaj).trans_eq tsum_mul_left).trans
    (mul_le_mul_of_nonneg_left (tsum_inv_abs_mul_sub_le K hK) (by positivity))).trans ?_⟩
  exact (by ring : (2 * Real.pi ^ 2)⁻¹ * (8 * (Real.log K + 1) / K) =
    (4 / Real.pi ^ 2) * ((Real.log K + 1) / K)).trans_le
    ((mul_le_mul_of_nonneg_left hdiv1 (by positivity)).trans_eq (mul_one _))
private lemma isLittleO_tsum_single_sub_unperturbed {lam : ℕ → ℝ} (N : ℕ → ℤ → ℂ) {C : ℝ}
    (hN : ∀ K m, ‖N K m‖ ≤ C)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦
      (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)}, N K m₁.1 / (hillModeShift (lam K) K m₁.1 : ℂ)) -
      (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
        N K m₁.1 / (hillModeShift (((K : ℝ) * Real.pi) ^ 2) K m₁.1 : ℂ))) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hC0 : 0 ≤ C := (norm_nonneg (N 0 0)).trans (hN 0 0)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO
    ((isLittleO_inv_hillModeShift_sub hlam).const_mul_left C)
  filter_upwards [Metric.tendsto_nhds.1 hlam 1 one_pos, eventually_ge_atTop 2,
    eventually_le_two_pi_sq_mul_sub_one 1] with K hK1 hK2 hKtop
  let μ₀ : ℝ := ((K : ℝ) * Real.pi) ^ 2; rw [one_mul]
  rw [dist_zero_right, Real.norm_eq_abs] at hK1
  have hbd : |lam K - μ₀| ≤ 2 * Real.pi ^ 2 * ((K : ℝ) - 1) := hK1.le.trans hKtop
  have hs_single : ∀ μ : ℝ, |μ - μ₀| ≤ 2 * Real.pi ^ 2 * ((K : ℝ) - 1) →
      Summable (fun m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)} ↦
        N K m₁.1 / (hillModeShift μ K m₁.1 : ℂ)) := fun μ hμ ↦
    Summable.of_norm_bounded ((summable_and_tsum_abs_inv_hillModeShift hK2 hμ).1.mul_left C)
      fun m₁ ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← abs_inv]
        exact mul_le_mul_of_nonneg_right (hN K m₁.1) (abs_nonneg _)
  obtain ⟨hs_diff, _⟩ := inv_hillModeShift_sub_summary hK2 hbd
  rw [← (hs_single (lam K) hbd).tsum_sub (hs_single μ₀ (by rw [sub_self, abs_zero]; linarith))]
  have hpt : ∀ m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
      ‖N K m₁.1 / (hillModeShift (lam K) K m₁.1 : ℂ) - N K m₁.1 / (hillModeShift μ₀ K m₁.1 : ℂ)‖ ≤
        C * |(hillModeShift (lam K) K m₁.1)⁻¹ - (hillModeShift μ₀ K m₁.1)⁻¹| := fun m₁ ↦ by
    rw [show N K m₁.1 / (hillModeShift (lam K) K m₁.1 : ℂ) -
        N K m₁.1 / (hillModeShift μ₀ K m₁.1 : ℂ) = N K m₁.1 * (((hillModeShift (lam K) K m₁.1)⁻¹ -
          (hillModeShift μ₀ K m₁.1)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hN K m₁.1) (abs_nonneg _)
  have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hs_diff.mul_left C)
  rw [Real.norm_of_nonneg (mul_nonneg hC0 (tsum_nonneg fun _ ↦ abs_nonneg _))]
  exact ((norm_tsum_le_tsum_norm hs_norm).trans
    (hs_norm.tsum_le_tsum hpt (hs_diff.mul_left C))).trans_eq tsum_mul_left
private lemma norm_prod_hillFourierCoeff_le (q : ℝ → ℝ) (a b : ℤ) :
    ‖hillFourierCoeff q a * hillFourierCoeff q b‖ ≤ (∫ x in (0 : ℝ)..1, |q x|) ^ 2 := by
  rw [norm_mul, sq]; exact mul_le_mul (norm_hillFourierCoeff_le q a)
    (norm_hillFourierCoeff_le q b) (norm_nonneg _)
    ((norm_nonneg (hillFourierCoeff q 0)).trans (norm_hillFourierCoeff_le q 0))

/-- Denominator replacement `hillSeriesA1 q (lam K) K - hillSeriesA1 q ((Kπ)²) K = o(K⁻²)`. -/
theorem isLittleO_hillSeriesA1_sub_unperturbed (q : ℝ → ℝ) {lam : ℕ → ℝ}
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesA1 q (lam K) K - hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  simpa only [hillSeriesA1_def] using isLittleO_tsum_single_sub_unperturbed
    (fun _ m ↦ hillFourierCoeff q m * hillFourierCoeff q (-m))
    (fun _ m ↦ norm_prod_hillFourierCoeff_le q m (-m)) hlam

/-- Denominator replacement `hillSeriesB1 q (lam K) K - hillSeriesB1 q ((Kπ)²) K = o(K⁻²)`. -/
theorem isLittleO_hillSeriesB1_sub_unperturbed (q : ℝ → ℝ) {lam : ℕ → ℝ}
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesB1 q (lam K) K - hillSeriesB1 q (((K : ℝ) * Real.pi) ^ 2) K) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  simpa only [hillSeriesB1_def] using isLittleO_tsum_single_sub_unperturbed
    (fun K m ↦ hillFourierCoeff q m * hillFourierCoeff q ((K : ℤ) - m))
    (fun K m ↦ norm_prod_hillFourierCoeff_le q m ((K : ℤ) - m)) hlam

/-- Denominator replacement
`hillSeriesB1Prime q (lam K) K - hillSeriesB1Prime q ((Kπ)²) K = o(K⁻²)`. -/
theorem isLittleO_hillSeriesB1Prime_sub_unperturbed (q : ℝ → ℝ) {lam : ℕ → ℝ}
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesB1Prime q (lam K) K -
      hillSeriesB1Prime q (((K : ℝ) * Real.pi) ^ 2) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) :=
  isLittleO_of_eq_star (fun _ ↦ by
      rw [hillSeriesB1Prime_eq_star_hillSeriesB1, hillSeriesB1Prime_eq_star_hillSeriesB1,
        star_sub]) (isLittleO_hillSeriesB1_sub_unperturbed q hlam)

/-- Denominator replacement `hillSeriesA2 q (lam K) K - hillSeriesA2 q ((Kπ)²) K = o(K⁻²)`. -/
theorem isLittleO_hillSeriesA2_sub_unperturbed (q : ℝ → ℝ) {lam : ℕ → ℝ}
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesA2 q (lam K) K - hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  let M := ∫ x in (0 : ℝ)..1, |q x|
  have hM0 : 0 ≤ M := (norm_nonneg (hillFourierCoeff q 0)).trans (norm_hillFourierCoeff_le q 0)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO
    ((isLittleO_inv_hillModeShift_sub hlam).const_mul_left (M ^ 3 * (8 / Real.pi ^ 2)))
  filter_upwards [Metric.tendsto_nhds.1 hlam 1 one_pos, eventually_ge_atTop 2,
    eventually_le_two_pi_sq_mul_sub_one 1] with K hK1 hK2 hKtop
  let S := {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}; let μ₀ : ℝ := ((K : ℝ) * Real.pi) ^ 2
  rw [one_mul]; rw [dist_zero_right, Real.norm_eq_abs] at hK1
  have hbd : |lam K - μ₀| ≤ 2 * Real.pi ^ 2 * ((K : ℝ) - 1) := hK1.le.trans hKtop
  let g₁ : S → ℝ := fun m ↦ |(hillModeShift (lam K) K m.1)⁻¹|
  let g₀ : S → ℝ := fun m ↦ |(hillModeShift μ₀ K m.1)⁻¹|
  let dg : S → ℝ := fun m ↦ |(hillModeShift (lam K) K m.1)⁻¹ - (hillModeShift μ₀ K m.1)⁻¹|
  obtain ⟨hsg₁, hts_g₁⟩ := summable_and_tsum_abs_inv_hillModeShift hK2 hbd
  obtain ⟨hsg₀, hts_g₀⟩ := summable_and_tsum_abs_inv_hillModeShift hK2
    (by rw [sub_self, abs_zero]; linarith)
  obtain ⟨hsdg, _⟩ := inv_hillModeShift_sub_summary hK2 hbd
  have hgn₁ := hsg₁.congr fun _ ↦ (Real.norm_of_nonneg (abs_nonneg _)).symm
  have hgn₀ := hsg₀.congr fun _ ↦ (Real.norm_of_nonneg (abs_nonneg _)).symm
  have hgnd := hsdg.congr fun _ ↦ (Real.norm_of_nonneg (abs_nonneg _)).symm
  let num : S × S → ℂ := fun r ↦
    hillFourierCoeff q r.1.1 * hillFourierCoeff q (r.2.1 - r.1.1) * hillFourierCoeff q (-r.2.1)
  have hnum_le : ∀ r, ‖num r‖ ≤ M ^ 3 := fun r ↦ by
    dsimp [num]; rw [norm_mul]
    exact (mul_le_mul (norm_prod_hillFourierCoeff_le q _ _) (norm_hillFourierCoeff_le q _)
      (norm_nonneg _) (sq_nonneg M)).trans_eq (by ring)
  have hreidx : ∀ μ : ℝ, hillSeriesA2 q μ K =
      ∑' r : S × S, num r / ((hillModeShift μ K r.1.1 : ℂ) * (hillModeShift μ K r.2.1 : ℂ)) :=
    fun μ ↦ by
      rw [hillSeriesA2_def, ← (forbidTwoPairEquiv (K : ℤ)).symm.tsum_eq]
      refine tsum_congr fun r ↦ ?_; simp only [forbidTwoPairEquiv_symm_apply, num]
      rw [show r.1.1 + (r.2.1 - r.1.1) = r.2.1 by ring,
        show -r.1.1 - (r.2.1 - r.1.1) = -r.2.1 by ring]
  have hs_q : ∀ (μ : ℝ) (g : S → ℝ), Summable (fun m ↦ ‖g m‖) →
      (∀ m, |(hillModeShift μ K m.1)⁻¹| = g m) → Summable (fun r : S × S ↦
        num r / ((hillModeShift μ K r.1.1 : ℂ) * (hillModeShift μ K r.2.1 : ℂ))) :=
    fun μ g hgn hg_eq ↦ Summable.of_norm_bounded
      ((summable_mul_of_summable_norm hgn hgn).mul_left (M ^ 3)) fun r ↦ by
        rw [norm_div, norm_mul (hillModeShift μ K r.1.1 : ℂ), Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv, mul_inv,
          ← abs_inv, ← abs_inv, hg_eq r.1, hg_eq r.2]
        exact mul_le_mul_of_nonneg_right (hnum_le r)
          (mul_nonneg (hg_eq _ ▸ abs_nonneg _) (hg_eq _ ▸ abs_nonneg _))
  rw [hreidx (lam K), hreidx μ₀,
    ← (hs_q (lam K) g₁ hgn₁ fun _ ↦ rfl).tsum_sub (hs_q μ₀ g₀ hgn₀ fun _ ↦ rfl)]
  let majQ : S × S → ℝ := fun r ↦ M ^ 3 * (dg r.1 * g₁ r.2 + g₀ r.1 * dg r.2)
  have hs_majQ : Summable majQ := ((summable_mul_of_summable_norm hgnd hgn₁).add
    (summable_mul_of_summable_norm hgn₀ hgnd)).mul_left (M ^ 3)
  have hpt : ∀ r : S × S,
      ‖num r / ((hillModeShift (lam K) K r.1.1 : ℂ) * (hillModeShift (lam K) K r.2.1 : ℂ)) -
        num r / ((hillModeShift μ₀ K r.1.1 : ℂ) * (hillModeShift μ₀ K r.2.1 : ℂ))‖ ≤ majQ r :=
    fun r ↦ by
      rw [show ∀ (z : ℂ) (a₁ a₀ b₁ b₀ : ℝ),
          z / ((a₁ : ℂ) * (b₁ : ℂ)) - z / ((a₀ : ℂ) * (b₀ : ℂ)) =
            z * (((a₁⁻¹ * b₁⁻¹ - a₀⁻¹ * b₀⁻¹ : ℝ) : ℂ)) from fun _ _ _ _ _ ↦ by
        simp only [div_eq_mul_inv, mul_inv]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hnum_le r) ?_ (abs_nonneg _) (pow_nonneg hM0 3)
      exact (by ring_nf : _ = |((hillModeShift (lam K) K r.1.1)⁻¹ -
          (hillModeShift μ₀ K r.1.1)⁻¹) * (hillModeShift (lam K) K r.2.1)⁻¹ +
        (hillModeShift μ₀ K r.1.1)⁻¹ *
          ((hillModeShift (lam K) K r.2.1)⁻¹ - (hillModeShift μ₀ K r.2.1)⁻¹)|).trans_le
        ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
  have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hs_majQ
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _))]
  calc _ ≤ ∑' r, majQ r :=
        (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hpt hs_majQ)
    _ = M ^ 3 * ((∑' m, dg m) * (∑' m, g₁ m) + (∑' m, g₀ m) * (∑' m, dg m)) := by
        dsimp only [majQ]; rw [tsum_mul_left,
          (summable_mul_of_summable_norm hgnd hgn₁).tsum_add
            (summable_mul_of_summable_norm hgn₀ hgnd),
          ← tsum_mul_tsum_of_summable_norm hgnd hgn₁, ← tsum_mul_tsum_of_summable_norm hgn₀ hgnd]
    _ ≤ M ^ 3 * ((∑' m, dg m) * (4 / Real.pi ^ 2) + (4 / Real.pi ^ 2) * (∑' m, dg m)) := by gcongr
    _ = M ^ 3 * (8 / Real.pi ^ 2) * ∑' m, dg m := by ring

/-! ### 3. Bootstrap Estimates and `a.e.` Absolutely Continuous Decay -/

private lemma log_add_one_div_antitone {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (Real.log y + 1) / y ≤ (Real.log x + 1) / x := by
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by linarith
  have hmul : x * Real.log (y / x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy0 hx0)) hx0.le
    rwa [mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one] at this
  rw [div_le_div_iff₀ hy0 hx0, ← mul_div_cancel₀ y hx0.ne',
    Real.log_mul hx0.ne' (div_pos hy0 hx0).ne', mul_div_cancel₀ _ hx0.ne']
  nlinarith [Real.log_nonneg hx]

private lemma tendsto_log_add_one_cube_div_atTop :
    Tendsto (fun K : ℕ ↦ (Real.log K + 1) ^ 3 / (K : ℝ)) atTop (𝓝 0) := by
  have hpow : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ Real.log x ^ k / x) atTop (𝓝 0) := fun k ↦ by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have hsum := (((hpow 3).add ((hpow 2).const_mul 3)).add ((hpow 1).const_mul 3)).add (hpow 0)
  simp only [mul_zero, add_zero] at hsum
  exact (hsum.congr fun x ↦ by simp only [pow_zero, pow_one]; ring :
    Tendsto (fun x : ℝ ↦ (Real.log x + 1) ^ 3 / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop

/-- Bootstrap `O(log K / K²)` bound for `hillSeriesB1` under logarithmic Fourier decay. -/
theorem isBigO_hillSeriesB1_of_log_div {q : ℝ → ℝ} {lam : ℕ → ℝ} {C₀ C₁ : ℝ}
    (hlam : ∀ᶠ K in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C₀)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖hillFourierCoeff q k‖ ≤ C₁ * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|) :
    (fun K : ℕ ↦ hillSeriesB1 q (lam K) K) =O[atTop] (fun K : ℕ ↦ Real.log K / (K : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (192 * C₁ ^ 2 / (2 * Real.pi ^ 2)) ?_
  filter_upwards [hlam, eventually_ge_atTop 2, eventually_le_two_pi_sq_mul_sub_one C₀]
    with K hKlam hK2 hKtop
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
    (sq_nonneg _)), hillSeriesB1_def]
  exact (norm_tsum_b1_le K hK2 (hillFourierCoeff q) (fun k ↦ (hillModeShift (lam K) K k : ℂ))
    (d := 2 * Real.pi ^ 2) (by positivity) hc fun k hk0 hkK ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_hillModeShift_ge (by omega) hKlam hKtop hk0 hkK).trans_eq (by ring)

/-- Bootstrap `O(log K / K²)` bound for `hillSeriesB1Prime` under logarithmic Fourier decay. -/
theorem isBigO_hillSeriesB1Prime_of_log_div {q : ℝ → ℝ} {lam : ℕ → ℝ} {C₀ C₁ : ℝ}
    (hlam : ∀ᶠ K in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C₀)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖hillFourierCoeff q k‖ ≤ C₁ * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|) :
    (fun K : ℕ ↦ hillSeriesB1Prime q (lam K) K) =O[atTop]
      (fun K : ℕ ↦ Real.log K / (K : ℝ) ^ 2) := by
  obtain ⟨c, hc_ev⟩ := Asymptotics.isBigO_iff.mp (isBigO_hillSeriesB1_of_log_div hlam hc)
  exact Asymptotics.isBigO_iff.mpr ⟨c, hc_ev.mono fun K hK ↦ by
    rwa [hillSeriesB1Prime_eq_star_hillSeriesB1, norm_star]⟩

/-- Bootstrap `o(K⁻²)` bound for `hillSeriesB2` under logarithmic Fourier decay. -/
theorem isLittleO_hillSeriesB2_of_log_div {q : ℝ → ℝ} {lam : ℕ → ℝ} {C₀ C₁ : ℝ}
    (hlam : ∀ᶠ K in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C₀)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖hillFourierCoeff q k‖ ≤ C₁ * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|) :
    (fun K : ℕ ↦ hillSeriesB2 q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  let M := ∫ x in (0 : ℝ)..1, |q x|
  have hC₁0 : 0 ≤ C₁ := by
    have h1 := hc 1 one_ne_zero
    simp only [Int.cast_one, abs_one, Real.log_one, zero_add, mul_one, div_one] at h1
    exact (norm_nonneg _).trans h1
  let A := M ^ 2 * (3 * C₁) * (8 / (2 * Real.pi ^ 2)) ^ 2
  have hlim : Tendsto (fun K : ℕ ↦ A * ((Real.log K + 1) ^ 3 / (K : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_log_add_one_cube_div_atTop.const_mul A
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε, hlam, eventually_ge_atTop 3,
    eventually_le_two_pi_sq_mul_sub_one C₀] with K hKε hKlam hK3 hKtop
  have h3K : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hA_nonneg : 0 ≤ A * ((Real.log K + 1) ^ 3 / (K : ℝ)) := by
    have : 0 ≤ Real.log K := Real.log_nonneg (by linarith); positivity
  rw [dist_zero_right, Real.norm_of_nonneg hA_nonneg] at hKε
  have hcδ : ∀ k : ℤ, (K : ℝ) / 3 ≤ |(k : ℝ)| →
      ‖hillFourierCoeff q k‖ ≤ 3 * C₁ * (Real.log K + 1) / (K : ℝ) := fun k hk ↦ by
    have hk_ne : k ≠ 0 := by intro h0; subst h0; simp at hk; linarith
    have hlog_le : Real.log ((K : ℝ) / 3) ≤ Real.log K :=
      Real.log_le_log (by positivity) (by linarith)
    calc ‖hillFourierCoeff q k‖
        ≤ C₁ * ((Real.log |(k : ℝ)| + 1) / |(k : ℝ)|) := by rw [← mul_div_assoc]; exact hc k hk_ne
      _ ≤ C₁ * ((Real.log ((K : ℝ) / 3) + 1) / ((K : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (log_add_one_div_antitone (by linarith) hk) hC₁0
      _ = 3 * C₁ * (Real.log ((K : ℝ) / 3) + 1) / (K : ℝ) := by ring
      _ ≤ 3 * C₁ * (Real.log K + 1) / (K : ℝ) := by gcongr
  rw [hillSeriesB2_def, Real.norm_of_nonneg (by positivity)]
  exact ((norm_tsum_double_b2_le K (by omega) (hillFourierCoeff q)
    (fun k ↦ (hillModeShift (lam K) K k : ℂ)) (d := 2 * Real.pi ^ 2) (by positivity)
    (norm_hillFourierCoeff_le q) hcδ fun k hk0 hkK ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_hillModeShift_ge (by omega) hKlam hKtop hk0 hkK).2.2.trans_eq
    (by dsimp [A]; ring)).trans (mul_le_mul_of_nonneg_right hKε.le (by positivity))

/-- Bootstrap `o(K⁻²)` bound for `hillSeriesB2Prime` under logarithmic Fourier decay. -/
theorem isLittleO_hillSeriesB2Prime_of_log_div {q : ℝ → ℝ} {lam : ℕ → ℝ} {C₀ C₁ : ℝ}
    (hlam : ∀ᶠ K in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C₀)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖hillFourierCoeff q k‖ ≤ C₁ * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|) :
    (fun K : ℕ ↦ hillSeriesB2Prime q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) :=
  isLittleO_of_eq_star (fun _ ↦ hillSeriesB2Prime_eq_star_hillSeriesB2 _ _ _)
    (isLittleO_hillSeriesB2_of_log_div hlam hc)

private lemma exists_fourier_log_bound_of_ac {qReg : ℝ → ℝ} (hper : Function.Periodic qReg 1)
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) :
    ∃ C : ℝ, ∀ k : ℤ, k ≠ 0 →
      ‖hillFourierCoeff qReg k‖ ≤ C * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)| := by
  have hev := Metric.tendsto_nhds.1
    (tendsto_mul_norm_hillFourierCoeff_cocompact_of_ac hper hac) 1 one_pos
  rw [cocompact_eq_cofinite, eventually_cofinite] at hev
  obtain ⟨B, hB⟩ := (hev.image (fun k : ℤ ↦ |(k : ℝ)| * ‖hillFourierCoeff qReg k‖)).bddAbove
  refine ⟨max B 1, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hprod : |(k : ℝ)| * ‖hillFourierCoeff qReg k‖ ≤ max B 1 := by
    by_cases hlt : dist ((k : ℝ) * ‖hillFourierCoeff qReg k‖) 0 < 1
    · rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)] at hlt
      exact hlt.le.trans (le_max_right B 1)
    · exact (hB ⟨k, hlt, rfl⟩).trans (le_max_left B 1)
  have hdiv : ‖hillFourierCoeff qReg k‖ ≤ max B 1 / |(k : ℝ)| :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hlog : 0 ≤ Real.log |(k : ℝ)| := Real.log_nonneg hk1
  exact (by simpa using hdiv : ‖hillFourierCoeff qReg k‖ ≤ max B 1 * 1 / |(k : ℝ)|).trans
    (by gcongr; linarith)

/-- High-frequency `o(K⁻²)` decay of `hillSeriesB1` for `a.e.` `1`-periodic AC mean-zero `q`. -/
theorem isLittleO_hillSeriesB1_of_ae_ac {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesB1 q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  obtain ⟨qReg, hperReg, hacReg, hae⟩ := hac
  have hae_Icc : qReg =ᵐ[volume.restrict (Icc 0 1)] q := ae_restrict_of_ae hae
  have hc0Reg : hillFourierCoeff qReg 0 = 0 := by rw [hillFourierCoeff_congr_ae hae_Icc, hc0]
  have hunp : (fun K : ℕ ↦ hillSeriesB1 qReg (((K : ℝ) * Real.pi) ^ 2) K) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    simpa only [hillSeriesB1_unperturbed] using
      (isLittleO_tsum_b1_of_ac hperReg hacReg hc0Reg).const_mul_left (1 / (4 * (π : ℂ) ^ 2))
  refine ((isLittleO_hillSeriesB1_sub_unperturbed qReg hlam).add hunp).congr'
    (Eventually.of_forall fun K ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [sub_add_cancel, hillSeriesB1_congr_ae hae_Icc]

/-- High-frequency `o(K⁻²)` decay of `hillSeriesB1Prime` for `a.e.` periodic AC mean-zero `q`. -/
theorem isLittleO_hillSeriesB1Prime_of_ae_ac {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesB1Prime q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) :=
  isLittleO_of_eq_star (fun _ ↦ hillSeriesB1Prime_eq_star_hillSeriesB1 _ _ _)
    (isLittleO_hillSeriesB1_of_ae_ac hac hc0 hlam)

/-- High-frequency `o(K⁻²)` decay of `hillSeriesB2` under eventual `|lam K - (Kπ)²| ≤ C₀`. -/
theorem isLittleO_hillSeriesB2_of_ae_ac_of_eventually_le {q : ℝ → ℝ} {lam : ℕ → ℝ} {C₀ : ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hlam : ∀ᶠ K in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C₀) :
    (fun K : ℕ ↦ hillSeriesB2 q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  obtain ⟨qReg, hperReg, hacReg, hae⟩ := hac
  obtain ⟨C₁, hc⟩ := exists_fourier_log_bound_of_ac hperReg hacReg
  exact (isLittleO_hillSeriesB2_of_log_div hlam hc).congr' (Eventually.of_forall fun _ ↦
    hillSeriesB2_congr_ae (ae_restrict_of_ae hae) _ _) EventuallyEq.rfl

/-- High-frequency `o(K⁻²)` decay of `hillSeriesB2Prime` under eventual `|lam K - (Kπ)²| ≤ C₀`. -/
theorem isLittleO_hillSeriesB2Prime_of_ae_ac_of_eventually_le {q : ℝ → ℝ} {lam : ℕ → ℝ} {C₀ : ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hlam : ∀ᶠ K in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C₀) :
    (fun K : ℕ ↦ hillSeriesB2Prime q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) :=
  isLittleO_of_eq_star (fun _ ↦ hillSeriesB2Prime_eq_star_hillSeriesB2 _ _ _)
    (isLittleO_hillSeriesB2_of_ae_ac_of_eventually_le hac hlam)

/-- High-frequency `o(K⁻²)` decay of `hillSeriesB2` when `lam K - (Kπ)² → 0`. -/
theorem isLittleO_hillSeriesB2_of_ae_ac {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesB2 q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) :=
  isLittleO_hillSeriesB2_of_ae_ac_of_eventually_le hac
    ((Metric.tendsto_nhds.1 hlam 1 one_pos).mono fun _ h ↦ by
      rw [dist_zero_right, Real.norm_eq_abs] at h; exact h.le)

/-- High-frequency `o(K⁻²)` decay of `hillSeriesB2Prime` when `lam K - (Kπ)² → 0`. -/
theorem isLittleO_hillSeriesB2Prime_of_ae_ac {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesB2Prime q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) :=
  isLittleO_of_eq_star (fun _ ↦ hillSeriesB2Prime_eq_star_hillSeriesB2 _ _ _)
    (isLittleO_hillSeriesB2_of_ae_ac hac hlam)

/-! ### 4. Sharp Asymptotics of `a₁` and `a₂` and Printed-Sign Counterexample -/

/-- Sharp high-frequency asymptotic of `hillSeriesA1` (with the `+1` leading sign). -/
theorem isLittleO_hillSeriesA1_of_ae_ac {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesA1 q (lam K) K -
      ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) / (2 * (π : ℂ) * (K : ℂ)) ^ 2) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  obtain ⟨qReg, hperReg, hacReg, hae⟩ := hac
  have hae_Icc : qReg =ᵐ[volume.restrict (Icc 0 1)] q := ae_restrict_of_ae hae
  have hc0Reg : hillFourierCoeff qReg 0 = 0 := by rw [hillFourierCoeff_congr_ae hae_Icc, hc0]
  have hsq : (∫ x in (0 : ℝ)..1, qReg x ^ 2) = ∫ x in (0 : ℝ)..1, q x ^ 2 :=
    intervalIntegral.integral_congr_ae (hae.mono fun x hx _ ↦ by rw [hx])
  have hunp : (fun K : ℕ ↦ hillSeriesA1 qReg (((K : ℝ) * Real.pi) ^ 2) K -
      ((∫ x in (0 : ℝ)..1, qReg x ^ 2 : ℝ) : ℂ) / (2 * (π : ℂ) * (K : ℂ)) ^ 2) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    simpa only [hillSeriesA1_unperturbed] using isLittleO_tsum_a1_of_ac hperReg hacReg hc0Reg
  refine ((isLittleO_hillSeriesA1_sub_unperturbed qReg hlam).add hunp).congr'
    (Eventually.of_forall fun K ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hillSeriesA1_congr_ae hae_Icc, hsq]; ring

/-- Sharp high-frequency `o(K⁻²)` asymptotic of `hillSeriesA2`. -/
theorem isLittleO_hillSeriesA2_of_ae_ac {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    (fun K : ℕ ↦ hillSeriesA2 q (lam K) K) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  obtain ⟨qReg, _, hacReg, hae⟩ := hac
  have hae_Icc : qReg =ᵐ[volume.restrict (Icc 0 1)] q := ae_restrict_of_ae hae
  have hc0Reg : hillFourierCoeff qReg 0 = 0 := by rw [hillFourierCoeff_congr_ae hae_Icc, hc0]
  have hunp : (fun K : ℕ ↦ hillSeriesA2 qReg (((K : ℝ) * Real.pi) ^ 2) K) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    simpa only [hillSeriesA2_unperturbed] using isLittleO_tsum_a2_of_ac hacReg hc0Reg
  refine ((isLittleO_hillSeriesA2_sub_unperturbed qReg hlam).add hunp).congr'
    (Eventually.of_forall fun K ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [sub_add_cancel, hillSeriesA2_congr_ae hae_Icc]

private lemma isLittleO_comp_two_mul_add {f : ℕ → ℂ} (c : ℕ)
    (hf : f =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹)) :
    (fun m : ℕ ↦ f (2 * m + c)) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  refine (hf.comp_tendsto (tendsto_atTop.mpr fun B ↦
    eventually_atTop.mpr ⟨B, fun m hm ↦ by omega⟩)).trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [one_mul, Function.comp_apply, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (by
    have : (m : ℝ) ≤ (2 * m + c : ℕ) := by push_cast; linarith
    nlinarith)
private lemma intervalIntegrable_and_mean_zero_of_ae_ac {q : ℝ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) :
    IntervalIntegrable q volume 0 1 ∧ ∫ t in (0 : ℝ)..1, q t = 0 := by
  obtain ⟨qReg, _, hacReg, hae⟩ := hac
  have h0 := hillFourierCoeff_zero_eq_integral q; rw [hc0, intervalIntegral.integral_ofReal] at h0
  exact ⟨hacReg.continuousOn.intervalIntegrable.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun _ hx _ ↦ hx)),
    Complex.ofReal_eq_zero.mp h0.symm⟩
private lemma lemmaa12_along_subseq {q : ℝ → ℝ} (c : ℕ) (hc : c = 1 ∨ c = 2)
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) {μ : ℕ → ℝ}
    (hμ : Tendsto (fun m : ℕ ↦ μ m - (((2 * m + c : ℕ) : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    ((fun m : ℕ ↦ hillSeriesA1 q (μ m) (2 * m + c) -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) /
          (2 * (π : ℂ) * ((2 * m + c : ℕ) : ℂ)) ^ 2) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    ((fun m : ℕ ↦ hillSeriesA2 q (μ m) (2 * m + c)) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := by
  let lam : ℕ → ℝ := fun K ↦
    if K % 2 = c % 2 ∧ c ≤ K then μ ((K - c) / 2) else ((K : ℝ) * Real.pi) ^ 2
  have hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hμ ⊢; intro ε hε; obtain ⟨M, hM⟩ := hμ ε hε
    refine ⟨2 * M + c, fun K hK ↦ ?_⟩; dsimp only [lam]; split_ifs with h
    · have hK_eq : K = 2 * ((K - c) / 2) + c := by rcases hc with rfl | rfl <;> omega
      simpa [← hK_eq] using hM ((K - c) / 2) (by rcases hc with rfl | rfl <;> omega)
    · simp [hε]
  have hlam_ev : ∀ m : ℕ, lam (2 * m + c) = μ m := fun m ↦ by
    dsimp [lam]; split_ifs with h
    · rw [show (2 * m + c - c) / 2 = m by omega]
    · exfalso; rcases hc with rfl | rfl <;> omega
  exact ⟨(isLittleO_comp_two_mul_add c (isLittleO_hillSeriesA1_of_ae_ac hac hc0 hlam)).congr'
      (Eventually.of_forall fun m ↦ by dsimp only; rw [hlam_ev]) EventuallyEq.rfl,
    (isLittleO_comp_two_mul_add c (isLittleO_hillSeriesA2_of_ae_ac hac hc0 hlam)).congr'
      (Eventually.of_forall fun m ↦ by dsimp only; rw [hlam_ev]) EventuallyEq.rfl⟩

/-- Periodic eigenvalue specialization (`K = 2m + 2`, `j ∈ {1, 2}`) of `a₁, a₂` asymptotics. -/
theorem lemmaa12_periodic {q : ℝ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    ((fun m : ℕ ↦ hillSeriesA1 q (ODE.hillPeriodicEig q (2 * m + j)) (2 * m + 2) -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) /
          (2 * (π : ℂ) * ((2 * m + 2 : ℕ) : ℂ)) ^ 2) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    ((fun m : ℕ ↦ hillSeriesA2 q (ODE.hillPeriodicEig q (2 * m + j)) (2 * m + 2)) =o[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨hq, hmean⟩ := intervalIntegrable_and_mean_zero_of_ae_ac hac hc0
  refine lemmaa12_along_subseq 2 (Or.inr rfl) hac hc0 ?_; rcases hj with rfl | rfl
  · simpa [hmean] using ODE.tendsto_hillPeriodicEig_odd_sub_atTop hq
  · simpa [hmean] using ODE.tendsto_hillPeriodicEig_even_sub_atTop hq

/-- Odd periodic eigenvalue specialization (`λ_{2m+1}`) of the sharp `a₁, a₂` asymptotics. -/
theorem lemmaa12_periodic_odd {q : ℝ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) :
    ((fun m : ℕ ↦ hillSeriesA1 q (ODE.hillPeriodicEig q (2 * m + 1)) (2 * m + 2) -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) /
          (2 * (π : ℂ) * ((2 * m + 2 : ℕ) : ℂ)) ^ 2) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    ((fun m : ℕ ↦ hillSeriesA2 q (ODE.hillPeriodicEig q (2 * m + 1)) (2 * m + 2)) =o[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := lemmaa12_periodic hac hc0 (Or.inl rfl)

/-- Even periodic eigenvalue specialization (`λ_{2m+2}`) of the sharp `a₁, a₂` asymptotics. -/
theorem lemmaa12_periodic_even {q : ℝ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) :
    ((fun m : ℕ ↦ hillSeriesA1 q (ODE.hillPeriodicEig q (2 * m + 2)) (2 * m + 2) -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) /
          (2 * (π : ℂ) * ((2 * m + 2 : ℕ) : ℂ)) ^ 2) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    ((fun m : ℕ ↦ hillSeriesA2 q (ODE.hillPeriodicEig q (2 * m + 2)) (2 * m + 2)) =o[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := lemmaa12_periodic hac hc0 (Or.inr rfl)

/-- Antiperiodic eigenvalue specialization (`K = 2m + 1`, `j ∈ {0, 1}`) of `a₁, a₂` decay. -/
theorem lemmaa12_antiperiodic {q : ℝ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) {j : ℕ} (hj : j = 0 ∨ j = 1) :
    ((fun m : ℕ ↦ hillSeriesA1 q (ODE.hillAntiperiodicEig q (2 * m + j)) (2 * m + 1) -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) /
          (2 * (π : ℂ) * ((2 * m + 1 : ℕ) : ℂ)) ^ 2) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    ((fun m : ℕ ↦ hillSeriesA2 q (ODE.hillAntiperiodicEig q (2 * m + j)) (2 * m + 1)) =o[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨hq, hmean⟩ := intervalIntegrable_and_mean_zero_of_ae_ac hac hc0
  refine lemmaa12_along_subseq 1 (Or.inl rfl) hac hc0 ?_; rcases hj with rfl | rfl
  · simpa [hmean] using ODE.tendsto_hillAntiperiodicEig_even_sub_atTop hq
  · simpa [hmean] using ODE.tendsto_hillAntiperiodicEig_odd_sub_atTop hq

/-- Even antiperiodic eigenvalue specialization (`μ_{2m}`) of the sharp `a₁, a₂` asymptotics. -/
theorem lemmaa12_antiperiodic_even {q : ℝ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) :
    ((fun m : ℕ ↦ hillSeriesA1 q (ODE.hillAntiperiodicEig q (2 * m)) (2 * m + 1) -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) /
          (2 * (π : ℂ) * ((2 * m + 1 : ℕ) : ℂ)) ^ 2) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    ((fun m : ℕ ↦ hillSeriesA2 q (ODE.hillAntiperiodicEig q (2 * m)) (2 * m + 1)) =o[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := lemmaa12_antiperiodic hac hc0 (Or.inl rfl)

/-- Odd antiperiodic eigenvalue specialization (`μ_{2m+1}`) of the sharp `a₁, a₂` asymptotics. -/
theorem lemmaa12_antiperiodic_odd {q : ℝ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q) (hc0 : hillFourierCoeff q 0 = 0) :
    ((fun m : ℕ ↦ hillSeriesA1 q (ODE.hillAntiperiodicEig q (2 * m + 1)) (2 * m + 1) -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) /
          (2 * (π : ℂ) * ((2 * m + 1 : ℕ) : ℂ)) ^ 2) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    ((fun m : ℕ ↦ hillSeriesA2 q (ODE.hillAntiperiodicEig q (2 * m + 1)) (2 * m + 1)) =o[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := lemmaa12_antiperiodic hac hc0 (Or.inr rfl)

/-- Genuine `1`-periodic absolutely continuous mean-zero potential `q(x) = 2 cos(2π x)` refuting
the printed `-1` leading sign for `hillSeriesA1`. -/
theorem not_lemmaa12_printed_neg_sign :
    let q : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
    Function.Periodic q 1 ∧ AbsolutelyContinuousOnInterval q 0 1 ∧
    hillFourierCoeff q 0 = 0 ∧ (∫ x in (0 : ℝ)..1, q x ^ 2) = 2 ∧
    ¬ ((fun m : ℕ ↦ hillSeriesA1 q (ODE.hillPeriodicEig q (2 * m + 1)) (2 * m + 2) -
        (-1 / (2 * (π : ℂ) * ((2 * m + 2 : ℕ) : ℂ)) ^ 2 *
          ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ))) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := by
  set q : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
  have hper : Function.Periodic q 1 := fun x ↦ by
    dsimp [q]; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hac : AbsolutelyContinuousOnInterval q 0 1 :=
    (by dsimp [q]; fun_prop : ContDiff ℝ 1 q).contDiffOn.absolutelyContinuousOnInterval
  have hint_cos : ∀ k : ℕ, 1 ≤ k →
      (∫ x in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * x)) = 0 := fun k hk ↦ by
    have hk_ne : 2 * (k : ℝ) * Real.pi ≠ 0 := by positivity
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.sin (2 * (k : ℝ) * Real.pi * t) / (2 * (k : ℝ) * Real.pi))
          (Real.cos (2 * (k : ℝ) * Real.pi * x)) x := fun x _ ↦ by
      simpa [mul_one, mul_div_cancel_right₀ _ hk_ne] using ((Real.hasDerivAt_sin _).comp x
        ((hasDerivAt_id x).const_mul (2 * (k : ℝ) * Real.pi))).div_const (2 * (k : ℝ) * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable 0 1), mul_one,
      show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_zero]
  have hc0 : hillFourierCoeff q 0 = 0 := by
    rw [hillFourierCoeff_zero_eq_integral, intervalIntegral.integral_ofReal,
      show (∫ x in (0 : ℝ)..1, q x) =
          2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi * x) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [q]; push_cast; ring_nf,
      hint_cos 1 le_rfl, mul_zero, Complex.ofReal_zero]
  have hsq : (∫ x in (0 : ℝ)..1, q x ^ 2) = 2 := by
    have heq : ∀ x : ℝ, q x ^ 2 = 2 + 2 * Real.cos (2 * ((2 : ℕ) : ℝ) * Real.pi * x) := fun x ↦ by
      dsimp [q]; rw [show (2 : ℝ) * 2 * Real.pi * x = 2 * (2 * Real.pi * x) by ring,
        Real.cos_two_mul (2 * Real.pi * x)]; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ heq x,
      intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      one_mul, hint_cos 2 (by omega), mul_zero, add_zero]
  refine ⟨hper, hac, hc0, hsq, fun hneg ↦ ?_⟩
  have hdiff := ((lemmaa12_periodic_odd ⟨q, hper, hac, EventuallyEq.rfl⟩ hc0).1).sub hneg
  rw [hsq] at hdiff
  obtain ⟨m, hm_o, hm1⟩ := ((Asymptotics.isLittleO_iff.mp hdiff
    (by positivity : (0 : ℝ) < 1 / (32 * Real.pi ^ 2))).and (eventually_ge_atTop 1)).exists
  rw [show hillSeriesA1 q (ODE.hillPeriodicEig q (2 * m + 1)) (2 * m + 2) -
        ((2 : ℝ) : ℂ) / (2 * (π : ℂ) * ((2 * m + 2 : ℕ) : ℂ)) ^ 2 -
        (hillSeriesA1 q (ODE.hillPeriodicEig q (2 * m + 1)) (2 * m + 2) -
          (-1 / (2 * (π : ℂ) * ((2 * m + 2 : ℕ) : ℂ)) ^ 2 * ((2 : ℝ) : ℂ))) =
      -((4 : ℂ) / (2 * (π : ℂ) * ((2 * m + 2 : ℕ) : ℂ)) ^ 2) by push_cast; ring,
    norm_neg, norm_div, Complex.norm_ofNat, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast,
    Real.norm_of_nonneg (by positivity)] at hm_o
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hden_le : (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ)) ^ 2 ≤ 64 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
    push_cast; have : (2 * (m : ℝ) + 2) ^ 2 ≤ (4 * (m : ℝ)) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hlb : (1 / (16 * Real.pi ^ 2)) * ((m : ℝ) ^ 2)⁻¹ ≤
      4 / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ)) ^ 2 :=
    (by ring : _ = 4 / (64 * Real.pi ^ 2 * (m : ℝ) ^ 2)).trans_le
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le)
  have : 32 * Real.pi ^ 2 ≤ 16 * Real.pi ^ 2 :=
    (div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)).mp
      (le_of_mul_le_mul_right (hlb.trans hm_o) (by positivity : 0 < ((m : ℝ) ^ 2)⁻¹))
  nlinarith [sq_pos_of_pos Real.pi_pos]

end Papers.arxiv_1504_06547

end
