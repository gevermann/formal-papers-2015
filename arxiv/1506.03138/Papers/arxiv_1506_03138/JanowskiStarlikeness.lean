module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saiful R. Mondal, Al Dhuain Mohammed,
   "Inclusion of generalized Bessel functions in the Janowski class", arXiv:1506.03138 (v1),
   https://arxiv.org/abs/1506.03138. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_03138.Preliminaries

import Mathlib.Analysis.Analytic.Order

/-!
# Janowski Convexity and Starlikeness of Generalized Bessel Functions

This module formalizes Section 3 (lines 470–634) of Saiful R. Mondal and Al Dhuain Mohammed,
*Inclusion of generalized Bessel functions in the Janowski class* (`arXiv:1506.03138v1`), under
standard Lean axioms. All amended theorems allow arbitrary complex parameters `p, b : ℂ` whose
shifted parameter `besselKappa p b` equals a real scalar `κ : ℝ`.

## Main declarations

- **Amended Theorem 3.1:** `generalizedBesselU_janowskiConvex`,
  `generalizedBesselU_subordinate_janowskiMoebius`, `generalizedBesselU_janowskiConvex_general`, and
  `generalizedBesselU_janowskiConvex_unconditional` (for `p, b : ℂ` with `besselKappa p b = κ`,
  establishing nonvanishing and $1 + z u''_p(z) / u'_p(z) \in \mathcal{P}[A, B]$ without requiring
  $0 \notin u''_p(\mathbb{D})$).
- **Amended Theorem 3.2:** `id_mul_generalizedBesselU_isJanowskiStarlike`
  (establishing $z u_p(z) \in \mathcal{S}^*[A, B]$ unconditionally for `p, b : ℂ` with
  `besselKappa p b = κ`, $-1 \le B < A \le 1$, and $\kappa \notin \{0, -1, -2, \dots\}$).
- **Counterexamples to printed Theorems 3.1 and 3.2:** `exists_counterexample_thm_jan_convex` and
  `exists_counterexample_thm_jan_starlike`.
- **Non-degenerate intended-domain joint witnesses (with `p.im ≠ 0`):**
  `exists_intended_witness_thm_jan_convex` and `exists_intended_witness_thm_jan_starlike`.

## Source correspondence

In `2015-saad-1.tex` (`arXiv:1506.03138v1`, Section 3):
- Lines 475–616 (Theorem 3.1): amended statements `generalizedBesselU_janowskiConvex`,
  `generalizedBesselU_subordinate_janowskiMoebius`, `generalizedBesselU_janowskiConvex_general`,
  `generalizedBesselU_janowskiConvex_unconditional`; counterexample
  `exists_counterexample_thm_jan_convex`; witness `exists_intended_witness_thm_jan_convex`.
- Lines 617–634 (Theorem 3.2): amended statement `id_mul_generalizedBesselU_isJanowskiStarlike`;
  counterexample `exists_counterexample_thm_jan_starlike`; witness
  `exists_intended_witness_thm_jan_starlike`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full context on the Section 3 discrepancies:
1. **Printed Theorem 3.1 (Eqs. (29)–(30), lines 482–485; proof lines 573, 591):**
   The right-hand side of Eqs. (29)–(30) subtracts the absolute-value term and omits a factor of
   `2` on the leading `B` inside it: the proof minimizes `h_2 x + h_3 ≥ h_3 - |h_2|`, which
   requires `+ |...|` on the right-hand side and `2 B` in the numerator of `h_2` (with leading `+`
   sign), giving `(1 + A - B + κ(1 + B))(1 - A + B + κ(1 - B)) ≥
   ((1 - B^2)^2 / (16(A - B)^2)) c^2 +
   |((2 B - (A - B)(1 + B^2) + (1 - B^2) B κ) / (2(A - B))) c|`. The printed statement fails for
   `A = 1/10`, `B = -1`, `c = 3`, `p = -5/4`, `b = 2` (`κ = 1/4`) at `z = 3/4`
   (`exists_counterexample_thm_jan_convex`). Also line 573 prints `(2 G_3 + 1)/2` instead of
   `(2 G_3 - 1)/2`, and the hypothesis `0 ∉ u''_p(\mathbb{D})` is redundant.
2. **Printed Theorem 3.2 (lines 629–631):**
   The inequality omits the square on `(A - B)` in `16 (A - B)^2` and prints `B^3` instead of
   `B + B^3` in the numerator of the absolute-value term (inherited from shifting `κ ↦ κ - 1`
   in the misstated `h_2` of Theorem 3.1). The printed statement fails for `A = -9/10`, `B = -1`,
   `c = 4`, `p = 10`, `b = 2` (`κ = 23/2`) at `z = 3/4` (`exists_counterexample_thm_jan_starlike`).
   With the amended inequalities, neither `(A - B) u'_{p-1}(z) ≠ (1 + B) z u''_{p-1}(z)` nor
   `κ ≠ 1` is required.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_1506_03138

/-! ### Part 1: Riccati Differential Subordination and Pole Exclusion for Bessel ODEs -/

section RiccatiSubordination

private noncomputable def riccatiF1 (A B μ c : ℝ) (z : ℂ) : ℂ :=
  (((A - B + (μ - 1) * (1 + B)) / 2 : ℝ) : ℂ) +
    ((c * (1 + B) ^ 2 / (4 * (A - B)) / 2 : ℝ) : ℂ) * z

private noncomputable def riccatiF2 (A B μ c : ℝ) (z : ℂ) : ℂ :=
  ((-((A - B) + (μ - 1) * B) : ℝ) : ℂ) +
    ((c * (1 - B ^ 2) / (4 * (A - B)) : ℝ) : ℂ) * z

private noncomputable def riccatiF3 (A B μ c : ℝ) (z : ℂ) : ℂ :=
  (((A - B - (μ - 1) * (1 - B)) / 2 : ℝ) : ℂ) +
    ((c * (1 - B) ^ 2 / (4 * (A - B)) / 2 : ℝ) : ℂ) * z

private lemma riccatiF1_re (A B μ c : ℝ) (z : ℂ) :
    (riccatiF1 A B μ c z).re =
      (A - B + (μ - 1) * (1 + B) + c * z.re * (1 + B) ^ 2 / (4 * (A - B))) / 2 := by
  simp only [riccatiF1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring

private lemma riccatiF2_im (A B μ c : ℝ) (z : ℂ) :
    (riccatiF2 A B μ c z).im = c * (1 - B ^ 2) / (4 * (A - B)) * z.im := by
  simp only [riccatiF2, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]

private lemma riccatiF3_re (A B μ c : ℝ) (z : ℂ) :
    (riccatiF3 A B μ c z).re =
      (A - B - (μ - 1) * (1 - B) + c * z.re * (1 - B) ^ 2 / (4 * (A - B))) / 2 := by
  simp only [riccatiF3, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring

private lemma re_riccati_psi_ne_zero {A B μ c : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hc : c ≠ 0)
    (h1 : A - 2 * B + μ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c|)
    (h2 : (A - 2 * B + μ * (1 + B)) * (2 * B - A + μ * (1 - B)) ≥
      (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
        |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) /
            (2 * (A - B)) * c|)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (ρ σ : ℝ) (hσ : σ ≤ -(1 + ρ ^ 2) / 2) :
    (σ : ℂ) + riccatiF1 A B μ c z * (Complex.I * (ρ : ℂ)) ^ 2 +
      riccatiF2 A B μ c z * (Complex.I * (ρ : ℂ)) + riccatiF3 A B μ c z ≠ 0 := by
  intro h0
  have hre0 := congrArg Complex.re h0
  have hnorm_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq_lt : z.re ^ 2 + z.im ^ 2 < 1 := by
    have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns]; nlinarith [norm_nonneg z]
  have hzr_abs : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hnorm_lt
  have hAB : 0 < A - B := sub_pos.mpr hBA
  set G1 : ℝ := (riccatiF1 A B μ c z).re
  set G2 : ℝ := -(riccatiF2 A B μ c z).im
  set G3 : ℝ := (riccatiF3 A B μ c z).re
  have hre_psi : ((σ : ℂ) + riccatiF1 A B μ c z * (Complex.I * (ρ : ℂ)) ^ 2 +
      riccatiF2 A B μ c z * (Complex.I * (ρ : ℂ)) + riccatiF3 A B μ c z).re =
      σ - G1 * ρ ^ 2 + G2 * ρ + G3 := by
    have hIsq : (Complex.I * (ρ : ℂ)) ^ 2 = ((-ρ ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (ρ : ℂ) ^ 2 * Complex.I_sq
    rw [hIsq, Complex.add_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show riccatiF2 A B μ c z * (Complex.I * (ρ : ℂ)) =
        (ρ : ℂ) * (Complex.I * riccatiF2 A B μ c z) by ring,
      Complex.re_ofReal_mul, Complex.I_mul_re]
    dsimp only [G1, G2, G3]; ring
  rw [hre_psi] at hre0
  have h1_pos : 0 < 1 + 2 * G1 := by
    have h1eq : 1 + 2 * G1 = A - 2 * B + μ * (1 + B) +
        (1 + B) ^ 2 / (4 * (A - B)) * (c * z.re) := by
      dsimp only [G1]; rw [riccatiF1_re]; ring
    rw [h1eq]
    by_cases hB1 : B = -1
    · subst hB1
      rw [show (1 + (-1 : ℝ)) = 0 by norm_num, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]
      linarith
    · have h1B_pos : 0 < 1 + B := lt_of_le_of_ne (by linarith) (fun h ↦ hB1 (by linarith))
      have hcoef_pos : 0 < (1 + B) ^ 2 / (4 * (A - B)) := by positivity
      have hcz_gt : -|c| < c * z.re := by
        have hlt : |c * z.re| < |c| := by
          rw [abs_mul]; exact mul_lt_of_lt_one_right (abs_pos.mpr hc) hzr_abs
        linarith [(abs_lt.mp hlt).1]
      linarith [mul_lt_mul_of_pos_left hcz_gt hcoef_pos]
  have h12_eq : 1 + 2 * G1 =
      (A - 2 * B + μ * (1 + B)) + (1 + B) ^ 2 / (4 * (A - B)) * c * z.re := by
    dsimp only [G1]; rw [riccatiF1_re]; ring
  have h32_eq : 1 - 2 * G3 =
      (2 * B - A + μ * (1 - B)) - (1 - B) ^ 2 / (4 * (A - B)) * c * z.re := by
    dsimp only [G3]; rw [riccatiF3_re]; ring
  set U0 : ℝ := A - 2 * B + μ * (1 + B)
  set V0 : ℝ := 2 * B - A + μ * (1 - B)
  set H2 : ℝ := (B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) / (2 * (A - B)) * c
  have hpoly : (1 + 2 * G1) * (1 - 2 * G3) =
      (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 * (1 - z.re ^ 2) +
        (U0 * V0 - (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 + H2 * z.re) := by
    rw [h12_eq, h32_eq]; dsimp only [U0, V0, H2]; field_simp [hAB.ne']; ring
  have hdisc : G2 ^ 2 < (1 + 2 * G1) * (1 - 2 * G3) := by
    have hH2_ge : 0 ≤ U0 * V0 - (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 + H2 * z.re := by
      have hle : |H2 * z.re| ≤ |H2| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg H2) hzr_abs.le
      linarith [h2, (abs_le.mp hle).1]
    have hG2_eq : G2 ^ 2 = (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 * z.im ^ 2 := by
      dsimp only [G2]; rw [riccatiF2_im]; field_simp [hAB.ne']; ring
    by_cases hB1 : B = -1
    · have hG2_zero : G2 = 0 := by dsimp only [G2]; rw [riccatiF2_im, hB1]; ring
      have hH2_ne : H2 ≠ 0 := by
        dsimp only [H2]; rw [hB1]
        have hnum : (-1 : ℝ) + (-1) ^ 3 - (A - -1) * (1 + (-1) ^ 2) +
            (1 - (-1) ^ 2) * -1 * μ = -(2 * (A + 2)) := by ring
        rw [hnum]
        exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by linarith)) (by linarith)) hc
      have hH2_gt : -|H2| < H2 * z.re := by
        have hlt : |H2 * z.re| < |H2| := by
          rw [abs_mul]; exact mul_lt_of_lt_one_right (abs_pos.mpr hH2_ne) hzr_abs
        linarith [(abs_lt.mp hlt).1]
      rw [hG2_zero, sq, mul_zero, hpoly, hB1]
      rw [show (1 - (-1 : ℝ) ^ 2) ^ 2 / (16 * (A - -1) ^ 2) * c ^ 2 = 0 by ring, zero_mul,
        zero_add]
      have h2' : U0 * V0 ≥ |H2| := by
        have h2c := h2; rw [hB1, show (1 - (-1 : ℝ) ^ 2) ^ 2 / (16 * (A - -1) ^ 2) * c ^ 2 = 0 by
          ring, zero_add] at h2c; exact h2c
      dsimp only [U0, V0] at h2' ⊢; rw [hB1] at h2' ⊢; linarith
    · have h1B_pos : 0 < 1 + B := lt_of_le_of_ne (by linarith) (fun h ↦ hB1 (by linarith))
      have h1mB_pos : 0 < 1 - B := by linarith
      have hc2_pos : 0 < (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 := by
        have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
        have h1B2 : 0 < (1 - B ^ 2) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
        positivity
      rw [hG2_eq, hpoly]
      linarith [mul_lt_mul_of_pos_left (by linarith : z.im ^ 2 < 1 - z.re ^ 2) hc2_pos]
  have hQ_neg : -(1 + 2 * G1) / 2 * ρ ^ 2 + G2 * ρ - (1 - 2 * G3) / 2 < 0 := by
    have hsq := sq_nonneg ((1 + 2 * G1) * ρ - G2)
    have hid : 2 * (1 + 2 * G1) * (-(1 + 2 * G1) / 2 * ρ ^ 2 + G2 * ρ - (1 - 2 * G3) / 2) =
        -((1 + 2 * G1) * ρ - G2) ^ 2 + (G2 ^ 2 - (1 + 2 * G1) * (1 - 2 * G3)) := by ring
    nlinarith
  have hr : -(1 + 2 * G1) / 2 * ρ ^ 2 + G2 * ρ - (1 - 2 * G3) / 2 =
      -(1 + ρ ^ 2) / 2 - G1 * ρ ^ 2 + G2 * ρ + G3 := by ring
  rw [Complex.zero_re] at hre0; linarith

private noncomputable def riccatiQ (A B : ℝ) (v : ℂ → ℂ) (w : ℂ) : ℂ :=
  (((A - B : ℝ) : ℂ) * v w + (1 - (B : ℂ)) * (w * deriv v w)) /
    (((A - B : ℝ) : ℂ) * v w - (1 + (B : ℂ)) * (w * deriv v w))

private lemma riccatiQ_ode {v : ℂ → ℂ} {A B μ c : ℝ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (hBA : A ≠ B)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      4 * z * deriv (deriv v) z + 4 * (μ : ℂ) * deriv v z + (c : ℂ) * v z = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hden : ((A - B : ℝ) : ℂ) * v z - (1 + (B : ℂ)) * z * deriv v z ≠ 0) :
    z * deriv (riccatiQ A B v) z + riccatiF1 A B μ c z * riccatiQ A B v z ^ 2 +
      riccatiF2 A B μ c z * riccatiQ A B v z + riccatiF3 A B μ c z = 0 := by
  have hv' : DifferentiableOn ℂ (deriv v) (Metric.ball 0 1) := hv.deriv isOpen_ball
  have hv_at : HasDerivAt v (deriv v z) z :=
    (hv.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hv'_at : HasDerivAt (deriv v) (deriv (deriv v) z) z :=
    (hv'.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hzv'_at : HasDerivAt (fun w ↦ w * deriv v w) (deriv v z + z * deriv (deriv v) z) z := by
    simpa using (hasDerivAt_id' z).fun_mul hv'_at
  let N : ℂ → ℂ := fun w ↦ ((A - B : ℝ) : ℂ) * v w + (1 - (B : ℂ)) * (w * deriv v w)
  let D : ℂ → ℂ := fun w ↦ ((A - B : ℝ) : ℂ) * v w - (1 + (B : ℂ)) * (w * deriv v w)
  have hN_at : HasDerivAt N
      (((A - B : ℝ) : ℂ) * deriv v z + (1 - (B : ℂ)) * (deriv v z + z * deriv (deriv v) z)) z :=
    (hv_at.const_mul _).add (hzv'_at.const_mul _)
  have hD_at : HasDerivAt D
      (((A - B : ℝ) : ℂ) * deriv v z - (1 + (B : ℂ)) * (deriv v z + z * deriv (deriv v) z)) z :=
    (hv_at.const_mul _).sub (hzv'_at.const_mul _)
  have hD_ne : D z ≠ 0 := by dsimp [D]; rw [← mul_assoc]; exact hden
  have hq_eq : riccatiQ A B v = fun w ↦ N w / D w := rfl
  have hq_at : HasDerivAt (riccatiQ A B v)
      (((((A - B : ℝ) : ℂ) * deriv v z + (1 - (B : ℂ)) * (deriv v z + z * deriv (deriv v) z)) *
          D z - N z * (((A - B : ℝ) : ℂ) * deriv v z -
          (1 + (B : ℂ)) * (deriv v z + z * deriv (deriv v) z))) / D z ^ 2) z := by
    rw [hq_eq]; exact hN_at.div hD_at hD_ne
  rw [hq_at.deriv, hq_eq]
  have hABc : (A : ℂ) - (B : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hBA)
  have hD2_ne : D z ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
  have hzzv'' : z * (z * deriv (deriv v) z) =
      -((μ : ℂ) * (z * deriv v z)) - (c : ℂ) * z * v z / 4 := by
    linear_combination (z / 4) * hode z hz
  let num : ℂ := (((A - B : ℝ) : ℂ) * deriv v z +
      (1 - (B : ℂ)) * (deriv v z + z * deriv (deriv v) z)) * D z -
    N z * (((A - B : ℝ) : ℂ) * deriv v z - (1 + (B : ℂ)) * (deriv v z + z * deriv (deriv v) z))
  have hznum : z * num = (((A - B : ℝ) : ℂ) * (z * deriv v z) +
      (1 - (B : ℂ)) * (z * deriv v z + z * (z * deriv (deriv v) z))) * D z -
    N z * (((A - B : ℝ) : ℂ) * (z * deriv v z) -
      (1 + (B : ℂ)) * (z * deriv v z + z * (z * deriv (deriv v) z))) := by dsimp only [num]; ring
  have t0 : 8 * ((A : ℂ) - B) * D z ^ 2 * (z * (num / D z ^ 2)) =
      8 * ((A : ℂ) - B) * (z * num) := by
    rw [mul_assoc (8 * ((A : ℂ) - B)), mul_left_comm (D z ^ 2), mul_comm (D z ^ 2),
      div_mul_cancel₀ _ hD2_ne]
  have t1 : 8 * ((A : ℂ) - B) * D z ^ 2 * (riccatiF1 A B μ c z * (N z / D z) ^ 2) =
      8 * ((A : ℂ) - B) * riccatiF1 A B μ c z * N z ^ 2 := by
    rw [div_pow, mul_assoc (8 * ((A : ℂ) - B)), mul_left_comm (D z ^ 2) (riccatiF1 _ _ _ _ _),
      mul_comm (D z ^ 2), div_mul_cancel₀ _ hD2_ne]; ring
  have t2 : 8 * ((A : ℂ) - B) * D z ^ 2 * (riccatiF2 A B μ c z * (N z / D z)) =
      8 * ((A : ℂ) - B) * riccatiF2 A B μ c z * N z * D z := by
    rw [mul_assoc (8 * ((A : ℂ) - B)), mul_left_comm (D z ^ 2) (riccatiF2 _ _ _ _ _),
      sq, mul_assoc (D z), mul_comm (D z) (N z / D z), div_mul_cancel₀ _ hD_ne]; ring
  have hmul : (8 * ((A : ℂ) - B) * D z ^ 2) * (z * (num / D z ^ 2) +
      riccatiF1 A B μ c z * (N z / D z) ^ 2 +
      riccatiF2 A B μ c z * (N z / D z) + riccatiF3 A B μ c z) = 0 := by
    rw [mul_add, mul_add, mul_add, t0, t1, t2, hznum, hzzv'']
    dsimp only [riccatiF1, riccatiF2, riccatiF3, N, D]; push_cast; field_simp [hABc]; ring
  change z * (num / D z ^ 2) + _ + _ + _ = 0
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hABc) hD2_ne)

private lemma isJanowskiCaratheodory_one_add_mul_deriv_div_of_ne {v : ℂ → ℂ} {A B μ c : ℝ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hc : c ≠ 0)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      4 * z * deriv (deriv v) z + 4 * (μ : ℂ) * deriv v z + (c : ℂ) * v z = 0)
    (hv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, v z ≠ 0)
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((A - B : ℝ) : ℂ) * v z - (1 + (B : ℂ)) * z * deriv v z ≠ 0)
    (h1 : A - 2 * B + μ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c|)
    (h2 : (A - 2 * B + μ * (1 + B)) * (2 * B - A + μ * (1 - B)) ≥
      (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
        |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) /
            (2 * (A - B)) * c|) :
    IsJanowskiCaratheodory A B (fun z ↦ 1 + z * deriv v z / v z) := by
  have hv' : DifferentiableOn ℂ (deriv v) (Metric.ball 0 1) := hv.deriv isOpen_ball
  have hp_diff : DifferentiableOn ℂ (fun z ↦ 1 + z * deriv v z / v z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).add ((differentiableOn_id.mul hv').div hv hv_ne)
  have hden_p : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + (A : ℂ)) - (1 + (B : ℂ)) * (1 + z * deriv v z / v z) ≠ 0 := fun z hz h0 ↦ by
    apply hden z hz
    have hmul : (((A - B : ℝ) : ℂ) * v z - (1 + (B : ℂ)) * z * deriv v z) / v z = 0 := by
      rw [← h0]; push_cast; field_simp [hv_ne z hz]; ring
    exact (div_eq_zero_iff.mp hmul).resolve_right (hv_ne z hz)
  have hq_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      -(((1 - (A : ℂ)) - (1 - (B : ℂ)) * (1 + z * deriv v z / v z)) /
          ((1 + (A : ℂ)) - (1 + (B : ℂ)) * (1 + z * deriv v z / v z))) =
        riccatiQ A B v z := fun z hz ↦ by
    dsimp only [riccatiQ]
    rw [← neg_div, div_eq_div_iff (hden_p z hz) (by rw [← mul_assoc]; exact hden z hz)]
    push_cast; field_simp [hv_ne z hz]; ring
  have hq_diff : DifferentiableOn ℂ (riccatiQ A B v) (Metric.ball 0 1) := by
    rw [show riccatiQ A B v = fun w ↦
        (((A - B : ℝ) : ℂ) * v w + (1 - (B : ℂ)) * (w * deriv v w)) /
          (((A - B : ℝ) : ℂ) * v w - (1 + (B : ℂ)) * (w * deriv v w)) from rfl]
    exact (((differentiableOn_const _).mul hv).add
        ((differentiableOn_const _).mul (differentiableOn_id.mul hv'))).div
      (((differentiableOn_const _).mul hv).sub
        ((differentiableOn_const _).mul (differentiableOn_id.mul hv')))
      (fun z hz ↦ by rw [← mul_assoc]; exact hden z hz)
  have hq0 : riccatiQ A B v 0 = 1 := by
    have hv0 : v 0 ≠ 0 := hv_ne 0 (mem_ball_self one_pos)
    have hAB0 : ((A - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hBA.ne')
    simp only [riccatiQ, zero_mul, mul_zero, add_zero, sub_zero]
    exact div_self (mul_ne_zero hAB0 hv0)
  have hq_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (riccatiQ A B v z).re := by
    let Ψ : ℂ → ℂ → ℂ → ℂ := fun r s z ↦
      s + riccatiF1 A B μ c z * r ^ 2 + riccatiF2 A B μ c z * r + riccatiF3 A B μ c z
    refine miller_mocanu_first_order (Ω := ({0} : Set ℂ)) (Ψ := Ψ) ?_ hq_diff hq0 ?_
    · intro z hz ρ σ hσ hmem; rw [mem_singleton_iff] at hmem
      exact re_riccati_psi_ne_zero hB hBA hA hc h1 h2 hz ρ σ hσ hmem
    · intro z hz; rw [mem_singleton_iff]; exact riccatiQ_ode hv hBA.ne' hode hz (hden z hz)
  refine isJanowskiCaratheodory_of_re_cayley_pos hBA.ne' hp_diff (by simp) hden_p fun z hz ↦ ?_
  rw [hq_eq z hz]; exact hq_re_pos z hz

private lemma exists_first_exit_bad {f : ℂ → ℝ} (hf_cont : ContinuousOn f (Metric.ball 0 1))
    (hf0 : 0 < f 0) {z₁ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₁_le : f z₁ ≤ 0) :
    ∃ r₀ : ℝ, ∃ z₀ : ℂ, 0 < r₀ ∧ r₀ < 1 ∧ ‖z₀‖ = r₀ ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < f z) ∧ f z₀ ≤ 0 := by
  let S : Set ℝ := {r : ℝ | r ∈ Set.Ioo 0 1 ∧ ∃ z ∈ Metric.closedBall (0 : ℂ) r, f z ≤ 0}
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₁_pos : 0 < ‖z₁‖ := by
    by_contra hle
    have hz0 : z₁ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg z₁))
    rw [hz0] at hz₁_le; linarith
  have hS_ne : S.Nonempty :=
    ⟨‖z₁‖, ⟨hz₁_pos, hz₁_lt⟩, z₁, mem_closedBall_zero_iff.mpr le_rfl, hz₁_le⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((hf_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).eventually
      (Ioi_mem_nhds hf0))
  have hδ₁_pos : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
  have hδ₁_lb : ∀ r ∈ S, min (1 / 2) (δ / 2) ≤ r := by
    rintro r ⟨_, z, hz_cb, hz_le⟩
    by_contra hlt; push Not at hlt
    have hpos : 0 < f z := hδ_ball (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz_cb).trans_lt
        (hlt.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le))))
    linarith
  let r₀ : ℝ := sInf S
  have hr₀_pos : 0 < r₀ := hδ₁_pos.trans_le (le_csInf hS_ne hδ₁_lb)
  have hr₀_le_z₁ : r₀ ≤ ‖z₁‖ := csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩
    ⟨⟨hz₁_pos, hz₁_lt⟩, z₁, mem_closedBall_zero_iff.mpr le_rfl, hz₁_le⟩
  have hr₀_lt : r₀ < 1 := hr₀_le_z₁.trans_lt hz₁_lt
  have hball_pos : ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < f z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact hf0
    · have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let r' : ℝ := (‖z‖ + r₀) / 2
      have hr'_not_S : r' ∉ S := fun hm ↦
        not_le_of_gt (by dsimp [r']; linarith : r' < r₀) (csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩ hm)
      by_contra hle; push Not at hle
      exact hr'_not_S ⟨⟨by dsimp [r']; linarith [norm_nonneg z], by dsimp [r']; linarith⟩, z,
        mem_closedBall_zero_iff.mpr (by dsimp [r']; linarith), hle⟩
  have hex_z₀ : ∃ z₀ ∈ Metric.closedBall (0 : ℂ) r₀, f z₀ ≤ 0 := by
    by_cases heq : r₀ = ‖z₁‖
    · exact ⟨z₁, mem_closedBall_zero_iff.mpr heq.ge, hz₁_le⟩
    · have hlt_z₁ : r₀ < ‖z₁‖ := lt_of_le_of_ne hr₀_le_z₁ heq
      have hex_seq : ∀ n : ℕ, ∃ w ∈ Metric.closedBall (0 : ℂ) ‖z₁‖,
          ‖w‖ ≤ r₀ + 1 / ((n : ℝ) + 1) ∧ f w ≤ 0 := fun n ↦ by
        have hlt_n : r₀ < min ‖z₁‖ (r₀ + 1 / ((n : ℝ) + 1)) :=
          lt_min hlt_z₁ (lt_add_of_pos_right r₀
            (one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])))
        obtain ⟨r, ⟨_, z, hz_cb, hz_le⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_n
        have hzn : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz_cb
        exact ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans (hr_lt.le.trans (min_le_left _ _))),
          hzn.trans (hr_lt.le.trans (min_le_right _ _)), hz_le⟩
      choose w hw_cb hw_norm hw_le using hex_seq
      obtain ⟨z₀, hz₀_cb, subseq, hsub_mono, hsub_tend⟩ :=
        (isCompact_closedBall (0 : ℂ) ‖z₁‖).tendsto_subseq hw_cb
      have htend_rhs :
          Tendsto (fun n : ℕ ↦ r₀ + 1 / (((subseq n : ℕ) : ℝ) + 1)) atTop (𝓝 r₀) := by
        simpa using (tendsto_const_nhds (x := r₀)).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsub_mono.tendsto_atTop)
      have hz₀_norm_le : ‖z₀‖ ≤ r₀ := le_of_tendsto_of_tendsto hsub_tend.norm htend_rhs
        (Eventually.of_forall fun n ↦ hw_norm (subseq n))
      have hp_cont : ContinuousAt f z₀ :=
        hf_cont.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hz₁_lt hz₀_cb))
      exact ⟨z₀, mem_closedBall_zero_iff.mpr hz₀_norm_le,
        le_of_tendsto (hp_cont.tendsto.comp hsub_tend)
          (Eventually.of_forall fun n ↦ hw_le (subseq n))⟩
  obtain ⟨z₀, hz₀_cb, hz₀_le⟩ := hex_z₀
  refine ⟨r₀, z₀, hr₀_pos, hr₀_lt, le_antisymm (mem_closedBall_zero_iff.mp hz₀_cb) ?_,
    hball_pos, hz₀_le⟩
  by_contra hlt; push Not at hlt; linarith [hball_pos z₀ (mem_ball_zero_iff.mpr hlt)]

private lemma radial_pole_exclusion {v : ℂ → ℂ} (hv : DifferentiableOn ℂ v (Metric.ball 0 1))
    (hv0 : v 0 ≠ 0) {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hball : ∀ w ∈ Metric.ball (0 : ℂ) r₀, v w ≠ 0 ∧ 0 < (1 + w * deriv v w / v w).re) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) r₀, v w ≠ 0 := by
  intro w₀ hw₀_cb hv_zero
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt hw₀_cb
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hv0 (h0 ▸ hv_zero)
  have hw₀_norm : ‖w₀‖ = r₀ := le_antisymm (mem_closedBall_zero_iff.mp hw₀_cb) (by
    by_contra hlt; push Not at hlt; exact (hball w₀ (mem_ball_zero_iff.mpr hlt)).1 hv_zero)
  have hv_an : AnalyticOnNhd ℂ v (Metric.ball 0 1) := hv.analyticOnNhd isOpen_ball
  have hv_not_ev : ¬ ∀ᶠ z in 𝓝 w₀, v z = 0 := fun hev ↦ hv0
    ((hv_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hw₀_ball hev) (mem_ball_self one_pos))
  obtain ⟨m, u, hu_an, hu_ne, hv_eq⟩ :=
    (hv_an w₀ hw₀_ball).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hv_not_ev
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    have hself := hv_eq.self_of_nhds; simp [hm0, hv_zero] at hself; exact hu_ne hself.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * w₀
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
    have hc : Continuous γ :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
    have hγ0 : γ 0 = w₀ := by simp [γ]
    exact ((hγ0 ▸ hc.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hγ_ball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ Metric.ball (0 : ℂ) r₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
      hw₀_norm]
    nlinarith [ht.1]
  have hγ_ne_w₀ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ≠ w₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht hgt
    have hmul : (t : ℂ) * w₀ = 0 := by dsimp [γ] at hgt; push_cast at hgt; linear_combination -hgt
    exact (mul_eq_zero.mp hmul).elim (fun h0 ↦ ht.1.ne' (Complex.ofReal_eq_zero.mp h0)) hw₀_ne
  have hcont_rem : Tendsto (fun t : ℝ ↦
      1 + ((k + 1 : ℕ) : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re) (𝓝[>] (0 : ℝ))
      (𝓝 (1 + ((k + 1 : ℕ) : ℝ) + (w₀ * deriv u w₀ / u w₀).re)) := by
    have hrem : ContinuousAt (fun z ↦ (z * deriv u z / u z).re) w₀ :=
      Complex.continuous_re.continuousAt.comp
        ((continuousAt_id.mul hu_an.deriv.continuousAt).div hu_an.continuousAt hu_ne)
    exact tendsto_const_nhds.add (hrem.tendsto.comp hγ_tend)
  have hsum_bot : Tendsto (fun t : ℝ ↦
      -(((k + 1 : ℕ) : ℝ) / t) + (1 + ((k + 1 : ℕ) : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re))
      (𝓝[>] (0 : ℝ)) atBot := by
    have hdiv_bot : Tendsto (fun t : ℝ ↦ -(((k + 1 : ℕ) : ℝ) / t)) (𝓝[>] (0 : ℝ)) atBot := by
      have htop : Tendsto (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
        Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr (Nat.succ_pos k)) tendsto_inv_nhdsGT_zero
      simpa [div_eq_mul_inv] using Filter.tendsto_neg_atBot_iff.mpr htop
    exact Filter.Tendsto.atBot_add hdiv_bot hcont_rem
  have hev_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≠ 0 ∧ γ t ∈ Metric.ball (0 : ℂ) r₀ ∧
      (1 + γ t * deriv v (γ t) / v (γ t)).re =
        -(((k + 1 : ℕ) : ℝ) / t) +
          (1 + ((k + 1 : ℕ) : ℝ) + (γ t * deriv u (γ t) / u (γ t)).re) := by
    have hv_eq_mul : v =ᶠ[𝓝 w₀] fun w ↦ (w - w₀) ^ (k + 1) * u w :=
      hv_eq.mono fun _ hw ↦ by simpa [smul_eq_mul] using hw
    filter_upwards [eventually_mem_nhdsWithin, hγ_ball, hγ_ne_w₀,
      (hu_an.continuousAt.tendsto.comp hγ_tend).eventually (isOpen_ne.mem_nhds hu_ne),
      hγ_tend.eventually hu_an.eventually_analyticAt,
      hγ_tend.eventually (eventually_eventually_nhds.mpr hv_eq_mul)] with
        t (ht : 0 < t) hzB hgt huz hu_at hvev
    dsimp only [Function.comp_def] at huz
    have hsub : γ t - w₀ ≠ 0 := sub_ne_zero.mpr hgt
    have hvz : v (γ t) = (γ t - w₀) ^ (k + 1) * u (γ t) := hvev.self_of_nhds
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - w₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (γ t - w₀) ^ k) (γ t) := by
      simpa using ((hasDerivAt_id' (γ t)).sub_const w₀).fun_pow (k + 1)
    have hdv : deriv v (γ t) =
        ((k + 1 : ℕ) : ℂ) * (γ t - w₀) ^ k * u (γ t) + (γ t - w₀) ^ (k + 1) * deriv u (γ t) := by
      rw [Filter.EventuallyEq.deriv_eq hvev]
      exact (hpow.mul hu_at.differentiableAt.hasDerivAt).deriv
    have hlog_eq : γ t * deriv v (γ t) / v (γ t) =
        ((k + 1 : ℕ) : ℂ) * γ t / (γ t - w₀) + γ t * deriv u (γ t) / u (γ t) := by
      rw [hdv, hvz]; field_simp [hsub, pow_ne_zero k hsub, huz]; ring
    have hlead : ((k + 1 : ℕ) : ℂ) * γ t / (γ t - w₀) =
        ((-(((k + 1 : ℕ) : ℝ) / t) + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      have hdiff : γ t - w₀ = -(t : ℂ) * w₀ := by dsimp [γ]; push_cast; ring
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [hdiff]; dsimp [γ]; push_cast; field_simp [hw₀_ne, htc, ht.ne']; ring
    refine ⟨ht.ne', hzB, ?_⟩
    rw [hlog_eq, ← add_assoc, Complex.add_re, Complex.add_re, Complex.one_re, hlead,
      Complex.ofReal_re]; ring
  obtain ⟨t, hle0, _, hzB, heq⟩ :=
    ((hsum_bot.eventually (Iic_mem_atBot (0 : ℝ))).and hev_eq).exists
  linarith [(hball (γ t) hzB).2]

private lemma exists_radius_denom_ne_zero {g : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hg : ContinuousOn g (Metric.ball 0 1)) (hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, g z ≠ 0) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0 := by
  obtain ⟨δ, _, hthick⟩ := (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open
    (hg.isOpen_inter_preimage isOpen_ball isOpen_ne)
    (fun z hz ↦ ⟨closedBall_subset_ball hr1 hz, hg_ne z hz⟩)
  refine ⟨min ((r + 1) / 2) (r + δ), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun z hz ↦ ?_⟩
  by_cases hzr : ‖z‖ ≤ r
  · exact hg_ne z (mem_closedBall_zero_iff.mpr hzr)
  · have hz_pos : 0 < ‖z‖ := hr0.trans (lt_of_not_ge hzr)
    refine (hthick (mem_thickening_iff.mpr ⟨((r / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩)).2
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr0.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
    · rw [dist_eq_norm, show z - ((r / ‖z‖ : ℝ) : ℂ) * z = ((1 - r / ‖z‖ : ℝ) : ℂ) * z by
          push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hz_pos).mpr (not_le.mp hzr).le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
      linarith [(mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)]

private lemma isJanowskiCaratheodory_one_add_mul_deriv_div_of_ode {v : ℂ → ℂ} {A B μ c : ℝ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (hv0 : v 0 ≠ 0)
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) (hc : c ≠ 0)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      4 * z * deriv (deriv v) z + 4 * (μ : ℂ) * deriv v z + (c : ℂ) * v z = 0)
    (h1 : A - 2 * B + μ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c|)
    (h2 : (A - 2 * B + μ * (1 + B)) * (2 * B - A + μ * (1 - B)) ≥
      (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
        |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) /
            (2 * (A - B)) * c|) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, v z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((A - B : ℝ) : ℂ) * v z - (1 + (B : ℂ)) * z * deriv v z ≠ 0) ∧
      IsJanowskiCaratheodory A B (fun z ↦ 1 + z * deriv v z / v z) := by
  have hv' : DifferentiableOn ℂ (deriv v) (Metric.ball 0 1) := hv.deriv isOpen_ball
  let fbad : ℂ → ℝ := fun z ↦
    ‖v z‖ * ‖((A - B : ℝ) : ℂ) * v z - (1 + (B : ℂ)) * z * deriv v z‖
  have hfbad_cont : ContinuousOn fbad (Metric.ball 0 1) :=
    hv.continuousOn.norm.mul
      ((continuousOn_const.mul hv.continuousOn).sub
        ((continuousOn_const.mul continuousOn_id).mul hv'.continuousOn)).norm
  have hAB_pos : 0 < A - B := sub_pos.mpr hBA
  have hfbad0 : 0 < fbad 0 := by
    simp only [fbad, mul_zero, zero_mul, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hAB_pos.le]
    exact mul_pos (norm_pos_iff.mpr hv0) (mul_pos hAB_pos (norm_pos_iff.mpr hv0))
  have hno_bad : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < fbad z := by
    by_contra hex; push Not at hex
    obtain ⟨z₁, hz₁, hz₁_le⟩ := hex
    obtain ⟨r₀, z₀, hr₀_pos, hr₀_lt, hz₀_norm, hball_pos, hz₀_le⟩ :=
      exists_first_exit_bad hfbad_cont hfbad0 hz₁ hz₁_le
    have hball_ne : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
        v w ≠ 0 ∧ ((A - B : ℝ) : ℂ) * v w - (1 + (B : ℂ)) * w * deriv v w ≠ 0 := fun w hw ↦
      ⟨(fun h0 ↦ by
        have h := hball_pos w hw; dsimp only [fbad] at h; rw [h0, norm_zero, zero_mul] at h
        exact lt_irrefl 0 h),
       (fun h0 ↦ by
        have h := hball_pos w hw; dsimp only [fbad] at h; rw [h0, norm_zero, mul_zero] at h
        exact lt_irrefl 0 h)⟩
    have hscaled : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
        IsJanowskiCaratheodory A B (fun z ↦
          let r : ℝ := (‖w‖ + r₀) / 2
          1 + z * deriv (fun u ↦ v ((r : ℂ) * u)) z / v ((r : ℂ) * z)) := by
      intro w hw
      let r : ℝ := (‖w‖ + r₀) / 2
      have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
      have hr_lt_r₀ : r < r₀ := by dsimp [r]; linarith [mem_ball_zero_iff.mp hw]
      have hr_lt_one : r < 1 := hr_lt_r₀.trans hr₀_lt
      let vr : ℂ → ℂ := fun u ↦ v ((r : ℂ) * u)
      have hmul_mem : ∀ u ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * u ∈ Metric.ball (0 : ℂ) r₀ :=
        fun u hu ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          exact (mul_lt_of_lt_one_right hr_pos (mem_ball_zero_iff.mp hu)).trans hr_lt_r₀
      have hmul_b1 : ∀ u ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 :=
        fun u hu ↦ ball_subset_ball hr₀_lt.le (hmul_mem u hu)
      have hvr_diff : DifferentiableOn ℂ vr (Metric.ball 0 1) :=
        hv.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hmul_b1
      have hd_vr : ∀ u ∈ Metric.ball (0 : ℂ) 1,
          deriv vr u = (r : ℂ) * deriv v ((r : ℂ) * u) := fun u hu ↦ by
        have hv_at := (hv.differentiableAt (isOpen_ball.mem_nhds (hmul_b1 u hu))).hasDerivAt
        have hl : HasDerivAt (fun x : ℂ ↦ (r : ℂ) * x) (r : ℂ) u := by
          simpa using (hasDerivAt_id' u).const_mul (r : ℂ)
        exact ((hv_at.comp u hl).congr_deriv (mul_comm _ _)).deriv
      have hd2_vr : ∀ u ∈ Metric.ball (0 : ℂ) 1,
          deriv (deriv vr) u = (r : ℂ) ^ 2 * deriv (deriv v) ((r : ℂ) * u) := fun u hu ↦ by
        have hv'_at := (hv'.differentiableAt (isOpen_ball.mem_nhds (hmul_b1 u hu))).hasDerivAt
        have hl : HasDerivAt (fun x : ℂ ↦ (r : ℂ) * x) (r : ℂ) u := by
          simpa using (hasDerivAt_id' u).const_mul (r : ℂ)
        have hcomp : HasDerivAt (fun x ↦ (r : ℂ) * deriv v ((r : ℂ) * x))
            ((r : ℂ) ^ 2 * deriv (deriv v) ((r : ℂ) * u)) u :=
          ((hv'_at.comp u hl).const_mul (r : ℂ)).congr_deriv (by ring)
        exact (hcomp.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) hd_vr)).deriv
      have hode_vr : ∀ u ∈ Metric.ball (0 : ℂ) 1,
          4 * u * deriv (deriv vr) u + 4 * (μ : ℂ) * deriv vr u + ((r * c : ℝ) : ℂ) * vr u = 0 :=
        fun u hu ↦ by
          rw [hd2_vr u hu, hd_vr u hu]; dsimp only [vr]
          push_cast; linear_combination (r : ℂ) * hode ((r : ℂ) * u) (hmul_b1 u hu)
      have h1_r : A - 2 * B + μ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |r * c| := by
        have hrc_abs : |r * c| ≤ |c| := by
          rw [abs_mul, abs_of_pos hr_pos]; exact mul_le_of_le_one_left (abs_nonneg c) hr_lt_one.le
        nlinarith [mul_le_mul_of_nonneg_left hrc_abs
          (by positivity : 0 ≤ (1 + B) ^ 2 / (4 * (A - B)))]
      have h2_r : (A - 2 * B + μ * (1 + B)) * (2 * B - A + μ * (1 - B)) ≥
          (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * (r * c) ^ 2 +
            |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) /
                (2 * (A - B)) * (r * c)| := by
        have hr2_le : (r * c) ^ 2 ≤ c ^ 2 := by
          have : r ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg c]
        have hmul_abs : |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) /
              (2 * (A - B)) * (r * c)| ≤
            |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) /
              (2 * (A - B)) * c| := by
          rw [show (B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) / (2 * (A - B)) *
              (r * c) =
              r * ((B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * μ) / (2 * (A - B)) *
              c) by ring, abs_mul, abs_of_pos hr_pos]
          exact mul_le_of_le_one_left (abs_nonneg _) hr_lt_one.le
        nlinarith [mul_le_mul_of_nonneg_left hr2_le
          (by positivity : 0 ≤ (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2))]
      exact isJanowskiCaratheodory_one_add_mul_deriv_div_of_ne hvr_diff hB hBA hA
        (mul_ne_zero hr_pos.ne' hc) hode_vr (fun u hu ↦ (hball_ne _ (hmul_mem u hu)).1)
        (fun u hu h0 ↦ (hball_ne _ (hmul_mem u hu)).2 (by
          rw [hd_vr u hu] at h0; dsimp only [r] at h0 ⊢; push_cast at h0 ⊢; linear_combination h0))
        h1_r h2_r
    have hball_prop : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
        v w ≠ 0 ∧ 0 < (1 + w * deriv v w / v w).re ∧
        ((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w ≠ 0 ∧
        ‖w * deriv v w / (((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w)‖ < 1 := by
      intro w hw
      let r : ℝ := (‖w‖ + r₀) / 2
      have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
      have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      let z : ℂ := w / (r : ℂ)
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          div_lt_one hr_pos]
        dsimp [r]; linarith [mem_ball_zero_iff.mp hw]
      have hrz_eq : (r : ℂ) * z = w := mul_div_cancel₀ w hrc_ne
      have hd_vr : deriv (fun u ↦ v ((r : ℂ) * u)) z = (r : ℂ) * deriv v w := by
        have hv_at : HasDerivAt v (deriv v ((r : ℂ) * z)) ((r : ℂ) * z) := by
          rw [hrz_eq]
          exact (hv.differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball hr₀_lt.le hw))).hasDerivAt
        have hl : HasDerivAt (fun x : ℂ ↦ (r : ℂ) * x) (r : ℂ) z := by
          simpa using (hasDerivAt_id' z).const_mul (r : ℂ)
        exact ((hv_at.comp z hl).congr_deriv (by rw [hrz_eq, mul_comm])).deriv
      have hJ := hscaled w hw
      have hre := (hJ.isNormalizedCaratheodory hB hBA hA).re_pos hz_ball
      have hsub_eq : 1 + z * deriv (fun u ↦ v ((r : ℂ) * u)) z / v ((r : ℂ) * z) =
          1 + w * deriv v w / v w := by
        rw [hd_vr, hrz_eq, show z * ((r : ℂ) * deriv v w) = w * deriv v w by
          dsimp [z]; field_simp [hrc_ne]]
      rw [hsub_eq] at hre
      obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hJ.isSubordinate
      have hωz := hω.mapsTo hz_ball
      have hM_eq := heq hz_ball
      dsimp only at hM_eq
      rw [hsub_eq, Function.comp_apply, janowskiMoebius_apply] at hM_eq
      have hBnorm : ‖(B : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hB, by linarith⟩
      have h1Bω : 1 + (B : ℂ) * ω z ≠ 0 := one_add_mul_ne_zero_of_mem_ball hBnorm hωz
      have hvw_ne : v w ≠ 0 := (hball_ne w hw).1
      have hlin : w * deriv v w =
          (((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w) * ω z := by
        have h1 := hM_eq; rw [eq_div_iff h1Bω] at h1; field_simp [hvw_ne] at h1
        push_cast; linear_combination h1
      have hden_ω : ((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hlin
        rw [mul_assoc, hlin, mul_zero, sub_zero] at h0
        exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hBA.ne')) hvw_ne) h0
      have hω_eq : w * deriv v w / (((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w) = ω z := by
        rw [div_eq_iff hden_ω, mul_comm (ω z)]; exact hlin
      exact ⟨hvw_ne, hre, hden_ω, hω_eq.symm ▸ mem_ball_zero_iff.mp hωz⟩
    have hv_cb_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀, v w ≠ 0 :=
      radial_pole_exclusion hv hv0 hr₀_pos hr₀_lt fun w hw ↦
        ⟨(hball_prop w hw).1, (hball_prop w hw).2.1⟩
    have hz₀_ne_v : v z₀ ≠ 0 := hv_cb_ne z₀ (mem_closedBall_zero_iff.mpr hz₀_norm.le)
    have hden_z₀ : ((A - B : ℝ) : ℂ) * v z₀ - (1 + (B : ℂ)) * z₀ * deriv v z₀ = 0 := by
      dsimp only [fbad] at hz₀_le
      have hn0 : ‖v z₀‖ * ‖((A - B : ℝ) : ℂ) * v z₀ - (1 + (B : ℂ)) * z₀ * deriv v z₀‖ = 0 :=
        le_antisymm hz₀_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact norm_eq_zero.mp ((mul_eq_zero.mp hn0).resolve_left (norm_ne_zero_iff.mpr hz₀_ne_v))
    by_cases hB1 : B = -1
    · subst hB1
      exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hBA.ne')) hz₀_ne_v)
        (by simpa using hden_z₀)
    have h1B_pos : 0 < 1 + B := lt_of_le_of_ne (by linarith) (fun h ↦ hB1 (by linarith))
    have h1Bc : (1 + (B : ℂ)) ≠ 0 := by exact_mod_cast h1B_pos.ne'
    have hcb_le : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀,
        ‖w * deriv v w‖ ≤ ‖((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w‖ := fun w hw ↦ by
      have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) r₀) := by rwa [closure_ball (0 : ℂ) hr₀_pos.ne']
      have hw_b1 : w ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt hw
      have hc1 : ContinuousAt (fun u : ℂ ↦ ‖u * deriv v u‖) w :=
        (continuousAt_id.mul (hv'.differentiableAt (isOpen_ball.mem_nhds hw_b1)).continuousAt).norm
      have hc2 : ContinuousAt (fun u : ℂ ↦ ‖((A - B : ℝ) : ℂ) * v u - (B : ℂ) * u * deriv v u‖) w :=
        ((continuousAt_const.mul
          (hv.differentiableAt (isOpen_ball.mem_nhds hw_b1)).continuousAt).sub
          ((continuousAt_const.mul continuousAt_id).mul
            (hv'.differentiableAt (isOpen_ball.mem_nhds hw_b1)).continuousAt)).norm
      have hle : ∀ [Filter.NeBot (𝓝[Metric.ball (0 : ℂ) r₀] w)],
          ‖w * deriv v w‖ ≤ ‖((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w‖ := by
        intro _
        exact le_of_tendsto_of_tendsto (hc1.tendsto.mono_left nhdsWithin_le_nhds)
          (hc2.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun u hu ↦ by
            obtain ⟨_, _, hdenu, hωu⟩ := hball_prop u hu
            rw [norm_div, div_lt_one (norm_pos_iff.mpr hdenu)] at hωu; exact hωu.le)
      exact @hle (mem_closure_iff_nhdsWithin_neBot.mp hw_cl)
    have hcb_den_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀,
        ((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w ≠ 0 := fun w hw h0 ↦ by
      have hle := hcb_le w hw; rw [h0, norm_zero] at hle
      have hwv' : w * deriv v w = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [mul_assoc, hwv', mul_zero, sub_zero] at h0
      exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hBA.ne')) (hv_cb_ne w hw)) h0
    let Dω : ℂ → ℂ := fun w ↦ ((A - B : ℝ) : ℂ) * v w - (B : ℂ) * w * deriv v w
    have hDω_cont : ContinuousOn Dω (Metric.ball 0 1) :=
      (continuousOn_const.mul hv.continuousOn).sub
        ((continuousOn_const.mul continuousOn_id).mul hv'.continuousOn)
    obtain ⟨R, hrR, hR1, hDω_ne⟩ := exists_radius_denom_ne_zero hr₀_pos hr₀_lt hDω_cont hcb_den_ne
    let ω : ℂ → ℂ := fun w ↦ w * deriv v w / Dω w
    have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
      (differentiableOn_id.mul (hv'.mono (ball_subset_ball hR1.le))).div
        (((differentiableOn_const _).mul (hv.mono (ball_subset_ball hR1.le))).sub
          (((differentiableOn_const _).mul differentiableOn_id).mul
            (hv'.mono (ball_subset_ball hR1.le)))) hDω_ne
    have hω_z₀_eq : ω z₀ = 1 := by
      have hDω_z₀ : Dω z₀ = z₀ * deriv v z₀ := by dsimp [Dω]; linear_combination hden_z₀
      have hz₀_zv' : z₀ * deriv v z₀ ≠ 0 := fun h0 ↦ by
        rw [show (1 + (B : ℂ)) * z₀ * deriv v z₀ = (1 + (B : ℂ)) * (z₀ * deriv v z₀) by ring, h0,
          mul_zero, sub_zero] at hden_z₀
        exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hBA.ne'))
          hz₀_ne_v) hden_z₀
      dsimp [ω]; rw [hDω_z₀, div_self hz₀_zv']
    have hω_max : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r₀) z₀ := fun w hw ↦ by
      change ‖ω w‖ ≤ ‖ω z₀‖
      rw [hω_z₀_eq, norm_one]; dsimp only [ω]; rw [norm_div]
      exact div_le_one_of_le₀ (hcb_le w hw) (norm_nonneg _)
    obtain ⟨k, hk1, hk_eq, _⟩ := jacks_lemma_second_order hr₀_pos hrR hω_diff (by simp [ω])
      hz₀_norm hω_max (by rw [hω_z₀_eq]; exact one_ne_zero)
    have hzω' : z₀ * deriv ω z₀ = (k : ℂ) := by
      have := (div_eq_iff (by rw [hω_z₀_eq]; exact one_ne_zero)).mp hk_eq
      rwa [hω_z₀_eq, mul_one] at this
    have hz₀_b1 : z₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz₀_norm]; exact hr₀_lt
    have hz₀_R : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz₀_norm]; exact hrR
    have hv_nhds : ∀ᶠ w in 𝓝 z₀, v w ≠ 0 :=
      (hv.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀_b1)).eventually_ne hz₀_ne_v
    have h1Bω_z₀ : 1 + (B : ℂ) * ω z₀ ≠ 0 := by rw [hω_z₀_eq, mul_one]; exact h1Bc
    have h1Bω_nhds : ∀ᶠ w in 𝓝 z₀, 1 + (B : ℂ) * ω w ≠ 0 :=
      ((continuousAt_const.add (continuousAt_const.mul
        (hω_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀_R)))).eventually_ne h1Bω_z₀)
    let L : ℂ → ℂ := fun w ↦ w * deriv v w / v w
    have hL_eq_ω : (fun w ↦ ((A - B : ℝ) : ℂ) * ω w / (1 + (B : ℂ) * ω w)) =ᶠ[𝓝 z₀] L := by
      filter_upwards [hv_nhds, h1Bω_nhds, isOpen_ball.mem_nhds hz₀_R] with w hvw h1Bw hwR
      have hω_def : Dω w * ω w = w * deriv v w := by
        dsimp only [ω]; rw [mul_comm, div_mul_cancel₀ _ (hDω_ne w hwR)]
      have h1B_eq : Dω w * (1 + (B : ℂ) * ω w) = ((A - B : ℝ) : ℂ) * v w := by
        dsimp only [Dω]; linear_combination (B : ℂ) * hω_def
      dsimp only [L]; rw [div_eq_div_iff h1Bw hvw, ← hω_def]
      calc ((A - B : ℝ) : ℂ) * ω w * v w = ω w * (((A - B : ℝ) : ℂ) * v w) := by ring
        _ = ω w * (Dω w * (1 + (B : ℂ) * ω w)) := by rw [h1B_eq]
        _ = Dω w * ω w * (1 + (B : ℂ) * ω w) := by ring
    have hω_at : HasDerivAt ω (deriv ω z₀) z₀ :=
      (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_R)).hasDerivAt
    have hL_d1 : HasDerivAt L (((A - B : ℝ) : ℂ) * deriv ω z₀ / (1 + (B : ℂ)) ^ 2) z₀ := by
      have hq := (hω_at.const_mul ((A - B : ℝ) : ℂ)).div
        ((hω_at.const_mul (B : ℂ)).const_add 1) h1Bω_z₀
      refine (hq.congr_of_eventuallyEq hL_eq_ω.symm).congr_deriv ?_
      rw [hω_z₀_eq, mul_one]; field_simp [h1Bc]; ring
    have hL_d2 : HasDerivAt L
        (((deriv v z₀ + z₀ * deriv (deriv v) z₀) * v z₀ - z₀ * deriv v z₀ * deriv v z₀) /
          v z₀ ^ 2) z₀ :=
      ((hasDerivAt_id' z₀).fun_mul
        (hv'.differentiableAt (isOpen_ball.mem_nhds hz₀_b1)).hasDerivAt |>.congr_deriv
          (by simp)).div
        (hv.differentiableAt (isOpen_ball.mem_nhds hz₀_b1)).hasDerivAt hz₀_ne_v
    have hLz₀ : L z₀ = ((A - B : ℝ) : ℂ) / (1 + (B : ℂ)) := by
      dsimp only [L]; rw [div_eq_div_iff hz₀_ne_v h1Bc]; linear_combination -hden_z₀
    have hric : z₀ * (((A - B : ℝ) : ℂ) * deriv ω z₀ / (1 + (B : ℂ)) ^ 2) + L z₀ ^ 2 +
        ((μ : ℂ) - 1) * L z₀ + (c : ℂ) * z₀ / 4 = 0 := by
      rw [hL_d1.unique hL_d2]; dsimp only [L]; field_simp [hz₀_ne_v]
      linear_combination (z₀ * v z₀) * hode z₀ hz₀_b1
    rw [show z₀ * (((A - B : ℝ) : ℂ) * deriv ω z₀ / (1 + (B : ℂ)) ^ 2) =
        ((A - B : ℝ) : ℂ) * (z₀ * deriv ω z₀) / (1 + (B : ℂ)) ^ 2 by ring,
      hzω', hLz₀] at hric
    have hric_mul : ((k : ℝ) : ℂ) + ((A - B : ℝ) : ℂ) + ((μ - 1 : ℝ) : ℂ) * (1 + (B : ℂ)) +
        (((1 + B) ^ 2 / (4 * (A - B)) * c : ℝ) : ℂ) * z₀ = 0 := by
      have hABc : (A : ℂ) - (B : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hBA.ne')
      have hscaled_ric : ((1 + (B : ℂ)) ^ 2 / ((A : ℂ) - B)) *
          (((A : ℂ) - B) * (k : ℂ) / (1 + (B : ℂ)) ^ 2 +
            (((A : ℂ) - B) / (1 + (B : ℂ))) ^ 2 +
            ((μ : ℂ) - 1) * (((A : ℂ) - B) / (1 + (B : ℂ))) + (c : ℂ) * z₀ / 4) = 0 := by
        push_cast at hric; rw [hric, mul_zero]
      push_cast; field_simp [hABc, h1Bc] at hscaled_ric ⊢; linear_combination hscaled_ric
    have hre0 := congrArg Complex.re hric_mul
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.add_im, zero_mul, sub_zero, Complex.zero_re] at hre0
    have hzr_lt : |z₀.re| < 1 := (Complex.abs_re_le_norm z₀).trans_lt (hz₀_norm ▸ hr₀_lt)
    have hcz_gt : -|c| < c * z₀.re := by
      have hlt : |c * z₀.re| < |c| := by
        rw [abs_mul]; exact mul_lt_of_lt_one_right (abs_pos.mpr hc) hzr_lt
      linarith [(abs_lt.mp hlt).1]
    have hmul_gt := mul_lt_mul_of_pos_left hcz_gt (by positivity : 0 < (1 + B) ^ 2 / (4 * (A - B)))
    linarith
  have hv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, v z ≠ 0 := fun z hz h0 ↦ by
    have h := hno_bad z hz; dsimp only [fbad] at h; rw [h0, norm_zero, zero_mul] at h
    exact lt_irrefl 0 h
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((A - B : ℝ) : ℂ) * v z - (1 + (B : ℂ)) * z * deriv v z ≠ 0 := fun z hz h0 ↦ by
    have h := hno_bad z hz; dsimp only [fbad] at h; rw [h0, norm_zero, mul_zero] at h
    exact lt_irrefl 0 h
  exact ⟨hv_ne, hden, isJanowskiCaratheodory_one_add_mul_deriv_div_of_ne hv hB hBA hA hc hode
    hv_ne hden h1 h2⟩

end RiccatiSubordination

/-! ### Part 2: Repaired Janowski Convexity and Starlikeness Theorems -/

section JanowskiConvexityAndStarlikeness

private lemma c_ne_zero_of_deriv_generalizedBesselU_zero_ne {p b : ℂ} {c : ℝ}
    (hu'0 : deriv (generalizedBesselU p b (c : ℂ)) 0 ≠ 0) : c ≠ 0 := by
  intro hc0; apply hu'0; rw [(hasDerivAt_generalizedBesselU p b (c : ℂ) 0).deriv, hc0]; simp

private lemma deriv_generalizedBesselU_third_order_ode {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      4 * z * deriv (deriv (deriv (generalizedBesselU p b (c : ℂ)))) z +
        4 * ((κ + 1 : ℝ) : ℂ) * deriv (deriv (generalizedBesselU p b (c : ℂ))) z +
        (c : ℂ) * deriv (generalizedBesselU p b (c : ℂ)) z = 0 := fun z _ ↦ by
  have h3 := generalizedBesselU_divided_third_order_ode p b (c : ℂ) z
  rw [hκ] at h3; push_cast; simpa using h3

private lemma shifted_convex_cond2 {c κ A B : ℝ}
    (hcond2 :
      (1 + A - B + κ * (1 + B)) * (1 - A + B + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(2 * B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c|) :
    (A - 2 * B + (κ + 1) * (1 + B)) * (2 * B - A + (κ + 1) * (1 - B)) ≥
      (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
        |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * (κ + 1)) /
            (2 * (A - B)) * c| := by
  have heq1 : A - 2 * B + (κ + 1) * (1 + B) = 1 + A - B + κ * (1 + B) := by ring
  have heq2 : 2 * B - A + (κ + 1) * (1 - B) = 1 - A + B + κ * (1 - B) := by ring
  have heq3 : B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * (κ + 1) =
      2 * B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ := by ring
  rw [heq1, heq2, heq3]; exact hcond2

/-- General repaired form of Janowski convexity for `generalizedBesselU` on `-1 ≤ B < A ≤ 1`
with complex parameters `p, b : ℂ` and real `c, κ : ℝ` (`besselKappa p b = κ`), under explicit
nonvanishing of $u'_p$ and $(A - B) u'_p - (1 + B) z u''_p$ on `Metric.ball (0 : ℂ) 1`, with
corrected sign `+` and factor `2` in `2 * B` and without the redundant
$0 \notin u''_p(\mathbb{D})$ hypothesis. -/
theorem generalizedBesselU_janowskiConvex_general {p b : ℂ} {c κ A B : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hB_ge : -1 ≤ B) (hBA : B < A) (hA_le : A ≤ 1)
    (hu' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (generalizedBesselU p b (c : ℂ)) z ≠ 0)
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((A : ℂ) - B) * deriv (generalizedBesselU p b (c : ℂ)) z ≠
        (1 + (B : ℂ)) * z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z)
    (hcond1 : κ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (1 + A - B))
    (hcond2 :
      (1 + A - B + κ * (1 + B)) * (1 - A + B + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(2 * B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c|) :
    IsJanowskiCaratheodory A B (fun z ↦
      1 + z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z /
        deriv (generalizedBesselU p b (c : ℂ)) z) :=
  isJanowskiCaratheodory_one_add_mul_deriv_div_of_ne
    ((differentiableOn_generalizedBesselU p b (c : ℂ) _).deriv isOpen_ball) hB_ge hBA hA_le
    (c_ne_zero_of_deriv_generalizedBesselU_zero_ne (hu' 0 (mem_ball_self one_pos)))
    (deriv_generalizedBesselU_third_order_ode hκ) hu'
    (fun z hz h0 ↦ hden z hz (by push_cast at h0 ⊢; linear_combination h0))
    (by linarith) (shifted_convex_cond2 hcond2)

/-- Repaired Janowski convexity theorem on `-1 ≤ B ≤ 0 < A ≤ 1` for complex parameters `p, b : ℂ`
with real `c, κ : ℝ` (`besselKappa p b = κ`), establishing membership of
$1 + z u''_p(z) / u'_p(z)$ in $\mathcal{P}[A, B]$ without requiring
$0 \notin u''_p(\mathbb{D})$. -/
theorem generalizedBesselU_janowskiConvex {p b : ℂ} {c κ A B : ℝ}
    (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : -1 ≤ B) (hB_le : B ≤ 0) (hA_pos : 0 < A) (hA_le : A ≤ 1)
    (hu' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (generalizedBesselU p b (c : ℂ)) z ≠ 0)
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((A : ℂ) - B) * deriv (generalizedBesselU p b (c : ℂ)) z ≠
        (1 + (B : ℂ)) * z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z)
    (hcond1 : κ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (1 + A - B))
    (hcond2 :
      (1 + A - B + κ * (1 + B)) * (1 - A + B + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(2 * B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c|) :
    IsJanowskiCaratheodory A B (fun z ↦
      1 + z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z /
        deriv (generalizedBesselU p b (c : ℂ)) z) :=
  generalizedBesselU_janowskiConvex_general hκ hB_ge (lt_of_le_of_lt hB_le hA_pos) hA_le hu' hden
    hcond1 hcond2

/-- Subordination form of repaired Janowski convexity for complex parameters `p, b : ℂ` with real
`c, κ : ℝ` (`besselKappa p b = κ`): $1 + z u''_p(z) / u'_p(z) \prec (1 + A z) / (1 + B z)$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem generalizedBesselU_subordinate_janowskiMoebius {p b : ℂ} {c κ A B : ℝ}
    (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : -1 ≤ B) (hB_le : B ≤ 0) (hA_pos : 0 < A) (hA_le : A ≤ 1)
    (hu' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (generalizedBesselU p b (c : ℂ)) z ≠ 0)
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((A : ℂ) - B) * deriv (generalizedBesselU p b (c : ℂ)) z ≠
        (1 + (B : ℂ)) * z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z)
    (hcond1 : κ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (1 + A - B))
    (hcond2 :
      (1 + A - B + κ * (1 + B)) * (1 - A + B + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(2 * B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c|) :
    Complex.IsSubordinate
      (fun z ↦ 1 + z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z /
        deriv (generalizedBesselU p b (c : ℂ)) z)
      (janowskiMoebius A B) :=
  (generalizedBesselU_janowskiConvex hκ hB_ge hB_le hA_pos hA_le hu' hden hcond1
    hcond2).isSubordinate

/-- Unconditional Janowski convexity theorem for `generalizedBesselU`: assuming only `p, b : ℂ`
with `besselKappa p b = κ` (`κ : ℝ`), `c ≠ 0`, `∀ k : ℕ, besselKappa p b ≠ -k`,
`-1 ≤ B < A ≤ 1`, and the two corrected numerical inequalities, both nonvanishing conditions
$0 \notin u'_p(\mathbb{D})$ and $(A - B) u'_p(z) \neq (1 + B) z u''_p(z)$ hold automatically
throughout `Metric.ball (0 : ℂ) 1`, and $1 + z u''_p(z) / u'_p(z) \in \mathcal{P}[A, B]$. -/
theorem generalizedBesselU_janowskiConvex_unconditional {p b : ℂ} {c κ A B : ℝ}
    (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : -1 ≤ B) (hBA : B < A) (hA_le : A ≤ 1) (hc : c ≠ 0)
    (hκ_ne : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ))
    (hcond1 : κ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (1 + A - B))
    (hcond2 :
      (1 + A - B + κ * (1 + B)) * (1 - A + B + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(2 * B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c|) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (generalizedBesselU p b (c : ℂ)) z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((A : ℂ) - B) * deriv (generalizedBesselU p b (c : ℂ)) z ≠
          (1 + (B : ℂ)) * z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z) ∧
      IsJanowskiCaratheodory A B (fun z ↦
        1 + z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z /
          deriv (generalizedBesselU p b (c : ℂ)) z) := by
  have hv0 : deriv (generalizedBesselU p b (c : ℂ)) 0 ≠ 0 := by
    rw [deriv_generalizedBesselU_zero hκ_ne]
    exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc))
      (mul_ne_zero (by norm_num) (by simpa using hκ_ne 0))
  obtain ⟨hu', hden, hJ⟩ := isJanowskiCaratheodory_one_add_mul_deriv_div_of_ode
    ((differentiableOn_generalizedBesselU p b (c : ℂ) _).deriv isOpen_ball) hv0
    hB_ge hBA hA_le hc (deriv_generalizedBesselU_third_order_ode hκ) (by linarith)
    (shifted_convex_cond2 hcond2)
  exact ⟨hu', fun z hz h0 ↦ hden z hz (by push_cast at h0 ⊢; linear_combination h0), hJ⟩

/-- Repaired Janowski starlikeness theorem for $z \mapsto z u_{p,b,c}(z)$ on
`Metric.ball (0 : ℂ) 1` with complex parameters `p, b : ℂ` and real `c, κ : ℝ`
(`besselKappa p b = κ`). Under `-1 ≤ B < A ≤ 1`, the standing parameter condition
$\kappa \notin \{0, -1, -2, \dots\}$, and the corrected numerical inequalities (with $(A - B)^2$ in
the denominator of the $c^2$ term and $B + B^3$ in the numerator of the $|c|$ term),
$z u_{p,b,c}(z) \in \mathcal{S}^*[A, B]$ unconditionally without requiring
$(A - B) u'_{p-1}(z) \neq (1 + B) z u''_{p-1}(z)$ or $\kappa \neq 1$. -/
theorem id_mul_generalizedBesselU_isJanowskiStarlike {p b : ℂ} {c κ A B : ℝ}
    (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : -1 ≤ B) (hBA : B < A) (hA_le : A ≤ 1)
    (hκ_ne : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ))
    (hcond1 : κ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (A - 2 * B))
    (hcond2 :
      (A - 2 * B + κ * (1 + B)) * (2 * B - A + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c|) :
    IsJanowskiStarlike A B (fun z ↦ z * generalizedBesselU p b (c : ℂ) z) := by
  have hf_norm := isNormalizedAnalytic_id_mul_generalizedBesselU hκ_ne (c : ℂ)
  by_cases hc : c = 0
  · subst hc
    have heq_id : (fun z : ℂ ↦ z * generalizedBesselU p b ((0 : ℝ) : ℂ) z) = id := by
      ext z
      have h0 : generalizedBesselU p b ((0 : ℝ) : ℂ) z = 1 := by
        have hz0 := generalizedBesselU_zero hκ_ne 0
        rw [generalizedBesselU_def] at hz0 ⊢; simpa using hz0
      simp only [h0, mul_one, id_eq]
    rw [heq_id, isJanowskiStarlike_iff_isMaMindaStarlike]
    exact Complex.isMaMindaStarlike_id_of_map_zero_eq_one (janowskiMoebius_zero A B)
  · have hv0 : generalizedBesselU p b (c : ℂ) 0 ≠ 0 := by
      rw [generalizedBesselU_zero hκ_ne]; exact one_ne_zero
    have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        4 * z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z +
          4 * (κ : ℂ) * deriv (generalizedBesselU p b (c : ℂ)) z +
          (c : ℂ) * generalizedBesselU p b (c : ℂ) z = 0 := fun z _ ↦ by
      have h2 := generalizedBesselU_divided_ode p b (c : ℂ) z
      rwa [hκ] at h2
    obtain ⟨hu_ne, _, hJ⟩ := isJanowskiCaratheodory_one_add_mul_deriv_div_of_ode
      (differentiableOn_generalizedBesselU p b (c : ℂ) _) hv0
      hB_ge hBA hA_le hc hode (by linarith) hcond2
    refine isJanowskiStarlike_of_mul_deriv_div hf_norm ?_ (hJ.congr fun z hz ↦ ?_)
    · intro z hz hmul
      exact (mul_eq_zero.mp hmul).resolve_right (hu_ne z hz)
    · by_cases hz0 : z = 0
      · subst hz0; simp
      · simp only [hz0, ↓reduceIte]
        have hd_prod : deriv (fun w ↦ w * generalizedBesselU p b (c : ℂ) w) z =
            generalizedBesselU p b (c : ℂ) z + z * deriv (generalizedBesselU p b (c : ℂ)) z := by
          simpa using ((hasDerivAt_id' z).fun_mul
            ((differentiable_generalizedBesselU p b (c : ℂ) z).hasDerivAt)).deriv
        rw [hd_prod]; field_simp [hz0, hu_ne z hz]

end JanowskiConvexityAndStarlikeness

/-! ### Part 3: Alternating-Series Bounds and Counterexamples to Printed Statements -/

section Counterexamples

private lemma besselKappa_ne_neg_nat_of_pos_eq {p b : ℂ} {κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hκ_pos : 0 < κ) :
    ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ) := fun k hk ↦ by
  rw [hκ] at hk
  have h0 := congrArg Complex.re hk
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h0
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma besselKappa_ne_neg_nat_of_pos {p b : ℝ} (hκ_pos : 0 < p + (b + 1) / 2) :
    ∀ k : ℕ, besselKappa (p : ℂ) (b : ℂ) ≠ -(k : ℂ) :=
  besselKappa_ne_neg_nat_of_pos_eq (besselKappa_ofReal p b) hκ_pos

private lemma alternating_series_bounds {a : ℕ → ℝ} {S : ℝ}
    (hs : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) S) (ha_dec : ∀ k : ℕ, a (k + 1) ≤ a k) :
    a 0 - a 1 ≤ S ∧ S ≤ a 0 - a 1 + a 2 := by
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k
  have htend : Tendsto s atTop (𝓝 S) := hs.tendsto_sum_nat
  have heven_step : ∀ m : ℕ, s (2 * m) ≤ s (2 * (m + 1)) := fun m ↦ by
    dsimp only [s]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      pow_add, pow_mul, pow_one]
    simp only [neg_one_sq, one_pow]; linarith [ha_dec (2 * m)]
  have hodd_step : ∀ m : ℕ, s (2 * (m + 1) + 1) ≤ s (2 * m + 1) := fun m ↦ by
    dsimp only [s]
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
      pow_add, pow_mul, pow_mul, pow_one]
    simp only [neg_one_sq, one_pow]
    have hdec := ha_dec (2 * m + 1); rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at hdec
    linarith
  have hs2 : s 2 = a 0 - a 1 := by
    dsimp only [s]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have hs3 : s 3 = a 0 - a 1 + a 2 := by
    dsimp only [s]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  exact ⟨hs2 ▸ ge_of_tendsto (htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩))
      (eventually_atTop.mpr ⟨1, fun m hm ↦
        Nat.le_induction (by rfl) (fun m _ ih ↦ ih.trans (heven_step m)) m hm⟩),
    hs3 ▸ le_of_tendsto (htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩))
      (eventually_atTop.mpr ⟨1, fun m hm ↦
        Nat.le_induction (by rfl) (fun m _ ih ↦ (hodd_step m).trans ih) m hm⟩)⟩

private lemma generalizedBesselU_ofReal_re_bounds {p b c x : ℝ}
    (hκ_pos : 0 < p + (b + 1) / 2) (ht_nn : 0 ≤ c * x / 4)
    (ht_le : c * x / 4 ≤ p + (b + 1) / 2) :
    1 - c * x / (4 * (p + (b + 1) / 2)) ≤
        (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re ∧
      (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re ≤
        1 - c * x / (4 * (p + (b + 1) / 2)) +
          (c * x) ^ 2 / (32 * (p + (b + 1) / 2) * (p + (b + 1) / 2 + 1)) := by
  set κ : ℝ := p + (b + 1) / 2
  set t : ℝ := c * x / 4
  let a : ℕ → ℝ := fun k ↦ t ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval κ)
  have hs_alt : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k)
      (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re := by
    refine (hasSum_generalizedBesselU_ofReal_re hκ_pos c x).congr_fun fun k ↦ ?_
    dsimp only [a, t]; rw [show -c * x / 4 = (-1 : ℝ) * (c * x / 4) by ring, mul_pow]; ring
  have hpoch_pos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval κ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    div_nonneg (pow_nonneg ht_nn k) (mul_nonneg (Nat.cast_nonneg _) (hpoch_pos k).le)
  have ha_dec : ∀ k : ℕ, a (k + 1) ≤ a k := fun k ↦ by
    have hfac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpoch : (ascPochhammer ℝ (k + 1)).eval κ = (ascPochhammer ℝ k).eval κ * (κ + k) :=
      ascPochhammer_succ_eval k κ
    have hfac_k1_pos : 0 < ((k : ℝ) + 1) * (κ + k) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have ha_rw : a (k + 1) = (t / (((k : ℝ) + 1) * (κ + k))) * a k := by
      dsimp only [a]; rw [pow_succ, hfac, hpoch]
      field_simp [(mul_pos (Nat.cast_pos.mpr k.factorial_pos) (hpoch_pos k)).ne', hfac_k1_pos.ne']
    rw [ha_rw]
    exact mul_le_of_le_one_left (ha_nn k)
      ((div_le_one hfac_k1_pos).mpr (ht_le.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])))
  obtain ⟨hlo, hhi⟩ := alternating_series_bounds hs_alt ha_dec
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = c * x / (4 * κ) := by simp [a, t, div_div]
  have ha2 : a 2 = (c * x) ^ 2 / (32 * κ * (κ + 1)) := by
    dsimp only [a, t]
    rw [Nat.factorial_two, Nat.cast_ofNat, ascPochhammer_succ_eval 1 κ,
      ascPochhammer_succ_eval 0 κ, ascPochhammer_zero, Polynomial.eval_one]
    push_cast; rw [div_pow, div_div]; ring
  rw [ha0, ha1] at hlo hhi; rw [ha2] at hhi; exact ⟨hlo, hhi⟩

private lemma norm_generalizedBesselU_sub_one_le {p b c : ℝ} {z : ℂ} {M : ℝ}
    (hκ_pos : 0 < p + (b + 1) / 2) (hM : 0 ≤ M) (hzM : ‖(c : ℂ) * z / 4‖ ≤ M)
    (hr_lt : M / (2 * (p + (b + 1) / 2 + 1)) < 1) :
    ‖generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z - 1‖ ≤
      (M / (p + (b + 1) / 2)) / (1 - M / (2 * (p + (b + 1) / 2 + 1))) := by
  set κ : ℝ := p + (b + 1) / 2
  have hκ_pos' : 0 < κ := hκ_pos
  set r : ℝ := M / (2 * (κ + 1))
  have hs := hasSum_generalizedBesselU (besselKappa_ne_neg_nat_of_pos hκ_pos) (c : ℂ) z
  let f : ℕ → ℂ := fun k ↦
    ((-1 : ℂ) ^ k * (c : ℂ) ^ k /
      (4 ^ k * (ascPochhammer ℂ k).eval (besselKappa (p : ℂ) (b : ℂ)))) * (z ^ k / (k ! : ℂ))
  have hs_shift : HasSum (fun k : ℕ ↦ f (k + 1))
      (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hs
    have h0_eq : f 0 = 1 := by simp [f]
    rw [Finset.sum_range_one] at h1; simpa only [f, h0_eq] using h1
  have hf_eq : ∀ k : ℕ,
      f (k + 1) = (-(c : ℂ) * z / 4) ^ (k + 1) /
        (((k + 1)! : ℂ) * (ascPochhammer ℂ (k + 1)).eval ((κ : ℂ))) := fun k ↦ by
    dsimp only [f]
    rw [besselKappa_ofReal, show -(c : ℂ) * z / 4 = (-1 : ℂ) * (c : ℂ) * z / 4 by ring,
      div_pow, mul_pow, mul_pow]; ring
  have hpoch_ne : ∀ n : ℕ, (ascPochhammer ℂ n).eval (κ : ℂ) ≠ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_ne_zero ih
        (by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : κ + n ≠ 0))
  have hw_le : ‖-(c : ℂ) * z / 4‖ ≤ M := by
    rw [show -(c : ℂ) * z / 4 = -((c : ℂ) * z / 4) by ring, norm_neg]; exact hzM
  have hr_nn : 0 ≤ r := div_nonneg hM (by linarith)
  have hterm_le : ∀ k : ℕ, ‖f (k + 1)‖ ≤ (M / κ) * r ^ k := fun k ↦ by
    induction k with
    | zero =>
      rw [hf_eq 0, pow_zero, mul_one, pow_one, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
        one_mul, ascPochhammer_succ_eval 0 (κ : ℂ), ascPochhammer_zero, Polynomial.eval_one,
        Nat.cast_zero, add_zero, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hκ_pos'.le]
      exact div_le_div_of_nonneg_right hw_le hκ_pos'.le
    | succ k ih =>
      have hratio : f (k + 2) =
          ((-(c : ℂ) * z / 4) / ((((k + 2 : ℕ) : ℂ) * ((κ : ℂ) + (k + 1 : ℕ))))) * f (k + 1) := by
        have h1 : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ((k : ℂ) + 2) ≠ 0 := by
          exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) + 2 ≠ 0)
        have h3 : (κ : ℂ) + (k : ℂ) + 1 ≠ 0 := by
          exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : κ + k + 1 ≠ 0)
        rw [hf_eq (k + 1), hf_eq k, pow_succ', Nat.factorial_succ (k + 1),
          ascPochhammer_succ_eval (k + 1) (κ : ℂ)]
        push_cast
        rw [show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring,
          show (κ : ℂ) + ((k : ℂ) + 1) = (κ : ℂ) + (k : ℂ) + 1 by ring]
        field_simp [h1, h2, h3, hpoch_ne (k + 1)]
      have hden_ge : 2 * (κ + 1) ≤ ((k + 2 : ℕ) : ℝ) * (κ + (k + 1 : ℕ)) := by
        have hk2 : (2 : ℝ) ≤ (k + 2 : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hkk1 : κ + 1 ≤ κ + (k + 1 : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hden_pos : 0 < 2 * (κ + 1) := by linarith
      have hnorm_den : ‖(((k + 2 : ℕ) : ℂ) * ((κ : ℂ) + (k + 1 : ℕ)))‖ =
          ((k + 2 : ℕ) : ℝ) * (κ + (k + 1 : ℕ)) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
          ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hr_bound : ‖(-(c : ℂ) * z / 4) /
            ((((k + 2 : ℕ) : ℂ) * ((κ : ℂ) + (k + 1 : ℕ))))‖ ≤ r := by
        rw [norm_div, hnorm_den]
        exact (div_le_div_of_nonneg_right hw_le (hden_pos.le.trans hden_ge)).trans
          (div_le_div_of_nonneg_left hM hden_pos hden_ge)
      calc ‖f (k + 2)‖ =
            ‖(-(c : ℂ) * z / 4) / ((((k + 2 : ℕ) : ℂ) * ((κ : ℂ) + (k + 1 : ℕ))))‖ *
              ‖f (k + 1)‖ := by rw [hratio, norm_mul]
        _ ≤ r * ((M / κ) * r ^ k) := mul_le_mul hr_bound ih (norm_nonneg _) hr_nn
        _ = (M / κ) * r ^ (k + 1) := by ring
  have hgeom : HasSum (fun k : ℕ ↦ (M / κ) * r ^ k) ((M / κ) / (1 - r)) := by
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (M / κ)
  have hsum_norm : Summable (fun k : ℕ ↦ ‖f (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable
  rw [← hs_shift.tsum_eq, ← hgeom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hgeom.summable)

private lemma generalizedBesselU_ofReal_eq_re (p b c x : ℝ) :
    generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re : ℂ) :=
  Complex.ext rfl (by simp)

private lemma generalizedBesselU_ne_zero_of_bound {p b c M : ℝ}
    (hκ_pos : 0 < p + (b + 1) / 2) (hM : 0 ≤ M) (hcM : |c| / 4 ≤ M)
    (hr_lt : M / (2 * (p + (b + 1) / 2 + 1)) < 1)
    (hbd : (M / (p + (b + 1) / 2)) / (1 - M / (2 * (p + (b + 1) / 2 + 1))) < 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z ≠ 0 := by
  intro z hz h0
  have hzM : ‖(c : ℂ) * z / 4‖ ≤ M := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg c) (mem_ball_zero_iff.mp hz).le)
      (by norm_num)).trans hcM
  have hlt := lt_of_le_of_lt (norm_generalizedBesselU_sub_one_le hκ_pos hM hzM hr_lt) hbd
  rw [h0, zero_sub, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Counterexample to the printed Janowski convexity inequality: with `p = -5/4`, `b = 2`, `c = 3`,
`A = 1/10`, `B = -1`, every standing and printed hypothesis holds on `Metric.ball (0 : ℂ) 1`
(including nonvanishing of $u'_p$ and $u''_p$ and $(A - B) u'_p(z) \neq (1 + B) z u''_p(z)$), yet
$1 + z u''_p(z) / u'_p(z)$ fails to be subordinate to `janowskiMoebius A B`. -/
theorem exists_counterexample_thm_jan_convex :
    ∃ p b c A B : ℝ,
      (∀ k : ℕ, besselKappa (p : ℂ) (b : ℂ) ≠ -(k : ℂ)) ∧
      -1 ≤ B ∧ B ≤ 0 ∧ 0 < A ∧ A ≤ 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((A : ℂ) - B) * deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z ≠
          (1 + (B : ℂ)) * z * deriv (deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ))) z) ∧
      (p + (b + 1) / 2) * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (1 + A - B) ∧
      (1 + A - B + (p + (b + 1) / 2) * (1 + B)) *
          (1 - A + B + (p + (b + 1) / 2) * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 -
          |(B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * (p + (b + 1) / 2)) /
              (2 * (A - B)) * c| ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv (deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ))) z ≠ 0) ∧
      ¬ Complex.IsSubordinate
          (fun z ↦ 1 + z * deriv (deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ))) z /
            deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z)
          (janowskiMoebius A B) := by
  have hκ0 : besselKappa ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ≠ 0 := by
    rw [besselKappa_ofReal]; norm_num
  have hκ1 : besselKappa ((-1 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ≠ 0 := by
    rw [besselKappa_ofReal]; norm_num
  have hu1_ne := generalizedBesselU_ne_zero_of_bound (p := -1 / 4) (b := 2) (c := 3) (M := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu2_ne := generalizedBesselU_ne_zero_of_bound (p := 3 / 4) (b := 2) (c := 3) (M := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd1_eq : ∀ w : ℂ,
      deriv (generalizedBesselU ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ)) w =
      (-((3 : ℝ) : ℂ) / (4 * besselKappa ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ))) *
        generalizedBesselU ((-1 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ) w := fun w ↦ by
    rw [deriv_generalizedBesselU_eq hκ0, show ((-5 / 4 : ℝ) : ℂ) + 1 = ((-1 / 4 : ℝ) : ℂ) by
      push_cast; ring]
  have hd2_eq : ∀ w : ℂ,
      deriv (deriv (generalizedBesselU ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ))) w =
      (-((3 : ℝ) : ℂ) / (4 * besselKappa ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ))) *
        (-((3 : ℝ) : ℂ) / (4 * besselKappa ((-1 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ))) *
        generalizedBesselU ((3 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ) w := fun w ↦ by
    have hf : deriv (generalizedBesselU ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ)) = fun u ↦
        (-((3 : ℝ) : ℂ) / (4 * besselKappa ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ))) *
          generalizedBesselU ((-1 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ) u := funext hd1_eq
    rw [hf, (((differentiable_generalizedBesselU _ _ _ w).hasDerivAt).const_mul _).deriv,
      deriv_generalizedBesselU_eq hκ1, show ((-1 / 4 : ℝ) : ℂ) + 1 = ((3 / 4 : ℝ) : ℂ) by
        push_cast; ring]
    ring
  have hu'_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (generalizedBesselU ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ)) z ≠ 0 :=
    fun z hz ↦ by
      rw [hd1_eq z]
      exact mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hκ0)) (hu1_ne z hz)
  refine ⟨-5 / 4, 2, 3, 1 / 10, -1, besselKappa_ne_neg_nat_of_pos (by norm_num),
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    hu'_ne, ?_, ?_⟩
  · intro z hz
    rw [show (1 + ((-1 : ℝ) : ℂ)) = 0 by norm_num, zero_mul, zero_mul]
    exact mul_ne_zero (by norm_num) (hu'_ne z hz)
  · intro z hz; rw [hd2_eq z]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hκ0))
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hκ1))) (hu2_ne z hz)
  · intro hsub
    obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
    have hz34 : ((3 / 4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
    have hω_ball := hω.mapsTo hz34
    have hre_gt : (9 / 20 : ℝ) <
        (janowskiMoebius ((1 / 10 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) (ω ((3 / 4 : ℝ) : ℂ))).re := by
      set w : ℂ := ω ((3 / 4 : ℝ) : ℂ)
      have h1w : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hω_ball)).ne_zero
      have hid : janowskiMoebius ((1 / 10 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) w =
          ((9 / 20 : ℝ) : ℂ) + ((11 / 20 : ℝ) : ℂ) * Complex.cayleyCaratheodoryKernel w := by
        rw [janowskiMoebius_apply, Complex.cayleyCaratheodoryKernel_apply,
          show (1 : ℂ) + ((-1 : ℝ) : ℂ) * w = 1 - w by push_cast; ring]
        push_cast; field_simp [h1w]; ring
      have hker := Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hω_ball
      rw [hid, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; nlinarith
    have hev := heq hz34
    rw [Function.comp_apply] at hev; rw [← hev] at hre_gt
    obtain ⟨hu1_lo, hu1_hi⟩ := generalizedBesselU_ofReal_re_bounds (p := -1 / 4) (b := 2) (c := 3)
      (x := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hu2_lo, _⟩ := generalizedBesselU_ofReal_re_bounds (p := 3 / 4) (b := 2) (c := 3)
      (x := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    set u1 : ℝ :=
      (generalizedBesselU ((-1 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ) ((3 / 4 : ℝ) : ℂ)).re
    set u2 : ℝ :=
      (generalizedBesselU ((3 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ) ((3 / 4 : ℝ) : ℂ)).re
    have hu1_re_pos : 0 < u1 := by linarith
    have hratio_eq :
        1 + ((3 / 4 : ℝ) : ℂ) *
            deriv (deriv (generalizedBesselU ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ)))
              ((3 / 4 : ℝ) : ℂ) /
            deriv (generalizedBesselU ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ))
              ((3 / 4 : ℝ) : ℂ) =
          ((1 - (9 / 20 : ℝ) * (u2 / u1) : ℝ) : ℂ) := by
      rw [hd1_eq, hd2_eq, generalizedBesselU_ofReal_eq_re (-1 / 4) 2 3 (3 / 4),
        generalizedBesselU_ofReal_eq_re (3 / 4) 2 3 (3 / 4),
        show besselKappa ((-1 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ) = ((5 / 4 : ℝ) : ℂ) by
          rw [besselKappa_ofReal]; norm_num]
      have hu1r_ne : (u1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu1_re_pos.ne'
      dsimp only [u1, u2] at hu1r_ne ⊢
      set K : ℂ := besselKappa ((-5 / 4 : ℝ) : ℂ) ((2 : ℝ) : ℂ)
      have hK_ne : K ≠ 0 := hκ0
      field_simp [hK_ne, hu1r_ne]; push_cast; ring
    dsimp only at hre_gt; rw [hratio_eq, Complex.ofReal_re] at hre_gt
    have hu1_ub : u1 ≤ 97 / 160 := by linarith
    have hu2_lb : (3 / 4 : ℝ) ≤ u2 := by linarith
    have hdiv_ge : (3 / 4 : ℝ) / (97 / 160) ≤ u2 / u1 :=
      (div_le_div_of_nonneg_right hu2_lb (by norm_num)).trans
        (div_le_div_of_nonneg_left (by linarith) hu1_re_pos hu1_ub)
    linarith

/-- Counterexample to the printed Janowski starlikeness inequality: with `p = 10`, `b = 2`,
`c = 4`, `A = -9/10`, `B = -1`, all standing and printed hypotheses hold (including
$(A - B) u'_{p-1}(z) \neq (1 + B) z u''_{p-1}(z)$ on `Metric.ball (0 : ℂ) 1`), yet
$z u_p(z) \notin \mathcal{S}^*[A, B]$. -/
theorem exists_counterexample_thm_jan_starlike :
    ∃ p b c A B : ℝ,
      (∀ k : ℕ, besselKappa (p : ℂ) (b : ℂ) ≠ -(k : ℂ)) ∧
      (∀ k : ℕ, besselKappa ((p - 1 : ℝ) : ℂ) (b : ℂ) ≠ -(k : ℂ)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((A : ℂ) - B) * deriv (generalizedBesselU ((p - 1 : ℝ) : ℂ) (b : ℂ) (c : ℂ)) z ≠
          (1 + (B : ℂ)) * z *
            deriv (deriv (generalizedBesselU ((p - 1 : ℝ) : ℂ) (b : ℂ) (c : ℂ))) z) ∧
      -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧
      (p + (b + 1) / 2) * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (A - 2 * B) ∧
      (A - 2 * B + (p + (b + 1) / 2) * (1 + B)) *
          (2 * B - A + (p + (b + 1) / 2) * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B)) * c ^ 2 +
          |(B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * (p + (b + 1) / 2)) /
              (2 * (A - B)) * c| ∧
      ¬ IsJanowskiStarlike A B (fun z ↦ z * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z) := by
  have hu10_ne := generalizedBesselU_ne_zero_of_bound (p := 10) (b := 2) (c := 4) (M := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hκ9 : besselKappa (((10 - 1 : ℝ) : ℂ)) ((2 : ℝ) : ℂ) ≠ 0 := by
    rw [besselKappa_ofReal]; norm_num
  have hκ10 : besselKappa ((10 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ≠ 0 := by
    rw [besselKappa_ofReal]; norm_num
  refine ⟨10, 2, 4, -9 / 10, -1, besselKappa_ne_neg_nat_of_pos (by norm_num),
    besselKappa_ne_neg_nat_of_pos (by norm_num), ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  · intro z hz
    rw [show (1 + ((-1 : ℝ) : ℂ)) = 0 by norm_num, zero_mul, zero_mul,
      deriv_generalizedBesselU_eq hκ9, show ((10 - 1 : ℝ) : ℂ) + 1 = ((10 : ℝ) : ℂ) by norm_num]
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hκ9)) (hu10_ne z hz))
  · intro hstar
    have hcar := (isJanowskiStarlike_iff.mp hstar).2.2
    have hre_gt := ((re_gt_of_isJanowskiCaratheodory_neg_one (A := -9 / 10) (by norm_num)
      (by norm_num)).mp hcar).2.2 ((3 / 4 : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num)
    obtain ⟨hu10_lo, hu10_hi⟩ := generalizedBesselU_ofReal_re_bounds (p := 10) (b := 2) (c := 4)
      (x := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hu11_lo, _⟩ := generalizedBesselU_ofReal_re_bounds (p := 11) (b := 2) (c := 4)
      (x := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    set u10 : ℝ :=
      (generalizedBesselU ((10 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((4 : ℝ) : ℂ) ((3 / 4 : ℝ) : ℂ)).re
    set u11 : ℝ :=
      (generalizedBesselU ((11 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((4 : ℝ) : ℂ) ((3 / 4 : ℝ) : ℂ)).re
    have hu10_re_pos : 0 < u10 := by linarith
    have hval_eq :
        Complex.logDerivNormalized
            (fun w ↦ w * generalizedBesselU ((10 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((4 : ℝ) : ℂ) w)
            ((3 / 4 : ℝ) : ℂ) =
          ((1 - (3 / 46 : ℝ) * (u11 / u10) : ℝ) : ℂ) := by
      rw [Complex.logDerivNormalized_def, dslope_id_mul_generalizedBesselU,
        deriv_generalizedBesselU_eq hκ10,
        show ((10 : ℝ) : ℂ) + 1 = ((11 : ℝ) : ℂ) by norm_num,
        show besselKappa ((10 : ℝ) : ℂ) ((2 : ℝ) : ℂ) = ((23 / 2 : ℝ) : ℂ) by
          rw [besselKappa_ofReal]; norm_num,
        generalizedBesselU_ofReal_eq_re 10 2 4 (3 / 4),
        generalizedBesselU_ofReal_eq_re 11 2 4 (3 / 4)]
      have hu10r_ne : (u10 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu10_re_pos.ne'
      dsimp only [u10, u11] at hu10r_ne ⊢
      push_cast; field_simp [hu10r_ne]; ring
    rw [hval_eq, Complex.ofReal_re] at hre_gt
    have hu10_ub : u10 ≤ 4309 / 4600 := by linarith
    have hu11_lb : (47 / 50 : ℝ) ≤ u11 := by linarith
    have hdiv_ge : (47 / 50 : ℝ) / (4309 / 4600) ≤ u11 / u10 :=
      (div_le_div_of_nonneg_right hu11_lb (by norm_num)).trans
        (div_le_div_of_nonneg_left (by linarith) hu10_re_pos hu10_ub)
    linarith

end Counterexamples

/-! ### Part 4: Non-Degenerate Intended-Domain Joint Witnesses -/

section Witnesses

/-- Non-degenerate intended-domain witness with non-real complex parameters `p, b : ℂ`
(`p.im ≠ 0`, `besselKappa p b = κ`, `c ≠ 0`, `A ≠ B`) confirming joint satisfiability of all
hypotheses and the conclusion of repaired Janowski convexity
(`generalizedBesselU_janowskiConvex`). -/
theorem exists_intended_witness_thm_jan_convex :
    ∃ (p b : ℂ) (c κ A B : ℝ),
      besselKappa p b = (κ : ℂ) ∧ p.im ≠ 0 ∧ c ≠ 0 ∧ A ≠ B ∧
      -1 ≤ B ∧ B ≤ 0 ∧ 0 < A ∧ A ≤ 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (generalizedBesselU p b (c : ℂ)) z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((A : ℂ) - B) * deriv (generalizedBesselU p b (c : ℂ)) z ≠
          (1 + (B : ℂ)) * z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z) ∧
      κ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (1 + A - B) ∧
      (1 + A - B + κ * (1 + B)) * (1 - A + B + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(2 * B - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c| ∧
      IsJanowskiCaratheodory A B (fun z ↦
        1 + z * deriv (deriv (generalizedBesselU p b (c : ℂ))) z /
          deriv (generalizedBesselU p b (c : ℂ)) z) := by
  have hκ : besselKappa (2 + Complex.I) (2 - 2 * Complex.I) = ((7 / 2 : ℝ) : ℂ) := by
    rw [besselKappa_def]; push_cast; ring
  obtain ⟨hu', hden, hJ⟩ := generalizedBesselU_janowskiConvex_unconditional
    (c := 1) (A := 1 / 2) (B := -1 / 4) hκ (by norm_num) (by norm_num) (by norm_num) one_ne_zero
    (besselKappa_ne_neg_nat_of_pos_eq hκ (by norm_num)) (by norm_num) (by norm_num)
  exact ⟨2 + Complex.I, 2 - 2 * Complex.I, 1, 7 / 2, 1 / 2, -1 / 4, hκ, by simp, one_ne_zero,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hu', hden, by norm_num,
    by norm_num, hJ⟩

/-- Non-degenerate intended-domain witness with non-real complex parameters `p, b : ℂ`
(`p.im ≠ 0`, `besselKappa p b = κ`, `c ≠ 0`, `A ≠ B`) confirming joint satisfiability of all
hypotheses and the conclusion of repaired Janowski starlikeness
(`id_mul_generalizedBesselU_isJanowskiStarlike`). -/
theorem exists_intended_witness_thm_jan_starlike :
    ∃ (p b : ℂ) (c κ A B : ℝ),
      besselKappa p b = (κ : ℂ) ∧ p.im ≠ 0 ∧ c ≠ 0 ∧ A ≠ B ∧
      -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧
      (∀ k : ℕ, besselKappa p b ≠ -(k : ℂ)) ∧
      κ * (1 + B) ≥ (1 + B) ^ 2 / (4 * (A - B)) * |c| - (A - 2 * B) ∧
      (A - 2 * B + κ * (1 + B)) * (2 * B - A + κ * (1 - B)) ≥
        (1 - B ^ 2) ^ 2 / (16 * (A - B) ^ 2) * c ^ 2 +
          |(B + B ^ 3 - (A - B) * (1 + B ^ 2) + (1 - B ^ 2) * B * κ) / (2 * (A - B)) * c| ∧
      IsJanowskiStarlike A B (fun z ↦ z * generalizedBesselU p b (c : ℂ) z) := by
  have hκ : besselKappa (3 + Complex.I) (2 - 2 * Complex.I) = ((9 / 2 : ℝ) : ℂ) := by
    rw [besselKappa_def]; push_cast; ring
  have hκ_ne := besselKappa_ne_neg_nat_of_pos_eq hκ (by norm_num)
  exact ⟨3 + Complex.I, 2 - 2 * Complex.I, 1, 9 / 2, 1 / 2, -1 / 4, hκ, by simp, one_ne_zero,
    by norm_num, by norm_num, by norm_num, by norm_num, hκ_ne, by norm_num, by norm_num,
    id_mul_generalizedBesselU_isJanowskiStarlike hκ (by norm_num) (by norm_num) (by norm_num)
      hκ_ne (by norm_num) (by norm_num)⟩

end Witnesses

end Papers.arxiv_1506_03138
