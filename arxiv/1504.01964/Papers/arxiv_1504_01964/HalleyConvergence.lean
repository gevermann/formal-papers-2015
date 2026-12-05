module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Roberts, "A Robust Approximation to a
   Lambert-Type Function", arXiv:1504.01964v1, https://arxiv.org/abs/1504.01964. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_01964.HalleyIteration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cubic Convergence and Kuki's Non-Test for the Halley Algorithm

Formalizes the Halley iteration sequence $y_{n+1} = \mathrm{halleyStepLogW}(x, y_n)$ initialized at
$y_0(x) = \mathrm{initialEstimate}(x)$, proves fourth-order Taylor remainder bounds for the Halley
error numerator, establishes local and global third-order (cubic) error contractions
$|y_{n+1} - g(x)| \le C |y_n - g(x)|^3$, proves unconditional convergence $y_n \to g(x)$ as
$n \to \infty$ for every $x \in \mathbb{R}$, and proves Kuki's fixed-iteration convergence
non-test (a deterministic iteration count $N(\varepsilon)$ guaranteeing
$|y_N(x) - g(x)| < \varepsilon$ uniformly in $x$).

## Main declarations

* `Papers.arxiv_1504_01964.halleyIter`: $n$-step Halley iterate starting from `initialEstimate x`.
* `Papers.arxiv_1504_01964.halley_RA_bound`, `Papers.arxiv_1504_01964.halley_RB_bound`:
  fourth-order Taylor remainder bounds for the Halley error numerator components.
* `Papers.arxiv_1504_01964.abs_halleyStepLogW_sub_le_two_fifths_cube`,
  `Papers.arxiv_1504_01964.abs_halleyStepLogW_sub_le_twenty_fifth_cube`,
  `Papers.arxiv_1504_01964.abs_halleyStepLogW_sub_le_tenth_cube`: third-order (cubic)
  single-step error contractions.
* `Papers.arxiv_1504_01964.abs_halleyIter_sub_le_succ`,
  `Papers.arxiv_1504_01964.abs_halleyIter_sub_le_pow`,
  `Papers.arxiv_1504_01964.tendsto_halleyIter_logLambertWExp`: global cubic convergence
  $y_n(x) \to g(x)$ for every $x \in \mathbb{R}$.
* `Papers.arxiv_1504_01964.kuki_fixed_iteration_non_test`: deterministic iteration count $N$
  independent of $x$ achieving $|y_N(x) - g(x)| < \varepsilon$ without a convergence test.

## Source correspondence

* `robust-lamw-approx.tex` (`arXiv:1504.01964v1`):
  - Section 3 (cubic convergence of Halley's method): `halleyIter`,
    `abs_halleyStepLogW_sub_le_two_fifths_cube`, `abs_halleyStepLogW_sub_le_twenty_fifth_cube`,
    `abs_halleyStepLogW_sub_le_tenth_cube`, `abs_halleyIter_sub_le_succ`,
    `abs_halleyIter_sub_le_pow`, `tendsto_halleyIter_logLambertWExp`.
  - Section 3 (Kuki's convergence non-test): `kuki_fixed_iteration_non_test`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1504_01964

/-! ### Halley iteration sequence -/

/-- Sequence of Halley iterates $y_n(x)$ for $y + e^y = x$ initialized at
$y_0(x) = \mathrm{initialEstimate}(x)$. -/
def halleyIter (x : ℝ) : ℕ → ℝ
  | 0 => initialEstimate x
  | n + 1 => halleyStepLogW x (halleyIter x n)

/-- Zeroth Halley iterate is the piecewise initial estimate $y_0(x)$. -/
@[simp, grind =]
theorem halleyIter_zero (x : ℝ) : halleyIter x 0 = initialEstimate x := by
  rfl

/-- Recursive step relation $y_{n+1}(x) = \mathrm{halleyStepLogW}(x, y_n(x))$. -/
@[simp, grind =]
theorem halleyIter_succ (x : ℝ) (n : ℕ) :
    halleyIter x (n + 1) = halleyStepLogW x (halleyIter x n) := by
  rfl

/-! ### Elementary third- and fourth-order Taylor remainder bounds -/

private lemma abs_le_sixth_mul_cubed_of_deriv3_le {f f' f'' f''' : ℝ → ℝ} {r M : ℝ}
    (hr : 0 ≤ r)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hf''0 : f'' 0 = 0)
    (hd1 : ∀ t, HasDerivAt f (f' t) t)
    (hd2 : ∀ t, HasDerivAt f' (f'' t) t)
    (hd3 : ∀ t, HasDerivAt f'' (f''' t) t)
    (hbound : ∀ t ∈ Icc (-r) r, |f''' t| ≤ M) :
    ∀ δ ∈ Icc (-r) r, |f δ| ≤ (M / 6) * |δ| ^ 3 := by
  have hc2 : Continuous f'' := continuous_iff_continuousAt.mpr fun t ↦ (hd3 t).continuousAt
  have hc1 : Continuous f' := continuous_iff_continuousAt.mpr fun t ↦ (hd2 t).continuousAt
  have hc0 : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd1 t).continuousAt
  have hpos_part : ∀ t ∈ Icc (0 : ℝ) r, |f t| ≤ (M / 6) * t ^ 3 := by
    have h2_up : MonotoneOn (fun t : ℝ ↦ M * t - f'' t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul continuous_id).sub hc2).continuousOn
        (fun t _ ↦
          (((hasDerivAt_id t).const_mul M).sub (hd3 t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ M * s - f'' s) (M * 1 - f''' t) t :=
        ((hasDerivAt_id t).const_mul M).sub (hd3 t)
      rw [hd.deriv]
      have ht' : t ∈ Icc (-r) r := ⟨by linarith [ht.1], ht.2.le⟩
      linarith [(abs_le.mp (hbound t ht')).2]
    have h2_lo : MonotoneOn (fun t : ℝ ↦ M * t + f'' t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul continuous_id).add hc2).continuousOn
        (fun t _ ↦
          (((hasDerivAt_id t).const_mul M).add (hd3 t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ M * s + f'' s) (M * 1 + f''' t) t :=
        ((hasDerivAt_id t).const_mul M).add (hd3 t)
      rw [hd.deriv]
      have ht' : t ∈ Icc (-r) r := ⟨by linarith [ht.1], ht.2.le⟩
      linarith [(abs_le.mp (hbound t ht')).1]
    have h1_up : MonotoneOn (fun t : ℝ ↦ (M / 2) * t ^ 2 - f' t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 2)).sub hc1).continuousOn
        (fun t _ ↦
          ((((hasDerivAt_pow 2 t).const_mul (M / 2)).sub
            (hd2 t))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2 - f' s)
          ((M / 2) * ((2 : ℕ) * t ^ 1) - f'' t) t :=
        ((hasDerivAt_pow 2 t).const_mul (M / 2)).sub (hd2 t)
      rw [hd.deriv]
      have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
      have hle := h2_up h0 (Ioo_subset_Icc_self ht) ht.1.le
      simp only [mul_zero, hf''0, sub_self] at hle
      push_cast at hle ⊢
      linarith
    have h1_lo : MonotoneOn (fun t : ℝ ↦ (M / 2) * t ^ 2 + f' t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 2)).add hc1).continuousOn
        (fun t _ ↦
          ((((hasDerivAt_pow 2 t).const_mul (M / 2)).add
            (hd2 t))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2 + f' s)
          ((M / 2) * ((2 : ℕ) * t ^ 1) + f'' t) t :=
        ((hasDerivAt_pow 2 t).const_mul (M / 2)).add (hd2 t)
      rw [hd.deriv]
      have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
      have hle := h2_lo h0 (Ioo_subset_Icc_self ht) ht.1.le
      simp only [mul_zero, hf''0, add_zero] at hle
      push_cast at hle ⊢
      linarith
    have h0_up : MonotoneOn (fun t : ℝ ↦ (M / 6) * t ^ 3 - f t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 3)).sub hc0).continuousOn
        (fun t _ ↦
          ((((hasDerivAt_pow 3 t).const_mul (M / 6)).sub
            (hd1 t))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 6) * s ^ 3 - f s)
          ((M / 6) * ((3 : ℕ) * t ^ 2) - f' t) t :=
        ((hasDerivAt_pow 3 t).const_mul (M / 6)).sub (hd1 t)
      rw [hd.deriv]
      have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
      have hle := h1_up h0 (Ioo_subset_Icc_self ht) ht.1.le
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, hf'0,
        sub_self] at hle
      push_cast at hle ⊢
      linarith
    have h0_lo : MonotoneOn (fun t : ℝ ↦ (M / 6) * t ^ 3 + f t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 3)).add hc0).continuousOn
        (fun t _ ↦
          ((((hasDerivAt_pow 3 t).const_mul (M / 6)).add
            (hd1 t))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 6) * s ^ 3 + f s)
          ((M / 6) * ((3 : ℕ) * t ^ 2) + f' t) t :=
        ((hasDerivAt_pow 3 t).const_mul (M / 6)).add (hd1 t)
      rw [hd.deriv]
      have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
      have hle := h1_lo h0 (Ioo_subset_Icc_self ht) ht.1.le
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, hf'0,
        add_zero] at hle
      push_cast at hle ⊢
      linarith
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
    have hu := h0_up h0 ht ht.1
    have hl := h0_lo h0 ht ht.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, hf0, sub_self,
      add_zero] at hu hl
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  intro δ hδ
  rcases le_total 0 δ with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg]
    exact hpos_part δ ⟨hnonneg, hδ.2⟩
  · have hneg : -δ ∈ Icc (0 : ℝ) r := ⟨by linarith, by linarith [hδ.1]⟩
    have hg : |f (-(-δ))| ≤ (M / 6) * (-δ) ^ 3 := by
      have h2_up : MonotoneOn (fun t : ℝ ↦ M * t - f'' (-t)) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          ((continuous_const.mul continuous_id).sub (hc2.comp continuous_neg)).continuousOn
          (fun t _ ↦ (((hasDerivAt_id t).const_mul M).sub
            ((hd3 (-t)).comp t (hasDerivAt_neg t))).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s : ℝ ↦ M * s - f'' (-s)) (M * 1 - f''' (-t) * (-1)) t :=
          ((hasDerivAt_id t).const_mul M).sub ((hd3 (-t)).comp t (hasDerivAt_neg t))
        rw [hd.deriv]
        have ht' : -t ∈ Icc (-r) r := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith [(abs_le.mp (hbound (-t) ht')).1]
      have h2_lo : MonotoneOn (fun t : ℝ ↦ M * t + f'' (-t)) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          ((continuous_const.mul continuous_id).add (hc2.comp continuous_neg)).continuousOn
          (fun t _ ↦ (((hasDerivAt_id t).const_mul M).add
            ((hd3 (-t)).comp t (hasDerivAt_neg t))).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s : ℝ ↦ M * s + f'' (-s)) (M * 1 + f''' (-t) * (-1)) t :=
          ((hasDerivAt_id t).const_mul M).add ((hd3 (-t)).comp t (hasDerivAt_neg t))
        rw [hd.deriv]
        have ht' : -t ∈ Icc (-r) r := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith [(abs_le.mp (hbound (-t) ht')).2]
      have h1_up : MonotoneOn (fun t : ℝ ↦ (M / 2) * t ^ 2 + f' (-t)) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          ((continuous_const.mul (continuous_id.pow 2)).add
            (hc1.comp continuous_neg)).continuousOn
          (fun t _ ↦ ((((hasDerivAt_pow 2 t).const_mul (M / 2)).add
            ((hd2 (-t)).comp t (hasDerivAt_neg t)))).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2 + f' (-s))
            ((M / 2) * ((2 : ℕ) * t ^ 1) + f'' (-t) * (-1)) t :=
          ((hasDerivAt_pow 2 t).const_mul (M / 2)).add ((hd2 (-t)).comp t (hasDerivAt_neg t))
        rw [hd.deriv]
        have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
        have hle := h2_up h0 (Ioo_subset_Icc_self ht) ht.1.le
        simp only [mul_zero, neg_zero, hf''0, sub_self] at hle
        push_cast at hle ⊢
        linarith
      have h1_lo : MonotoneOn (fun t : ℝ ↦ (M / 2) * t ^ 2 - f' (-t)) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          ((continuous_const.mul (continuous_id.pow 2)).sub
            (hc1.comp continuous_neg)).continuousOn
          (fun t _ ↦ ((((hasDerivAt_pow 2 t).const_mul (M / 2)).sub
            ((hd2 (-t)).comp t (hasDerivAt_neg t)))).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2 - f' (-s))
            ((M / 2) * ((2 : ℕ) * t ^ 1) - f'' (-t) * (-1)) t :=
          ((hasDerivAt_pow 2 t).const_mul (M / 2)).sub ((hd2 (-t)).comp t (hasDerivAt_neg t))
        rw [hd.deriv]
        have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
        have hle := h2_lo h0 (Ioo_subset_Icc_self ht) ht.1.le
        simp only [mul_zero, neg_zero, hf''0, add_zero] at hle
        push_cast at hle ⊢
        linarith
      have h0_up : MonotoneOn (fun t : ℝ ↦ (M / 6) * t ^ 3 - f (-t)) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          ((continuous_const.mul (continuous_id.pow 3)).sub
            (hc0.comp continuous_neg)).continuousOn
          (fun t _ ↦ ((((hasDerivAt_pow 3 t).const_mul (M / 6)).sub
            ((hd1 (-t)).comp t (hasDerivAt_neg t)))).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s : ℝ ↦ (M / 6) * s ^ 3 - f (-s))
            ((M / 6) * ((3 : ℕ) * t ^ 2) - f' (-t) * (-1)) t :=
          ((hasDerivAt_pow 3 t).const_mul (M / 6)).sub ((hd1 (-t)).comp t (hasDerivAt_neg t))
        rw [hd.deriv]
        have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
        have hle := h1_up h0 (Ioo_subset_Icc_self ht) ht.1.le
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
          hf'0, add_zero] at hle
        push_cast at hle ⊢
        linarith
      have h0_lo : MonotoneOn (fun t : ℝ ↦ (M / 6) * t ^ 3 + f (-t)) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          ((continuous_const.mul (continuous_id.pow 3)).add
            (hc0.comp continuous_neg)).continuousOn
          (fun t _ ↦ ((((hasDerivAt_pow 3 t).const_mul (M / 6)).add
            ((hd1 (-t)).comp t (hasDerivAt_neg t)))).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s : ℝ ↦ (M / 6) * s ^ 3 + f (-s))
            ((M / 6) * ((3 : ℕ) * t ^ 2) + f' (-t) * (-1)) t :=
          ((hasDerivAt_pow 3 t).const_mul (M / 6)).add ((hd1 (-t)).comp t (hasDerivAt_neg t))
        rw [hd.deriv]
        have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
        have hle := h1_lo h0 (Ioo_subset_Icc_self ht) ht.1.le
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
          hf'0, sub_self] at hle
        push_cast at hle ⊢
        linarith
      have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
      have hu := h0_up h0 hneg hneg.1
      have hl := h0_lo h0 hneg hneg.1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, hf0,
        sub_self, add_zero] at hu hl
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [neg_neg] at hg
    rw [abs_of_nonpos hnonpos]
    exact hg

private lemma abs_le_twenty_fourth_mul_pow4_of_deriv4_le
    {f f' f'' f''' f'''' : ℝ → ℝ} {r M : ℝ}
    (hr : 0 ≤ r)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hf''0 : f'' 0 = 0) (hf'''0 : f''' 0 = 0)
    (hd1 : ∀ t, HasDerivAt f (f' t) t)
    (hd2 : ∀ t, HasDerivAt f' (f'' t) t)
    (hd3 : ∀ t, HasDerivAt f'' (f''' t) t)
    (hd4 : ∀ t, HasDerivAt f''' (f'''' t) t)
    (hbound : ∀ t ∈ Icc (-r) r, |f'''' t| ≤ M) :
    ∀ δ ∈ Icc (-r) r, |f δ| ≤ (M / 24) * δ ^ 4 := by
  have hc0 : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd1 t).continuousAt
  have hd1_bound : ∀ t ∈ Icc (-r) r, |f' t| ≤ (M / 6) * |t| ^ 3 :=
    abs_le_sixth_mul_cubed_of_deriv3_le hr hf'0 hf''0 hf'''0 hd2 hd3 hd4 hbound
  have hpos_part : ∀ t ∈ Icc (0 : ℝ) r, |f t| ≤ (M / 24) * t ^ 4 := by
    have h0_up : MonotoneOn (fun t : ℝ ↦ (M / 24) * t ^ 4 - f t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 4)).sub hc0).continuousOn
        (fun t _ ↦
          ((((hasDerivAt_pow 4 t).const_mul (M / 24)).sub
            (hd1 t))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 24) * s ^ 4 - f s)
          ((M / 24) * ((4 : ℕ) * t ^ 3) - f' t) t :=
        ((hasDerivAt_pow 4 t).const_mul (M / 24)).sub (hd1 t)
      rw [hd.deriv]
      have ht' : t ∈ Icc (-r) r := ⟨by linarith [ht.1], ht.2.le⟩
      have hb := hd1_bound t ht'
      rw [abs_of_nonneg ht.1.le] at hb
      have hle := (abs_le.mp hb).2
      push_cast at hle ⊢
      linarith
    have h0_lo : MonotoneOn (fun t : ℝ ↦ (M / 24) * t ^ 4 + f t) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 4)).add hc0).continuousOn
        (fun t _ ↦
          ((((hasDerivAt_pow 4 t).const_mul (M / 24)).add
            (hd1 t))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 24) * s ^ 4 + f s)
          ((M / 24) * ((4 : ℕ) * t ^ 3) + f' t) t :=
        ((hasDerivAt_pow 4 t).const_mul (M / 24)).add (hd1 t)
      rw [hd.deriv]
      have ht' : t ∈ Icc (-r) r := ⟨by linarith [ht.1], ht.2.le⟩
      have hb := hd1_bound t ht'
      rw [abs_of_nonneg ht.1.le] at hb
      have hle := (abs_le.mp hb).1
      push_cast at hle ⊢
      linarith
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
    have hu := h0_up h0 ht ht.1
    have hl := h0_lo h0 ht ht.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, hf0, sub_self,
      add_zero] at hu hl
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  intro δ hδ
  rcases le_total 0 δ with hnonneg | hnonpos
  · exact hpos_part δ ⟨hnonneg, hδ.2⟩
  · have hneg : -δ ∈ Icc (0 : ℝ) r := ⟨by linarith, by linarith [hδ.1]⟩
    have h0_up : MonotoneOn (fun t : ℝ ↦ (M / 24) * t ^ 4 - f (-t)) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 4)).sub
          (hc0.comp continuous_neg)).continuousOn
        (fun t _ ↦ ((((hasDerivAt_pow 4 t).const_mul (M / 24)).sub
          ((hd1 (-t)).comp t (hasDerivAt_neg t)))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 24) * s ^ 4 - f (-s))
          ((M / 24) * ((4 : ℕ) * t ^ 3) - f' (-t) * (-1)) t :=
        ((hasDerivAt_pow 4 t).const_mul (M / 24)).sub ((hd1 (-t)).comp t (hasDerivAt_neg t))
      rw [hd.deriv]
      have ht' : -t ∈ Icc (-r) r := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hb := hd1_bound (-t) ht'
      have hle := (abs_le.mp hb).1
      rw [abs_neg, abs_of_pos ht.1] at hle
      push_cast at hle ⊢
      have hneg1 : f' (-t) * (-1) = -f' (-t) := by ring
      rw [hneg1]
      linarith
    have h0_lo : MonotoneOn (fun t : ℝ ↦ (M / 24) * t ^ 4 + f (-t)) (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 4)).add
          (hc0.comp continuous_neg)).continuousOn
        (fun t _ ↦ ((((hasDerivAt_pow 4 t).const_mul (M / 24)).add
          ((hd1 (-t)).comp t (hasDerivAt_neg t)))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (M / 24) * s ^ 4 + f (-s))
          ((M / 24) * ((4 : ℕ) * t ^ 3) + f' (-t) * (-1)) t :=
        ((hasDerivAt_pow 4 t).const_mul (M / 24)).add ((hd1 (-t)).comp t (hasDerivAt_neg t))
      rw [hd.deriv]
      have ht' : -t ∈ Icc (-r) r := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hb := hd1_bound (-t) ht'
      have hle := (abs_le.mp hb).2
      rw [abs_neg, abs_of_pos ht.1] at hle
      push_cast at hle ⊢
      have hneg1 : f' (-t) * (-1) = -f' (-t) := by ring
      have hmul4 : M / 24 * (4 * t ^ 3) = M / 6 * t ^ 3 := by ring
      rw [hneg1, hmul4, ← sub_eq_add_neg, sub_nonneg]
      linarith
    have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
    have hu := h0_up h0 hneg hneg.1
    have hl := h0_lo h0 hneg hneg.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, hf0,
      sub_self, add_zero] at hu hl
    have hneg_pow : (-δ) ^ 4 = δ ^ 4 := by ring
    rw [neg_neg, hneg_pow] at hu hl
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Rational lower and upper enclosures for $e^{-8/25}$ and $e^{8/25}$. -/
theorem exp_eight_twenty_fifths_bounds :
    (18 / 25 : ℝ) < Real.exp (-8 / 25 : ℝ) ∧ Real.exp (8 / 25 : ℝ) < 25 / 18 := by
  have he_lt : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have he8 : Real.exp (8 / 25 : ℝ) < 25 / 18 := by
    have hpow : Real.exp (8 / 25 : ℝ) ^ 25 = Real.exp 8 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he8_eq : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul]
      norm_num
    by_contra hge
    push Not at hge
    have h1 : (25 / 18 : ℝ) ^ 25 ≤ Real.exp (8 / 25 : ℝ) ^ 25 := by gcongr
    have h2 : Real.exp 1 ^ 8 < (271829 / 100000 : ℝ) ^ 8 := by gcongr
    have h3 : (271829 / 100000 : ℝ) ^ 8 < (25 / 18 : ℝ) ^ 25 := by norm_num
    linarith
  refine ⟨?_, he8⟩
  rw [show (-8 / 25 : ℝ) = -(8 / 25 : ℝ) by norm_num, Real.exp_neg,
    lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

/-- Rational lower and upper enclosures for $e^{-1/100}$ and $e^{1/100}$. -/
theorem exp_one_hundredth_bounds :
    (98 / 100 : ℝ) < Real.exp (-1 / 100 : ℝ) ∧ Real.exp (1 / 100 : ℝ) < 102 / 100 := by
  have h1 : Real.exp (1 / 100 : ℝ) < 102 / 100 := by
    have h := Real.add_one_lt_exp (x := (-1 / 100 : ℝ)) (by norm_num)
    have hneg : Real.exp (-1 / 100 : ℝ) = (Real.exp (1 / 100 : ℝ))⁻¹ := by
      rw [show (-1 / 100 : ℝ) = -(1 / 100 : ℝ) by norm_num, Real.exp_neg]
    rw [hneg] at h
    have hpos : 0 < Real.exp (1 / 100 : ℝ) := Real.exp_pos _
    have hinv : (99 / 100 : ℝ) < (Real.exp (1 / 100 : ℝ))⁻¹ := by linarith
    rw [lt_inv_comm₀ (by norm_num) hpos] at hinv
    linarith
  refine ⟨?_, h1⟩
  have h := Real.add_one_lt_exp (x := (-1 / 100 : ℝ)) (by norm_num)
  linarith

/-- Fourth-order Taylor remainder bound for
$e^\delta ((\delta - 2) e^\delta + \delta + 2) - \delta^3 / 6$ on $|\delta| \le r \le 8/25$. -/
theorem halley_RA_bound {δ r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 8 / 25)
    (hδ : δ ∈ Icc (-r) r) :
    |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6| ≤
      ((16 * r * Real.exp (2 * r) + (r + 6) * Real.exp r) / 24) * δ ^ 4 := by
  have hrew : ∀ t : ℝ, Real.exp t * ((t - 2) * Real.exp t + t + 2) - t ^ 3 / 6 =
      (t - 2) * Real.exp (2 * t) + (t + 2) * Real.exp t - t ^ 3 / 6 := by
    intro t
    have : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [two_mul, Real.exp_add]
    rw [this]
    ring
  rw [hrew δ]
  refine abs_le_twenty_fourth_mul_pow4_of_deriv4_le hr0
    (f := fun t ↦ (t - 2) * Real.exp (2 * t) + (t + 2) * Real.exp t - t ^ 3 / 6)
    (f' := fun t ↦ (2 * t - 3) * Real.exp (2 * t) + (t + 3) * Real.exp t - t ^ 2 / 2)
    (f'' := fun t ↦ (4 * t - 4) * Real.exp (2 * t) + (t + 4) * Real.exp t - t)
    (f''' := fun t ↦ (8 * t - 4) * Real.exp (2 * t) + (t + 5) * Real.exp t - 1)
    (f'''' := fun t ↦ 16 * t * Real.exp (2 * t) + (t + 6) * Real.exp t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ↦ by
      have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
      have h1 := ((hasDerivAt_id t).sub (hasDerivAt_const t (2 : ℝ))).mul he2
      have h2 := ((hasDerivAt_id t).add (hasDerivAt_const t (2 : ℝ))).mul (Real.hasDerivAt_exp t)
      have h3 := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by simp; ring))
    (fun t ↦ by
      have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
      have h1 := (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (3 : ℝ))).mul he2
      have h2 := ((hasDerivAt_id t).add (hasDerivAt_const t (3 : ℝ))).mul (Real.hasDerivAt_exp t)
      have h3 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by simp; ring))
    (fun t ↦ by
      have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
      have h1 := (((hasDerivAt_id t).const_mul 4).sub (hasDerivAt_const t (4 : ℝ))).mul he2
      have h2 := ((hasDerivAt_id t).add (hasDerivAt_const t (4 : ℝ))).mul (Real.hasDerivAt_exp t)
      exact ((h1.add h2).sub (hasDerivAt_id t)).congr_deriv (by simp; ring))
    (fun t ↦ by
      have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
      have h1 := (((hasDerivAt_id t).const_mul 8).sub (hasDerivAt_const t (4 : ℝ))).mul he2
      have h2 := ((hasDerivAt_id t).add (hasDerivAt_const t (5 : ℝ))).mul (Real.hasDerivAt_exp t)
      exact ((h1.add h2).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by simp; ring))
    (fun t ht ↦ ?_) δ hδ
  have htri : |16 * t * Real.exp (2 * t) + (t + 6) * Real.exp t| ≤
      16 * |t| * Real.exp (2 * t) + (t + 6) * Real.exp t := by
    calc _ ≤ |16 * t * Real.exp (2 * t)| + |(t + 6) * Real.exp t| := abs_add_le _ _
      _ = 16 * |t| * Real.exp (2 * t) + (t + 6) * Real.exp t := by
        rw [abs_mul (16 * t), abs_mul 16 t, abs_mul (t + 6),
          abs_of_pos (by norm_num : (0 : ℝ) < 16),
          abs_of_pos (Real.exp_pos (2 * t)), abs_of_pos (by linarith [ht.1] : 0 < t + 6),
          abs_of_pos (Real.exp_pos t)]
  have h1 : |t| ≤ r := abs_le.mpr ht
  have h2 : Real.exp (2 * t) ≤ Real.exp (2 * r) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have h3 : Real.exp t ≤ Real.exp r := Real.exp_le_exp.mpr ht.2
  have h4 : 16 * |t| * Real.exp (2 * t) ≤ 16 * r * Real.exp (2 * r) := by
    nlinarith [Real.exp_pos (2 * t), abs_nonneg t]
  have h5 : (t + 6) * Real.exp t ≤ (r + 6) * Real.exp r := by
    nlinarith [Real.exp_pos t, ht.1, ht.2]
  linarith

/-- Fourth-order Taylor remainder bound for
$((-\delta^2 + 2\delta - 2) e^\delta + 2) + \delta^3 / 3$ on $|\delta| \le r$. -/
theorem halley_RB_bound {δ r : ℝ} (hr0 : 0 ≤ r)
    (hδ : δ ∈ Icc (-r) r) :
    |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3| ≤
      ((r ^ 2 + 6 * r + 6) * Real.exp r / 24) * δ ^ 4 := by
  refine abs_le_twenty_fourth_mul_pow4_of_deriv4_le hr0
    (f := fun t ↦ (-t ^ 2 + 2 * t - 2) * Real.exp t + 2 + t ^ 3 / 3)
    (f' := fun t ↦ -t ^ 2 * Real.exp t + t ^ 2)
    (f'' := fun t ↦ (-t ^ 2 - 2 * t) * Real.exp t + 2 * t)
    (f''' := fun t ↦ (-t ^ 2 - 4 * t - 2) * Real.exp t + 2)
    (f'''' := fun t ↦ (-t ^ 2 - 6 * t - 6) * Real.exp t)
    (by simp) (by simp) (by simp) (by simp)
    (fun t ↦ by
      have h1 := (((hasDerivAt_pow 2 t).neg.add ((hasDerivAt_id t).const_mul 2)).sub
        (hasDerivAt_const t (2 : ℝ))).mul (Real.hasDerivAt_exp t)
      have h2 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      exact ((h1.add (hasDerivAt_const t (2 : ℝ))).add h2).congr_deriv (by simp; ring))
    (fun t ↦ by
      have h1 := ((hasDerivAt_pow 2 t).neg).mul (Real.hasDerivAt_exp t)
      exact (h1.add (hasDerivAt_pow 2 t)).congr_deriv (by simp; ring))
    (fun t ↦ by
      have h1 := (((hasDerivAt_pow 2 t).neg.sub ((hasDerivAt_id t).const_mul 2))).mul
        (Real.hasDerivAt_exp t)
      exact (h1.add ((hasDerivAt_id t).const_mul 2)).congr_deriv (by simp; ring))
    (fun t ↦ by
      have h1 := ((((hasDerivAt_pow 2 t).neg.sub ((hasDerivAt_id t).const_mul 4)).sub
        (hasDerivAt_const t (2 : ℝ)))).mul (Real.hasDerivAt_exp t)
      exact (h1.add (hasDerivAt_const t (2 : ℝ))).congr_deriv (by simp; ring))
    (fun t ht ↦ ?_) δ hδ
  rw [abs_mul, abs_of_pos (Real.exp_pos t)]
  have htabs : |t| ≤ r := abs_le.mpr ht
  have h1 : |-t ^ 2 - 6 * t - 6| ≤ r ^ 2 + 6 * r + 6 := by
    have heq : -t ^ 2 - 6 * t - 6 = -(t ^ 2 + 6 * t + 6) := by ring
    rw [heq, abs_neg]
    calc |t ^ 2 + 6 * t + 6| ≤ |t ^ 2 + 6 * t| + |(6 : ℝ)| := abs_add_le _ _
      _ ≤ |t ^ 2| + |6 * t| + 6 := by
        linarith [abs_add_le (t ^ 2) (6 * t), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      _ = |t| ^ 2 + 6 * |t| + 6 := by
        rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      _ ≤ r ^ 2 + 6 * r + 6 := by nlinarith [abs_nonneg t]
  have h2 : Real.exp t ≤ Real.exp r := Real.exp_le_exp.mpr ht.2
  exact mul_le_mul h1 h2 (Real.exp_pos t).le (by positivity)

/-! ### Single-step cubic error contraction theorems -/

/-- Unified parametric cubic error estimate: for any $r \in [0, 8/25]$, if $|y - g(x)| \le r$,
then $|\mathrm{halleyStepLogW}(x, y) - g(x)| \le C(r) |y - g(x)|^3$ with explicit constant
$C(r)$ built from the fourth-order Taylor remainders of $A$ and $B$. -/
private lemma abs_halleyStepLogW_sub_parametric {x y r d₀ : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 8 / 25) (hd₀ : 0 < d₀)
    (hden_lower : d₀ * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y)
    (hcoeff_u : ∀ u : ℝ, 0 < u → u ≤ 4 →
      |u * (u - 2)| / 6 ≤ (1 / 18 : ℝ) * (1 + u) ^ 2)
    (hy : |y - logLambertWExp x| ≤ r) :
    let CA : ℝ := (16 * r * Real.exp (2 * r) + (r + 6) * Real.exp r) / 24
    let CB : ℝ := (r ^ 2 + 6 * r + 6) * Real.exp r / 24
    let u : ℝ := Real.exp (logLambertWExp x)
    (u ≤ 4 → |halleyStepLogW x y - logLambertWExp x| ≤
      ((1 / 18 + max CA CB * r) / d₀) * |y - logLambertWExp x| ^ 3) ∧
    (4 < u → |halleyStepLogW x y - logLambertWExp x| ≤
      ((1 / 6 + max CA CB * r) / d₀) * |y - logLambertWExp x| ^ 3) := by
  intro CA CB u
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hδ_mem : δ ∈ Icc (-r) r := abs_le.mp hy
  have hden_pos : 0 < halleyDenomLogW x y :=
    lt_of_lt_of_le (by positivity) hden_lower
  have hRA := halley_RA_bound hr0 hr hδ_mem
  have hRB := halley_RB_bound hr0 hδ_mem
  set M : ℝ := max CA CB
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (by positivity)
  have hδ4 : δ ^ 4 ≤ r * |δ| ^ 3 := by
    have heq : δ ^ 4 = |δ| * |δ| ^ 3 := by
      calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
        _ = (|δ| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |δ| * |δ| ^ 3 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  have hRA' : |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6| ≤
      (M * r) * |δ| ^ 3 := by
    calc _ ≤ CA * δ ^ 4 := hRA
      _ ≤ M * (r * |δ| ^ 3) := mul_le_mul (le_max_left _ _) hδ4 (by positivity) hM_nonneg
      _ = (M * r) * |δ| ^ 3 := by ring
  have hRB' : |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3| ≤
      (M * r) * |δ| ^ 3 := by
    calc _ ≤ CB * δ ^ 4 := hRB
      _ ≤ M * (r * |δ| ^ 3) := mul_le_mul (le_max_right _ _) hδ4 (by positivity) hM_nonneg
      _ = (M * r) * |δ| ^ 3 := by ring
  have hsplit : u * (u * Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) +
        ((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2)) =
      (u * (u - 2) / 6) * δ ^ 3 +
        (u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
        u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)) := by
    ring
  have hrem_tri :
      |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
        u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| ≤
      (M * r) * (1 + u) ^ 2 * |δ| ^ 3 := by
    have hpoly : u ^ 2 + u ≤ (1 + u) ^ 2 := by nlinarith
    have hmr : 0 ≤ M * r := mul_nonneg hM_nonneg hr0
    calc _ ≤ |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6)| +
            |u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| := abs_add_le _ _
      _ = u ^ 2 * |Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6| +
            u * |((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3| := by
        rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hu_pos), abs_of_pos hu_pos]
      _ ≤ u ^ 2 * ((M * r) * |δ| ^ 3) + u * ((M * r) * |δ| ^ 3) := by
        gcongr
      _ = (M * r) * (u ^ 2 + u) * |δ| ^ 3 := by ring
      _ ≤ (M * r) * (1 + u) ^ 2 * |δ| ^ 3 := by gcongr
  refine ⟨fun hu4 ↦ ?_, fun hu4 ↦ ?_⟩
  · rw [halleyStepLogW_sub_logLambertWExp_eq hden_pos.ne', abs_div, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos, hsplit]
    have hmain : |(u * (u - 2) / 6) * δ ^ 3| ≤ (1 / 18 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by
      rw [abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact mul_le_mul_of_nonneg_right (hcoeff_u u hu_pos hu4) (by positivity)
    have htot :
        |(u * (u - 2) / 6) * δ ^ 3 +
          (u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
          u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3))| ≤
        (1 / 18 + M * r) * (1 + u) ^ 2 * |δ| ^ 3 := by
      calc _ ≤ |(u * (u - 2) / 6) * δ ^ 3| +
                |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
                u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| := abs_add_le _ _
        _ ≤ (1 / 18 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 + (M * r) * (1 + u) ^ 2 * |δ| ^ 3 :=
          add_le_add hmain hrem_tri
        _ = (1 / 18 + M * r) * (1 + u) ^ 2 * |δ| ^ 3 := by ring
    calc _ ≤ (1 / 18 + M * r) * (1 + u) ^ 2 * |δ| ^ 3 := htot
      _ = ((1 / 18 + M * r) / d₀) * |δ| ^ 3 * (d₀ * (1 + u) ^ 2) := by
        field_simp [hd₀.ne']
      _ ≤ ((1 / 18 + M * r) / d₀) * |δ| ^ 3 * halleyDenomLogW x y :=
        mul_le_mul_of_nonneg_left hden_lower (by positivity)
  · rw [halleyStepLogW_sub_logLambertWExp_eq hden_pos.ne', abs_div, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos, hsplit]
    have hmain : |(u * (u - 2) / 6) * δ ^ 3| ≤ (1 / 6 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 := by
      rw [abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hquad : |u * (u - 2)| ≤ (1 + u) ^ 2 := by
        rw [abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
      have hdiv : |u * (u - 2)| / 6 ≤ (1 / 6 : ℝ) * (1 + u) ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have htot :
        |(u * (u - 2) / 6) * δ ^ 3 +
          (u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
          u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3))| ≤
        (1 / 6 + M * r) * (1 + u) ^ 2 * |δ| ^ 3 := by
      calc _ ≤ |(u * (u - 2) / 6) * δ ^ 3| +
                |u ^ 2 * (Real.exp δ * ((δ - 2) * Real.exp δ + δ + 2) - δ ^ 3 / 6) +
                u * (((-δ ^ 2 + 2 * δ - 2) * Real.exp δ + 2) + δ ^ 3 / 3)| := abs_add_le _ _
        _ ≤ (1 / 6 : ℝ) * (1 + u) ^ 2 * |δ| ^ 3 + (M * r) * (1 + u) ^ 2 * |δ| ^ 3 :=
          add_le_add hmain hrem_tri
        _ = (1 / 6 + M * r) * (1 + u) ^ 2 * |δ| ^ 3 := by ring
    calc _ ≤ (1 / 6 + M * r) * (1 + u) ^ 2 * |δ| ^ 3 := htot
      _ = ((1 / 6 + M * r) / d₀) * |δ| ^ 3 * (d₀ * (1 + u) ^ 2) := by
        field_simp [hd₀.ne']
      _ ≤ ((1 / 6 + M * r) / d₀) * |δ| ^ 3 * halleyDenomLogW x y :=
        mul_le_mul_of_nonneg_left hden_lower (by positivity)

private lemma quad_coeff_le_one_eighteenth {u : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 4) :
    |u * (u - 2)| / 6 ≤ (1 / 18 : ℝ) * (1 + u) ^ 2 := by
  have habs : |u * (u - 2)| ≤ (1 / 3 : ℝ) * (1 + u) ^ 2 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (2 * u - 1)]
    · nlinarith
  linarith

private lemma halleyDenomLogW_ge_six_fifths {x y : ℝ}
    (hy : |y - logLambertWExp x| ≤ 8 / 25) :
    (6 / 5 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hδ_mem : δ ∈ Icc (-8 / 25 : ℝ) (8 / 25) := by
    have := abs_le.mp hy
    exact ⟨by linarith, this.2⟩
  obtain ⟨hexp_lo, _⟩ := exp_eight_twenty_fifths_bounds
  have hexpδ_lo : (18 / 25 : ℝ) ≤ Real.exp δ :=
    hexp_lo.le.trans (Real.exp_le_exp.mpr hδ_mem.1)
  have hx_eq : x = yStar + u := (logLambertWExp_add_exp x).symm
  have hexp_y : Real.exp y = u * Real.exp δ := by
    have : y = yStar + δ := by ring
    rw [this, Real.exp_add]
  have hden_eq : halleyDenomLogW x y =
      2 + (4 - δ) * (u * Real.exp δ) + u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    rw [halleyDenomLogW_def, hx_eq, hexp_y]
    dsimp [δ]
    ring
  rw [hden_eq]
  have hprod1 : (92 / 25 : ℝ) * (18 / 25) ≤ (4 - δ) * Real.exp δ :=
    mul_le_mul (by linarith [hδ_mem.2]) hexpδ_lo (by norm_num) (by linarith [hδ_mem.2])
  have h1 : (92 / 25 : ℝ) * (18 / 25) * u ≤ (4 - δ) * (u * Real.exp δ) := by
    calc (92 / 25 : ℝ) * (18 / 25) * u ≤ ((4 - δ) * Real.exp δ) * u :=
          mul_le_mul_of_nonneg_right hprod1 hu_pos.le
      _ = (4 - δ) * (u * Real.exp δ) := by ring
  have hsq_le : (18 / 25 : ℝ) ^ 2 ≤ Real.exp δ ^ 2 := by nlinarith
  have h2 : ((18 / 25 : ℝ) ^ 2 + 18 / 25) * u ^ 2 ≤
      u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    calc ((18 / 25 : ℝ) ^ 2 + 18 / 25) * u ^ 2
        ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
  nlinarith

private lemma halleyDenomLogW_ge_nine_fifths {x y : ℝ}
    (hy : |y - logLambertWExp x| ≤ 1 / 50) :
    (9 / 5 : ℝ) * (1 + Real.exp (logLambertWExp x)) ^ 2 ≤ halleyDenomLogW x y := by
  set yStar : ℝ := logLambertWExp x
  set δ : ℝ := y - yStar
  set u : ℝ := Real.exp yStar
  have hu_pos : 0 < u := Real.exp_pos yStar
  have hδ_mem : δ ∈ Icc (-1 / 50 : ℝ) (1 / 50) := by
    have := abs_le.mp hy
    exact ⟨by linarith, this.2⟩
  obtain ⟨hexp_lo, _⟩ := exp_one_hundredth_bounds
  have hexpδ_lo : (96 / 100 : ℝ) ≤ Real.exp δ := by
    have hpow : (98 / 100 : ℝ) ^ 2 ≤ Real.exp (-1 / 50 : ℝ) := by
      rw [show (-1 / 50 : ℝ) = (-1 / 100 : ℝ) + (-1 / 100 : ℝ) by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-1 / 100 : ℝ)]
    have htrans := hpow.trans (Real.exp_le_exp.mpr hδ_mem.1)
    linarith
  have hx_eq : x = yStar + u := (logLambertWExp_add_exp x).symm
  have hexp_y : Real.exp y = u * Real.exp δ := by
    have : y = yStar + δ := by ring
    rw [this, Real.exp_add]
  have hden_eq : halleyDenomLogW x y =
      2 + (4 - δ) * (u * Real.exp δ) + u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    rw [halleyDenomLogW_def, hx_eq, hexp_y]
    dsimp [δ]
    ring
  rw [hden_eq]
  have hprod1 : (199 / 50 : ℝ) * (96 / 100) ≤ (4 - δ) * Real.exp δ :=
    mul_le_mul (by linarith [hδ_mem.2]) hexpδ_lo (by norm_num) (by linarith [hδ_mem.2])
  have h1 : (199 / 50 : ℝ) * (96 / 100) * u ≤ (4 - δ) * (u * Real.exp δ) := by
    calc (199 / 50 : ℝ) * (96 / 100) * u ≤ ((4 - δ) * Real.exp δ) * u :=
          mul_le_mul_of_nonneg_right hprod1 hu_pos.le
      _ = (4 - δ) * (u * Real.exp δ) := by ring
  have hsq_le : (96 / 100 : ℝ) ^ 2 ≤ Real.exp δ ^ 2 := by nlinarith
  have h2 : ((96 / 100 : ℝ) ^ 2 + 96 / 100) * u ^ 2 ≤
      u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by
    calc ((96 / 100 : ℝ) ^ 2 + 96 / 100) * u ^ 2
        ≤ (Real.exp δ ^ 2 + Real.exp δ) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 2 * Real.exp δ ^ 2 + u ^ 2 * Real.exp δ := by ring
  nlinarith

/-- Global single-step cubic contraction: whenever $|y - g(x)| \le \frac{8}{25}$, one Halley step
satisfies $|\mathrm{halleyStepLogW}(x, y) - g(x)| \le \frac{2}{5} |y - g(x)|^3$. -/
theorem abs_halleyStepLogW_sub_le_two_fifths_cube {x y : ℝ}
    (hy : |y - logLambertWExp x| ≤ 8 / 25) :
    |halleyStepLogW x y - logLambertWExp x| ≤ (2 / 5) * |y - logLambertWExp x| ^ 3 := by
  have hpar := abs_halleyStepLogW_sub_parametric (by norm_num) le_rfl (by norm_num)
    (halleyDenomLogW_ge_six_fifths hy) (fun _ hu0 hu4 ↦ quad_coeff_le_one_eighteenth hu0 hu4) hy
  obtain ⟨_, hexp_hi⟩ := exp_eight_twenty_fifths_bounds
  have hexp2 : Real.exp (2 * (8 / 25 : ℝ)) ≤ (25 / 18) ^ 2 := by
    rw [two_mul, Real.exp_add]
    nlinarith [Real.exp_pos (8 / 25 : ℝ)]
  have hCA : (16 * (8 / 25 : ℝ) * Real.exp (2 * (8 / 25)) +
      ((8 / 25) + 6) * Real.exp (8 / 25)) / 24 ≤ 4 / 5 := by linarith
  have hCB : ((8 / 25 : ℝ) ^ 2 + 6 * (8 / 25) + 6) * Real.exp (8 / 25) / 24 ≤ 4 / 5 := by
    linarith
  have hmax : max ((16 * (8 / 25 : ℝ) * Real.exp (2 * (8 / 25)) +
      ((8 / 25) + 6) * Real.exp (8 / 25)) / 24)
      (((8 / 25 : ℝ) ^ 2 + 6 * (8 / 25) + 6) * Real.exp (8 / 25) / 24) ≤ 4 / 5 :=
    max_le hCA hCB
  rcases le_or_gt (Real.exp (logLambertWExp x)) 4 with hu4 | hu4
  · refine (hpar.1 hu4).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  · refine (hpar.2 hu4).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

/-- Refined local single-step cubic contraction for $e^{g(x)} \le 4$: whenever
$|y - g(x)| \le \frac{1}{50}$ and $e^{g(x)} \le 4$, one Halley step satisfies
$|\mathrm{halleyStepLogW}(x, y) - g(x)| \le \frac{1}{25} |y - g(x)|^3$. -/
theorem abs_halleyStepLogW_sub_le_twenty_fifth_cube {x y : ℝ}
    (hu4 : Real.exp (logLambertWExp x) ≤ 4) (hy : |y - logLambertWExp x| ≤ 1 / 50) :
    |halleyStepLogW x y - logLambertWExp x| ≤ (1 / 25) * |y - logLambertWExp x| ^ 3 := by
  have hpar := abs_halleyStepLogW_sub_parametric (by norm_num) (by norm_num) (by norm_num)
    (halleyDenomLogW_ge_nine_fifths hy) (fun _ hu0 hu4' ↦ quad_coeff_le_one_eighteenth hu0 hu4') hy
  obtain ⟨_, hexp_hi⟩ := exp_one_hundredth_bounds
  have hexp1 : Real.exp (1 / 50 : ℝ) ≤ (102 / 100) ^ 2 := by
    rw [show (1 / 50 : ℝ) = (1 / 100 : ℝ) + (1 / 100 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 100 : ℝ)]
  have hexp2 : Real.exp (2 * (1 / 50 : ℝ)) ≤ (102 / 100) ^ 4 := by
    rw [two_mul, Real.exp_add]
    have : ((102 / 100 : ℝ) ^ 2) ^ 2 = (102 / 100 : ℝ) ^ 4 := by ring
    nlinarith [Real.exp_pos (1 / 50 : ℝ)]
  have hCA : (16 * (1 / 50 : ℝ) * Real.exp (2 * (1 / 50)) +
      ((1 / 50) + 6) * Real.exp (1 / 50)) / 24 ≤ 3 / 10 := by linarith
  have hCB : ((1 / 50 : ℝ) ^ 2 + 6 * (1 / 50) + 6) * Real.exp (1 / 50) / 24 ≤ 3 / 10 := by
    linarith
  have hmax : max ((16 * (1 / 50 : ℝ) * Real.exp (2 * (1 / 50)) +
      ((1 / 50) + 6) * Real.exp (1 / 50)) / 24)
      (((1 / 50 : ℝ) ^ 2 + 6 * (1 / 50) + 6) * Real.exp (1 / 50) / 24) ≤ 3 / 10 :=
    max_le hCA hCB
  refine (hpar.1 hu4).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith

/-- Refined local single-step cubic contraction for all $x \in \mathbb{R}$: whenever
$|y - g(x)| \le \frac{1}{50}$, one Halley step satisfies
$|\mathrm{halleyStepLogW}(x, y) - g(x)| \le \frac{1}{10} |y - g(x)|^3$. -/
theorem abs_halleyStepLogW_sub_le_tenth_cube {x y : ℝ}
    (hy : |y - logLambertWExp x| ≤ 1 / 50) :
    |halleyStepLogW x y - logLambertWExp x| ≤ (1 / 10) * |y - logLambertWExp x| ^ 3 := by
  have hpar := abs_halleyStepLogW_sub_parametric (by norm_num) (by norm_num) (by norm_num)
    (halleyDenomLogW_ge_nine_fifths hy) (fun _ hu0 hu4' ↦ quad_coeff_le_one_eighteenth hu0 hu4') hy
  obtain ⟨_, hexp_hi⟩ := exp_one_hundredth_bounds
  have hexp1 : Real.exp (1 / 50 : ℝ) ≤ (102 / 100) ^ 2 := by
    rw [show (1 / 50 : ℝ) = (1 / 100 : ℝ) + (1 / 100 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 100 : ℝ)]
  have hexp2 : Real.exp (2 * (1 / 50 : ℝ)) ≤ (102 / 100) ^ 4 := by
    rw [two_mul, Real.exp_add]
    have : ((102 / 100 : ℝ) ^ 2) ^ 2 = (102 / 100 : ℝ) ^ 4 := by ring
    nlinarith [Real.exp_pos (1 / 50 : ℝ)]
  have hCA : (16 * (1 / 50 : ℝ) * Real.exp (2 * (1 / 50)) +
      ((1 / 50) + 6) * Real.exp (1 / 50)) / 24 ≤ 3 / 10 := by linarith
  have hCB : ((1 / 50 : ℝ) ^ 2 + 6 * (1 / 50) + 6) * Real.exp (1 / 50) / 24 ≤ 3 / 10 := by
    linarith
  have hmax : max ((16 * (1 / 50 : ℝ) * Real.exp (2 * (1 / 50)) +
      ((1 / 50) + 6) * Real.exp (1 / 50)) / 24)
      (((1 / 50 : ℝ) ^ 2 + 6 * (1 / 50) + 6) * Real.exp (1 / 50) / 24) ≤ 3 / 10 :=
    max_le hCA hCB
  rcases le_or_gt (Real.exp (logLambertWExp x)) 4 with hu4 | hu4
  · refine (hpar.1 hu4).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  · refine (hpar.2 hu4).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

/-! ### Global cubic convergence and quantitative error bounds -/

/-- Every Halley iterate stays within $\frac{8}{25}$ of $g(x)$ and satisfies the single-step
cubic contraction $|y_{n+1}(x) - g(x)| \le \frac{2}{5} |y_n(x) - g(x)|^3$. -/
theorem abs_halleyIter_sub_le_succ (x : ℝ) (n : ℕ) :
    |halleyIter x n - logLambertWExp x| ≤ 8 / 25 ∧
      |halleyIter x (n + 1) - logLambertWExp x| ≤
        (2 / 5) * |halleyIter x n - logLambertWExp x| ^ 3 := by
  induction n with
  | zero =>
    have h0 := abs_initialEstimate_sub_logLambertWExp_le x
    exact ⟨h0, abs_halleyStepLogW_sub_le_two_fifths_cube h0⟩
  | succ k ih =>
    obtain ⟨hk_le, _⟩ := ih
    have hk1_le : |halleyIter x (k + 1) - logLambertWExp x| ≤ 8 / 25 := by
      have hcube : |halleyIter x k - logLambertWExp x| ^ 3 ≤ (8 / 25 : ℝ) ^ 3 := by
        gcongr
      linarith
    exact ⟨hk1_le, abs_halleyStepLogW_sub_le_two_fifths_cube hk1_le⟩

/-- Explicit super-exponential (cubic) error bound for all $n \ge 1$ and all $x \in \mathbb{R}$:
$|y_n(x) - g(x)| \le \left(\frac{1}{60}\right)^{3^{n - 1}}$. -/
theorem abs_halleyIter_sub_le_pow (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |halleyIter x n - logLambertWExp x| ≤ (1 / 60 : ℝ) ^ (3 ^ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 k, Nat.add_sub_cancel]
  induction k with
  | zero =>
    have h0 := abs_initialEstimate_sub_logLambertWExp_le x
    have h1 := (abs_halleyIter_sub_le_succ x 0).2
    rw [halleyIter_zero] at h1
    have hcube : |initialEstimate x - logLambertWExp x| ^ 3 ≤ (8 / 25 : ℝ) ^ 3 := by
      gcongr
    simp only [pow_zero, pow_one]
    linarith
  | succ m ih =>
    have hstep := (abs_halleyIter_sub_le_succ x (m + 1)).2
    have hih := ih (Nat.le_add_right 1 m)
    have hcube : |halleyIter x (m + 1) - logLambertWExp x| ^ 3 ≤
        ((1 / 60 : ℝ) ^ (3 ^ m)) ^ 3 := by
      gcongr
    have hpow : ((1 / 60 : ℝ) ^ (3 ^ m)) ^ 3 = (1 / 60 : ℝ) ^ (3 ^ (m + 1)) := by
      rw [← pow_mul, pow_succ]
    have hcoeff : (2 / 5 : ℝ) * (1 / 60 : ℝ) ^ (3 ^ (m + 1)) ≤
        (1 / 60 : ℝ) ^ (3 ^ (m + 1)) := by
      have : 0 ≤ (1 / 60 : ℝ) ^ (3 ^ (m + 1)) := by positivity
      linarith
    linarith

/-- Unconditional global convergence: for every $x \in \mathbb{R}$, the Halley iteration sequence
$y_n(x)$ converges to $g(x) = \log(W_0(e^x))$ as $n \to \infty$. -/
theorem tendsto_halleyIter_logLambertWExp (x : ℝ) :
    Tendsto (halleyIter x) atTop (𝓝 (logLambertWExp x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 60 : ℝ) < 1)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 N) hn
  have hsub : N ≤ n - 1 := Nat.le_sub_of_add_le hn
  rw [Real.dist_eq]
  have h1 := abs_halleyIter_sub_le_pow x hn1
  have h2 : (1 / 60 : ℝ) ^ (3 ^ (n - 1)) ≤ (1 / 60 : ℝ) ^ N := by
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    exact le_trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3)))
      (Nat.pow_le_pow_right (by norm_num) hsub)
  exact (h1.trans h2).trans_lt hN

/-- Kuki's convergence non-test: for any prescribed accuracy tolerance $\varepsilon > 0$, there
exists a deterministic iteration count $N \in \mathbb{N}$ independent of $x$ such that performing
exactly $N$ Halley iterations guarantees $|y_N(x) - g(x)| < \varepsilon$ for every
$x \in \mathbb{R}$, without evaluating a convergence test. -/
theorem kuki_fixed_iteration_non_test {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, |halleyIter x N - logLambertWExp x| < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 60 : ℝ) < 1)
  refine ⟨N + 1, fun x ↦ ?_⟩
  have h1 := abs_halleyIter_sub_le_pow x (Nat.le_add_left 1 N)
  simp only [Nat.add_sub_cancel] at h1
  have h2 : (1 / 60 : ℝ) ^ (3 ^ N) ≤ (1 / 60 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3)))
  exact (h1.trans h2).trans_lt hN

end Papers.arxiv_1504_01964
