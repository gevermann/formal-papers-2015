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

public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.UnivalentFunctions.Nunokawa
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Preliminaries on Janowski Classes, Generalized Bessel Functions, and Differential Subordination

This module formalizes the preliminary definitions and lemmas from the introductory section of
Saiful R. Mondal and Al Dhuain Mohammed, *Inclusion of generalized Bessel functions in the
Janowski class* (`arXiv:1506.03138v1`), under standard Lean axioms.

## Main declarations

- **Janowski Möbius kernel and Janowski Carathéodory class** ($\mathcal{P}[A, B]$):
  `janowskiMoebius`, `differentiableOn_janowskiMoebius`, `injOn_janowskiMoebius`,
  `isNormalizedCaratheodory_janowskiMoebius`, `IsJanowskiCaratheodory`,
  `IsJanowskiCaratheodory.isNormalizedCaratheodory`,
  `IsJanowskiCaratheodory.one_add_mul_ne_one_add`, `isJanowskiCaratheodory_of_re_cayley_pos`,
  `isJanowskiCaratheodory_iff_cayley`, `re_gt_of_isJanowskiCaratheodory_neg_one`,
  `isJanowskiCaratheodory_one_sub_two_mul_neg_one_iff`.
- **Janowski starlike class** ($\mathcal{S}^*[A, B]$) **and close-to-convexity of order** $\beta$:
  `IsJanowskiStarlike`, `isJanowskiStarlike_iff`, `isJanowskiStarlike_of_mul_deriv_div`,
  `isJanowskiStarlike_one_sub_two_mul_neg_one_iff`, `isJanowskiStarlike_one_sub_zero_iff`,
  `isJanowskiStarlike_one_sub_zero_iff_mul_deriv_div`,
  `isJanowskiStarlike_one_sub_zero_iff_punctured`, `isJanowskiStarlike_symm_iff`,
  `isJanowskiStarlike_symm_iff_mul_deriv_div`, `IsCloseToConvexOfOrderWith`,
  `IsCloseToConvexOfOrder`, `isCloseToConvexOfOrderWith_id_iff`, `isCloseToConvexOfOrder_zero_iff`.
- **Generalized Bessel function** $u_{p,b,c}(z)$:
  `besselKappa`, `generalizedBesselU`, `hasSum_generalizedBesselU`, `generalizedBesselU_zero`,
  `four_mul_besselKappa_mul_deriv_generalizedBesselU`, `generalizedBesselU_divided_ode`,
  `generalizedBesselU_ode`, `generalizedBesselU_divided_third_order_ode`,
  `generalizedBesselU_third_order_ode`, `isNormalizedAnalytic_neg_four_mul_div_mul_sub_one`,
  `isNormalizedAnalytic_id_mul_generalizedBesselU`, `logDerivNormalized_id_mul_generalizedBesselU`,
  `mul_deriv_div_id_mul_generalizedBesselU`, `hasSum_generalizedBesselU_ofReal_re`.
- **Second-order Jack lemma and Miller–Mocanu differential subordination lemmas**:
  `jacks_lemma_second_order`, `exists_imaginary_point_of_re_le_zero`, `miller_mocanu_first_order`,
  `miller_mocanu_second_order`.

## Source correspondence

In `2015-saad-1.tex` (`arXiv:1506.03138v1`):
- Section 1, lines 36–53: Janowski classes $\mathcal{P}[A, B]$ and $\mathcal{S}^*[A, B]$, their
  explicit specializations, and close-to-convexity of order $\beta$.
- Section 1, lines 54–67 (Eqs. (1)–(3)) and Section 3, lines 534 and 617–620: generalized Bessel
  function $u_{p,b,c}$, series, differential equations, recurrence, and logarithmic-derivative
  identities.
- Section 1, lines 72–85 (Lemma 1.1): first- and second-order Miller–Mocanu differential
  subordination lemmas.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_1506_03138

/-! ### Part 1: Janowski Carathéodory, Janowski Starlike, and Close-to-Convex Classes -/

section JanowskiCaratheodory

/-- The Janowski Möbius transformation $z \mapsto (1 + A z) / (1 + B z)$. -/
noncomputable def janowskiMoebius (A B z : ℂ) : ℂ := (1 + A * z) / (1 + B * z)

/-- Definitional formula for `janowskiMoebius` as a function `ℂ → ℂ`. -/
theorem janowskiMoebius_def (A B : ℂ) :
    janowskiMoebius A B = fun z ↦ (1 + A * z) / (1 + B * z) := by ext z; rw [janowskiMoebius]

/-- Pointwise evaluation formula for `janowskiMoebius`. -/
@[simp, grind =] theorem janowskiMoebius_apply (A B z : ℂ) :
    janowskiMoebius A B z = (1 + A * z) / (1 + B * z) := by rw [janowskiMoebius]

/-- `janowskiMoebius A B` sends `0` to `1`. -/
theorem janowskiMoebius_zero (A B : ℂ) : janowskiMoebius A B 0 = 1 := by
  simp [janowskiMoebius]

/-- For `‖B‖ ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`, `1 + B * z ≠ 0`. -/
theorem one_add_mul_ne_zero_of_mem_ball {B z : ℂ} (hB : ‖B‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + B * z ≠ 0 := by
  have hlt : ‖-(B * z)‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hB).trans_lt (mem_ball_zero_iff.mp hz)
  simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

/-- For `‖B‖ ≤ 1`, `janowskiMoebius A B` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_janowskiMoebius (A : ℂ) {B : ℂ} (hB : ‖B‖ ≤ 1) :
    DifferentiableOn ℂ (janowskiMoebius A B) (Metric.ball 0 1) := by
  rw [janowskiMoebius_def]
  exact ((differentiableOn_const 1).add ((differentiableOn_const A).mul differentiableOn_id)).div
    ((differentiableOn_const 1).add ((differentiableOn_const B).mul differentiableOn_id))
    fun _ hz ↦ one_add_mul_ne_zero_of_mem_ball hB hz

/-- For `‖B‖ ≤ 1` and `A ≠ B`, `janowskiMoebius A B` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_janowskiMoebius {A B : ℂ} (hB : ‖B‖ ≤ 1) (hAB : A ≠ B) :
    Set.InjOn (janowskiMoebius A B) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [janowskiMoebius_apply, janowskiMoebius_apply,
    div_eq_div_iff (one_add_mul_ne_zero_of_mem_ball hB hz₁)
      (one_add_mul_ne_zero_of_mem_ball hB hz₂)] at heq
  have hmul : (A - B) * (z₁ - z₂) = 0 := by linear_combination heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hAB))

/-- For real parameters `-1 ≤ B`, `B < A`, and `A ≤ 1`, `janowskiMoebius A B` belongs to the
normalized Carathéodory class `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_janowskiMoebius {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) : Complex.IsNormalizedCaratheodory (janowskiMoebius A B) := by
  have hBnorm : ‖(B : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hB, by linarith⟩
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨differentiableOn_janowskiMoebius A hBnorm, fun z hz ↦ ?_⟩, janowskiMoebius_zero A B⟩
  have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hxr_lo, hxr_hi⟩ := abs_le.mp (Complex.abs_re_le_norm z)
  have hr_sq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hnum_eq : (1 + (A : ℂ) * z).re * (1 + (B : ℂ) * z).re +
      (1 + (A : ℂ) * z).im * (1 + (B : ℂ) * z).im = 1 + (A + B) * z.re + A * B * ‖z‖ ^ 2 := by
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
    linear_combination A * B * hr_sq
  rw [janowskiMoebius_apply, Complex.div_re, ← add_div, hnum_eq]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  have h_end_pos : 0 < (1 + A * ‖z‖) * (1 + B * ‖z‖) :=
    mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z])
  have h_end_neg : 0 < (1 - A * ‖z‖) * (1 - B * ‖z‖) :=
    mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z])
  by_cases hAB_sum : 0 ≤ A + B
  · nlinarith [mul_le_mul_of_nonneg_left hxr_lo hAB_sum]
  · push Not at hAB_sum; nlinarith [mul_le_mul_of_nonpos_left hxr_hi hAB_sum.le]

/-- The Janowski Carathéodory class $\mathcal{P}[A, B]$ on `Metric.ball (0 : ℂ) 1`: functions `p`
holomorphic on `Metric.ball 0 1` with `p 0 = 1` that are subordinate to `janowskiMoebius A B`. -/
def IsJanowskiCaratheodory (A B : ℝ) (p : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧ Complex.IsSubordinate p (janowskiMoebius A B)

/-- Definitional formula for `IsJanowskiCaratheodory`. -/
theorem isJanowskiCaratheodory_def {A B : ℝ} {p : ℂ → ℂ} :
    IsJanowskiCaratheodory A B p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      Complex.IsSubordinate p (janowskiMoebius A B) := by rw [IsJanowskiCaratheodory]

/-- Definitional characterization of `IsJanowskiCaratheodory`. -/
@[simp, grind =] theorem isJanowskiCaratheodory_iff {A B : ℝ} {p : ℂ → ℂ} :
    IsJanowskiCaratheodory A B p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      Complex.IsSubordinate p (janowskiMoebius A B) := by rw [IsJanowskiCaratheodory]

/-- Every function in `IsJanowskiCaratheodory A B` is complex differentiable on `Metric.ball 0 1`.
-/
theorem IsJanowskiCaratheodory.differentiableOn {A B : ℝ} {p : ℂ → ℂ}
    (hp : IsJanowskiCaratheodory A B p) : DifferentiableOn ℂ p (Metric.ball 0 1) := hp.1

/-- Every function in `IsJanowskiCaratheodory A B` sends `0` to `1`. -/
theorem IsJanowskiCaratheodory.map_zero {A B : ℝ} {p : ℂ → ℂ}
    (hp : IsJanowskiCaratheodory A B p) : p 0 = 1 := hp.2.1

/-- Every function in `IsJanowskiCaratheodory A B` is subordinate to `janowskiMoebius A B`. -/
theorem IsJanowskiCaratheodory.isSubordinate {A B : ℝ} {p : ℂ → ℂ}
    (hp : IsJanowskiCaratheodory A B p) : Complex.IsSubordinate p (janowskiMoebius A B) := hp.2.2

/-- Membership in `IsJanowskiCaratheodory A B` is preserved by agreement on `Metric.ball 0 1`. -/
theorem IsJanowskiCaratheodory.congr {A B : ℝ} {p₁ p₂ : ℂ → ℂ}
    (hp : IsJanowskiCaratheodory A B p₁) (heq : Set.EqOn p₁ p₂ (Metric.ball 0 1)) :
    IsJanowskiCaratheodory A B p₂ :=
  ⟨hp.differentiableOn.congr heq.symm, (heq (mem_ball_self one_pos)).symm.trans hp.map_zero,
    hp.isSubordinate.congr_left heq⟩

/-- When `-1 ≤ B < A ≤ 1`, every `p ∈ IsJanowskiCaratheodory A B` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem IsJanowskiCaratheodory.isNormalizedCaratheodory {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) {p : ℂ → ℂ} (hp : IsJanowskiCaratheodory A B p) :
    Complex.IsNormalizedCaratheodory p := by
  have hM := isNormalizedCaratheodory_janowskiMoebius hB hBA hA
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hp.isSubordinate
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨hp.differentiableOn, fun z hz ↦ ?_⟩, hp.map_zero⟩
  rw [heq hz, Function.comp_apply]; exact (hM.re_pos (hω.mapsTo hz)).le

/-- When `-1 ≤ B < A ≤ 1`, every `p ∈ IsJanowskiCaratheodory A B` avoids the boundary value
`(1 + B) * p z = 1 + A` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsJanowskiCaratheodory.one_add_mul_ne_one_add {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) {p : ℂ → ℂ} (hp : IsJanowskiCaratheodory A B p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (1 + (B : ℂ)) * p z ≠ 1 + (A : ℂ) := by
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hp.isSubordinate
  have hBnorm : ‖(B : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hB, by linarith⟩
  have hωz : ω z ∈ Metric.ball (0 : ℂ) 1 := hω.mapsTo hz
  have hden : 1 + (B : ℂ) * ω z ≠ 0 := one_add_mul_ne_zero_of_mem_ball hBnorm hωz
  intro hcontra
  rw [heq hz, Function.comp_apply, janowskiMoebius_apply, mul_div_assoc',
    div_eq_iff hden] at hcontra
  have hfac : ((A : ℂ) - (B : ℂ)) * (ω z - 1) = 0 := by linear_combination hcontra
  have hAB : (A : ℂ) - (B : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hBA.ne')
  have hω1 : ω z = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hAB)
  have hlt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp hωz
  rw [hω1, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Sufficient Cayley criterion for `IsJanowskiCaratheodory A B`: if `A ≠ B`, `p` is holomorphic on
`Metric.ball 0 1` with `p 0 = 1`, `(1 + A) - (1 + B) * p z ≠ 0` on `Metric.ball 0 1`, and the
Cayley transform `-(((1 - A) - (1 - B) * p z) / ((1 + A) - (1 + B) * p z))` has strictly positive
real part on `Metric.ball 0 1`, then `IsJanowskiCaratheodory A B p`. -/
theorem isJanowskiCaratheodory_of_re_cayley_pos {A B : ℝ} (hAB_ne : A ≠ B)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + (A : ℂ)) - (1 + (B : ℂ)) * p z ≠ 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (-(((1 - (A : ℂ)) - (1 - (B : ℂ)) * p z) /
        ((1 + (A : ℂ)) - (1 + (B : ℂ)) * p z))).re) :
    IsJanowskiCaratheodory A B p := by
  let q : ℂ → ℂ := fun z ↦
    -(((1 - (A : ℂ)) - (1 - (B : ℂ)) * p z) / ((1 + (A : ℂ)) - (1 + (B : ℂ)) * p z))
  have hAB : (A : ℂ) - (B : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hAB_ne)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (((differentiableOn_const _).sub ((differentiableOn_const _).mul hp)).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul hp)) hden).neg
  have hq0 : q 0 = 1 := by
    dsimp only [q]; rw [hp0, mul_one, mul_one, ← neg_div]
    rw [show (1 + (A : ℂ)) - (1 + (B : ℂ)) = (A : ℂ) - (B : ℂ) by ring,
      show -((1 - (A : ℂ)) - (1 - (B : ℂ))) = (A : ℂ) - (B : ℂ) by ring, div_self hAB]
  have hq_car : Complex.IsNormalizedCaratheodory q :=
    Complex.isNormalizedCaratheodory_iff.mpr
      ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hq_diff, fun z hz ↦ (hre z hz).le⟩, hq0⟩
  obtain ⟨hω_diff, hω0, hω_norm, hq_eq⟩ := hq_car.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := Complex.cayleySchwarzMap q
  have hω_schwarz : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
    ⟨hω_diff,
      fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  refine ⟨hp, hp0, Complex.isSubordinate_iff.mpr ⟨ω, hω_schwarz, fun z hz ↦ ?_⟩⟩
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω_schwarz.mapsTo hz))).ne_zero
  have hcross : -((1 - (A : ℂ)) - (1 - (B : ℂ)) * p z) * (1 - ω z) =
      ((1 + (A : ℂ)) - (1 + (B : ℂ)) * p z) * (1 + ω z) := by
    have hqe : q z = (1 + ω z) / (1 - ω z) := hq_eq z hz
    dsimp only [q] at hqe
    rw [← neg_div, div_eq_div_iff (hden z hz) h1ω] at hqe
    linear_combination hqe
  have hp_lin : p z * (1 + (B : ℂ) * ω z) = 1 + (A : ℂ) * ω z := by linear_combination hcross / 2
  have h1Bω : 1 + (B : ℂ) * ω z ≠ 0 := fun h0 ↦ by
    have hAω : 1 + (A : ℂ) * ω z = 0 := by have h := hp_lin; rw [h0, mul_zero] at h; exact h.symm
    have hdiff : ((A : ℂ) - (B : ℂ)) * ω z = 0 := by linear_combination hAω - h0
    rw [(mul_eq_zero.mp hdiff).resolve_left hAB, mul_zero, add_zero] at h0; exact one_ne_zero h0
  rw [Function.comp_apply, janowskiMoebius_apply, eq_div_iff h1Bω]; exact hp_lin

/-- Full Cayley equivalence for `IsJanowskiCaratheodory A B` when `-1 ≤ B < A ≤ 1`. -/
theorem isJanowskiCaratheodory_iff_cayley {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    {p : ℂ → ℂ} :
    IsJanowskiCaratheodory A B p ↔
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + (A : ℂ)) - (1 + (B : ℂ)) * p z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          0 < (-(((1 - (A : ℂ)) - (1 - (B : ℂ)) * p z) /
            ((1 + (A : ℂ)) - (1 + (B : ℂ)) * p z))).re := by
  refine ⟨fun hp ↦ ⟨hp.differentiableOn, hp.map_zero, ?_, ?_⟩, fun ⟨hp, hp0, hden, hre⟩ ↦
    isJanowskiCaratheodory_of_re_cayley_pos hBA.ne' hp hp0 hden hre⟩
  · exact fun z hz h0 ↦ hp.one_add_mul_ne_one_add hB hBA hA hz (sub_eq_zero.mp h0).symm
  · intro z hz
    obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hp.isSubordinate
    have hωz : ω z ∈ Metric.ball (0 : ℂ) 1 := hω.mapsTo hz
    have hBnorm : ‖(B : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hB, by linarith⟩
    have h1Bω : 1 + (B : ℂ) * ω z ≠ 0 := one_add_mul_ne_zero_of_mem_ball hBnorm hωz
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hωz)).ne_zero
    have hAB : (A : ℂ) - (B : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hBA.ne')
    have hnum_eq : -((1 - (A : ℂ)) - (1 - (B : ℂ)) * ((1 + (A : ℂ) * ω z) / (1 + (B : ℂ) * ω z))) =
        ((A : ℂ) - (B : ℂ)) * (1 + ω z) / (1 + (B : ℂ) * ω z) := by field_simp [h1Bω]; ring
    have hden_eq : (1 + (A : ℂ)) - (1 + (B : ℂ)) * ((1 + (A : ℂ) * ω z) / (1 + (B : ℂ) * ω z)) =
        ((A : ℂ) - (B : ℂ)) * (1 - ω z) / (1 + (B : ℂ) * ω z) := by field_simp [h1Bω]; ring
    have hden_ne : ((A : ℂ) - (B : ℂ)) * (1 - ω z) / (1 + (B : ℂ) * ω z) ≠ 0 :=
      div_ne_zero (mul_ne_zero hAB h1ω) h1Bω
    have hident : -(((1 - (A : ℂ)) - (1 - (B : ℂ)) * janowskiMoebius (A : ℂ) (B : ℂ) (ω z)) /
        ((1 + (A : ℂ)) - (1 + (B : ℂ)) * janowskiMoebius (A : ℂ) (B : ℂ) (ω z))) =
          Complex.cayleyCaratheodoryKernel (ω z) := by
      rw [janowskiMoebius_apply, ← neg_div, hnum_eq, hden_eq,
        Complex.cayleyCaratheodoryKernel_apply, div_eq_div_iff hden_ne h1ω]
      field_simp [h1Bω]
    rw [heq hz, Function.comp_apply, hident]
    exact Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hωz

/-- Half-plane characterization of $\mathcal{P}[A, -1]$ for `-1 < A ≤ 1`: a function `p` belongs to
`IsJanowskiCaratheodory A (-1)` if and only if `p` is holomorphic on `Metric.ball 0 1`, `p 0 = 1`,
and `(1 - A) / 2 < (p z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_gt_of_isJanowskiCaratheodory_neg_one {A : ℝ} (hA_gt : -1 < A) (hA_le : A ≤ 1)
    {p : ℂ → ℂ} :
    IsJanowskiCaratheodory A (-1) p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - A) / 2 < (p z).re := by
  rw [isJanowskiCaratheodory_iff_cayley le_rfl hA_gt hA_le]
  have h1A_pos : 0 < 1 + A := by linarith
  have h1A_ne : (1 + (A : ℂ)) ≠ 0 := by exact_mod_cast h1A_pos.ne'
  have hsimp : ∀ w : ℂ, -(((1 - (A : ℂ)) - (1 - ((-1 : ℝ) : ℂ)) * w) /
      ((1 + (A : ℂ)) - (1 + ((-1 : ℝ) : ℂ)) * w)) =
        (2 * w - ((1 - A : ℝ) : ℂ)) / ((1 + A : ℝ) : ℂ) := fun _ ↦ by push_cast; ring
  refine ⟨fun ⟨hp, hp0, _, hre⟩ ↦ ⟨hp, hp0, fun z hz ↦ ?_⟩,
    fun ⟨hp, hp0, hgt⟩ ↦ ⟨hp, hp0, fun _ _ ↦ by push_cast; simpa using h1A_ne, fun z hz ↦ ?_⟩⟩
  · have hrz := hre z hz
    rw [hsimp, Complex.div_ofReal_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re,
      div_pos_iff_of_pos_right h1A_pos] at hrz
    linarith
  · rw [hsimp, Complex.div_ofReal_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re]
    exact div_pos (by linarith [hgt z hz]) h1A_pos

/-- Half-plane specialization $\mathcal{P}[1 - 2\beta, -1]$ for `0 ≤ β < 1`: `p` belongs to
`IsJanowskiCaratheodory (1 - 2 * β) (-1)` if and only if `p` is holomorphic on `Metric.ball 0 1`,
`p 0 = 1`, and `β < (p z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isJanowskiCaratheodory_one_sub_two_mul_neg_one_iff {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {p : ℂ → ℂ} :
    IsJanowskiCaratheodory (1 - 2 * β) (-1) p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (p z).re := by
  rw [re_gt_of_isJanowskiCaratheodory_neg_one (by linarith) (by linarith)]
  simp only [show (1 - (1 - 2 * β)) / 2 = β by ring]

end JanowskiCaratheodory

section JanowskiStarlikeAndCloseToConvex

/-- The Janowski starlike class $\mathcal{S}^*[A, B]$ on `Metric.ball (0 : ℂ) 1`: normalized
analytic functions whose logarithmic derivative belongs to `Complex.IsMaMindaStarlike` with respect
to `janowskiMoebius A B`. -/
def IsJanowskiStarlike (A B : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsMaMindaStarlike (janowskiMoebius A B) f

/-- Definitional formula for `IsJanowskiStarlike` via `Complex.IsMaMindaStarlike`. -/
theorem isJanowskiStarlike_iff_isMaMindaStarlike {A B : ℝ} {f : ℂ → ℂ} :
    IsJanowskiStarlike A B f ↔ Complex.IsMaMindaStarlike (janowskiMoebius A B) f := by
  rw [IsJanowskiStarlike]

/-- Characterization of `IsJanowskiStarlike A B` in terms of `Complex.IsNormalizedAnalytic`,
nonvanishing `dslope f 0`, and `IsJanowskiCaratheodory A B (Complex.logDerivNormalized f)`. -/
@[simp, grind =] theorem isJanowskiStarlike_iff {A B : ℝ} {f : ℂ → ℂ} :
    IsJanowskiStarlike A B f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      IsJanowskiCaratheodory A B (Complex.logDerivNormalized f) := by
  rw [isJanowskiStarlike_iff_isMaMindaStarlike, Complex.isMaMindaStarlike_iff,
    isJanowskiCaratheodory_iff]
  refine ⟨fun ⟨hf, hd, hsub⟩ ↦ ⟨hf, hd,
    ⟨Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.differentiableOn hd, Complex.logDerivNormalized_zero f, hsub⟩⟩,
    fun ⟨hf, hd, _, _, hsub⟩ ↦ ⟨hf, hd, hsub⟩⟩

/-- Every function in `IsJanowskiStarlike A B` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsJanowskiStarlike.isNormalizedAnalytic {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsJanowskiStarlike A B f) : Complex.IsNormalizedAnalytic f :=
  (isJanowskiStarlike_iff_isMaMindaStarlike.mp hf).isNormalizedAnalytic

/-- Every function in `IsJanowskiStarlike A B` has nonvanishing `dslope f 0` on `Metric.ball 0 1`.
-/
theorem IsJanowskiStarlike.dslope_ne_zero {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsJanowskiStarlike A B f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := (isJanowskiStarlike_iff_isMaMindaStarlike.mp hf).dslope_ne_zero hz

/-- Every function in `IsJanowskiStarlike A B` has normalized logarithmic derivative in
`IsJanowskiCaratheodory A B`. -/
theorem IsJanowskiStarlike.isJanowskiCaratheodory {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsJanowskiStarlike A B f) :
    IsJanowskiCaratheodory A B (Complex.logDerivNormalized f) :=
  (isJanowskiStarlike_iff.mp hf).2.2

/-- When `-1 ≤ B < A ≤ 1`, every `f ∈ IsJanowskiStarlike A B` is univalent (`Complex.IsSchlicht`).
-/
theorem IsJanowskiStarlike.isSchlicht {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    {f : ℂ → ℂ} (hf : IsJanowskiStarlike A B f) : Complex.IsSchlicht f :=
  (isJanowskiStarlike_iff_isMaMindaStarlike.mp hf).isSchlicht
    (isNormalizedCaratheodory_janowskiMoebius hB hBA hA)

/-- Constructor for `IsJanowskiStarlike A B` from zero-free punctured-disc behavior and membership
of `z ↦ if z = 0 then 1 else z * deriv f z / f z` in `IsJanowskiCaratheodory A B`. -/
theorem isJanowskiStarlike_of_mul_deriv_div {A B : ℝ} {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hzero : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 → z = 0)
    (hp : IsJanowskiCaratheodory A B (fun z ↦ if z = 0 then 1 else z * deriv f z / f z)) :
    IsJanowskiStarlike A B f := by
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz hds ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact one_ne_zero (hf.dslope_zero.symm.trans hds)
    · rw [hf.dslope_eq_div hz0, div_eq_zero_iff] at hds; exact hz0 (hds.elim (hzero z hz) id)
  refine isJanowskiStarlike_iff.mpr ⟨hf, hd, hp.congr fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simp [Complex.logDerivNormalized_zero]
  · simp only [hz0, ↓reduceIte]
    exact (Complex.logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0
      (fun h0 ↦ hz0 (hzero z hz h0))).symm

/-- First Janowski starlike specialization: for `0 ≤ β < 1`,
`IsJanowskiStarlike (1 - 2 * β) (-1) f ↔ Complex.IsStarlikeOfOrder β f`
($\mathcal{S}^*[1 - 2\beta, -1] = \mathcal{S}^*(\beta)$). -/
theorem isJanowskiStarlike_one_sub_two_mul_neg_one_iff {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : ℂ → ℂ} :
    IsJanowskiStarlike (1 - 2 * β) (-1) f ↔ Complex.IsStarlikeOfOrder β f := by
  rw [isJanowskiStarlike_iff, isJanowskiCaratheodory_one_sub_two_mul_neg_one_iff hβ0 hβ1,
    Complex.isStarlikeOfOrder_iff, Complex.isNormalizedHolomorphicOn_ball_iff]
  refine ⟨fun ⟨hf, hd, _, _, hre⟩ ↦ ⟨hf, hd, hre⟩, fun ⟨hf, hd, hre⟩ ↦ ⟨hf, hd,
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.differentiableOn hd, Complex.logDerivNormalized_zero f, hre⟩⟩

/-- Second Janowski starlike specialization (`logDerivNormalized` form): for `β < 1`,
`IsJanowskiStarlike (1 - β) 0 f` holds if and only if `f ∈ Complex.IsNormalizedAnalytic`,
`dslope f 0 z ≠ 0` on `Metric.ball 0 1`, and `‖Complex.logDerivNormalized f z - 1‖ < 1 - β` on
`Metric.ball 0 1`. -/
theorem isJanowskiStarlike_one_sub_zero_iff {β : ℝ} (hβ1 : β < 1) {f : ℂ → ℂ} :
    IsJanowskiStarlike (1 - β) 0 f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Complex.logDerivNormalized f z - 1‖ < 1 - β := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β_ne : ((1 - β : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1β_pos.ne'
  rw [isJanowskiStarlike_iff, isJanowskiCaratheodory_iff, Complex.isSubordinate_iff]
  refine ⟨fun ⟨hf, hd, _, _, ω, hω, heq⟩ ↦ ⟨hf, hd, fun z hz ↦ ?_⟩,
    fun ⟨hf, hd, hlt⟩ ↦ ⟨hf, hd,
      Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
        hf.differentiableOn hd, Complex.logDerivNormalized_zero f, ?_⟩⟩
  · rw [heq hz, Function.comp_apply, janowskiMoebius_apply]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, div_one, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg h1β_pos.le]
    exact mul_lt_of_lt_one_right h1β_pos (mem_ball_zero_iff.mp (hω.mapsTo hz))
  · have hlog := Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.differentiableOn hd
    let ω : ℂ → ℂ := fun z ↦ (Complex.logDerivNormalized f z - 1) / ((1 - β : ℝ) : ℂ)
    have hω : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
      ⟨(hlog.sub (differentiableOn_const 1)).div_const _, fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h1β_pos.le,
          div_lt_one h1β_pos]
        exact hlt z hz, by simp [ω, Complex.logDerivNormalized_zero]⟩
    refine ⟨ω, hω, fun z _ ↦ ?_⟩
    rw [Function.comp_apply, janowskiMoebius_apply]
    simp only [ω, Complex.ofReal_zero, zero_mul, add_zero, div_one]; field_simp [h1β_ne]; ring

/-- Second Janowski starlike specialization (`z * deriv f z / f z` form with automatic pole
exclusion): for `β < 1`, `IsJanowskiStarlike (1 - β) 0 f` holds if and only if
`f ∈ Complex.IsNormalizedAnalytic` and `‖z * deriv f z / f z - 1‖ < 1 - β` whenever
`z ∈ Metric.ball 0 1`, `z ≠ 0`, and `f z ≠ 0`. -/
theorem isJanowskiStarlike_one_sub_zero_iff_mul_deriv_div {β : ℝ} (hβ1 : β < 1) {f : ℂ → ℂ} :
    IsJanowskiStarlike (1 - β) 0 f ↔ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → ‖z * deriv f z / f z - 1‖ < 1 - β := by
  rw [isJanowskiStarlike_one_sub_zero_iff hβ1]
  refine ⟨fun ⟨hf, _, hlt⟩ ↦ ⟨hf, fun z hz hz0 hfz ↦ ?_⟩, fun ⟨hf, hlt⟩ ↦ ?_⟩
  · rw [← Complex.logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz]
    exact hlt z hz
  · have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
      hf.dslope_ne_zero_of_re_mul_deriv_div_lt (δ := 2 - β) fun z hz hz0 hfz ↦ by
        have h1 := (Complex.re_le_norm (z * deriv f z / f z - 1)).trans_lt (hlt z hz hz0 hfz)
        rw [Complex.sub_re, Complex.one_re] at h1; linarith
    refine ⟨hf, hd, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simpa [Complex.logDerivNormalized_zero] using sub_pos.mpr hβ1
    · have hfz : f z ≠ 0 := fun h0 ↦ by
        have hds := hd z hz; rw [hf.dslope_eq_div hz0, h0, zero_div] at hds; exact hds rfl
      rw [Complex.logDerivNormalized_eq_mul_deriv_div
        (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz]
      exact hlt z hz hz0 hfz

/-- Punctured-disc set-builder characterization of $\mathcal{S}^*[1 - \beta, 0]$ for `β < 1`:
`IsJanowskiStarlike (1 - β) 0 f` holds if and only if `f ∈ Complex.IsNormalizedAnalytic` and
`‖z * deriv f z / f z - 1‖ < 1 - β` for every nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isJanowskiStarlike_one_sub_zero_iff_punctured {β : ℝ} (hβ1 : β < 1) {f : ℂ → ℂ} :
    IsJanowskiStarlike (1 - β) 0 f ↔ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖z * deriv f z / f z - 1‖ < 1 - β := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hlt⟩ ↦
    (isJanowskiStarlike_one_sub_zero_iff_mul_deriv_div hβ1).mpr
      ⟨hf, fun z hz hz0 _ ↦ hlt z hz hz0⟩⟩
  obtain ⟨hf, hd, hlt⟩ := (isJanowskiStarlike_one_sub_zero_iff hβ1).mp h
  refine ⟨hf, fun z hz hz0 ↦ ?_⟩
  have hfz : f z ≠ 0 := fun h0 ↦ by
    have hds := hd z hz; rw [hf.dslope_eq_div hz0, h0, zero_div] at hds; exact hds rfl
  rw [← Complex.logDerivNormalized_eq_mul_deriv_div
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz]
  exact hlt z hz

/-- Third Janowski starlike specialization (`logDerivNormalized` form): for `0 < β ≤ 1`,
`IsJanowskiStarlike β (-β) f` holds if and only if `f ∈ Complex.IsNormalizedAnalytic`,
`dslope f 0 z ≠ 0` on `Metric.ball 0 1`, and
`‖Complex.logDerivNormalized f z - 1‖ < β * ‖Complex.logDerivNormalized f z + 1‖` on
`Metric.ball 0 1`. -/
theorem isJanowskiStarlike_symm_iff {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {f : ℂ → ℂ} :
    IsJanowskiStarlike β (-β) f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖Complex.logDerivNormalized f z - 1‖ < β * ‖Complex.logDerivNormalized f z + 1‖ := by
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hBnorm : ‖((-β : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hβ0]; exact hβ1
  rw [isJanowskiStarlike_iff, isJanowskiCaratheodory_iff, Complex.isSubordinate_iff]
  refine ⟨fun ⟨hf, hd, _, _, ω, hω, heq⟩ ↦ ⟨hf, hd, fun z hz ↦ ?_⟩,
    fun ⟨hf, hd, hlt⟩ ↦ ⟨hf, hd,
      Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
        hf.differentiableOn hd, Complex.logDerivNormalized_zero f, ?_⟩⟩
  · have hωz : ω z ∈ Metric.ball (0 : ℂ) 1 := hω.mapsTo hz
    have hden : 1 - (β : ℂ) * ω z ≠ 0 := by
      have h := one_add_mul_ne_zero_of_mem_ball hBnorm hωz
      rwa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h
    have hsub : janowskiMoebius (β : ℂ) ((-β : ℝ) : ℂ) (ω z) - 1 =
        (2 * (β : ℂ) * ω z) / (1 - (β : ℂ) * ω z) := by
      rw [janowskiMoebius_apply, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      field_simp [hden]; ring
    have hadd : janowskiMoebius (β : ℂ) ((-β : ℝ) : ℂ) (ω z) + 1 = 2 / (1 - (β : ℂ) * ω z) := by
      rw [janowskiMoebius_apply, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      field_simp [hden]; ring
    rw [heq hz, Function.comp_apply, hsub, hadd, norm_div, norm_div, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hβ0.le, mul_div_assoc',
      div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hden)]
    linarith [mul_lt_of_lt_one_right (mul_pos two_pos hβ0) (mem_ball_zero_iff.mp hωz)]
  · have hlog := Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.differentiableOn hd
    have hp1_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.logDerivNormalized f z + 1 ≠ 0 :=
      fun z hz h0 ↦ by
        have h := hlt z hz; rw [h0, norm_zero, mul_zero] at h
        exact (not_lt_of_ge (norm_nonneg _)) h
    let ω : ℂ → ℂ := fun z ↦
      (Complex.logDerivNormalized f z - 1) / ((β : ℂ) * (Complex.logDerivNormalized f z + 1))
    have hω : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
      ⟨(hlog.sub (differentiableOn_const 1)).div
        ((differentiableOn_const (β : ℂ)).mul (hlog.add (differentiableOn_const 1)))
        (fun z hz ↦ mul_ne_zero hβ_ne (hp1_ne z hz)), fun z hz ↦ by
          have hpos : 0 < β * ‖Complex.logDerivNormalized f z + 1‖ :=
            mul_pos hβ0 (norm_pos_iff.mpr (hp1_ne z hz))
          rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hβ0.le, div_lt_one hpos]
          exact hlt z hz, by simp [ω, Complex.logDerivNormalized_zero]⟩
    refine ⟨ω, hω, fun z hz ↦ ?_⟩
    have hden_ω := one_add_mul_ne_zero_of_mem_ball hBnorm (hω.mapsTo hz)
    have hden_p := hp1_ne z hz
    rw [Function.comp_apply, janowskiMoebius_apply, eq_div_iff hden_ω]
    dsimp only [ω]; rw [Complex.ofReal_neg]; field_simp [hβ_ne, hden_p]; ring

/-- Third Janowski starlike specialization (`z * deriv f z / f z` form on the punctured unit disc):
for `0 < β ≤ 1`, `IsJanowskiStarlike β (-β) f` holds if and only if
`f ∈ Complex.IsNormalizedAnalytic` and
`‖z * deriv f z / f z - 1‖ < β * ‖z * deriv f z / f z + 1‖` for every nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isJanowskiStarlike_symm_iff_mul_deriv_div {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {f : ℂ → ℂ} :
    IsJanowskiStarlike β (-β) f ↔ Complex.IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        ‖z * deriv f z / f z - 1‖ < β * ‖z * deriv f z / f z + 1‖ := by
  rw [isJanowskiStarlike_symm_iff hβ0 hβ1]
  refine ⟨fun ⟨hf, hd, hlt⟩ ↦ ⟨hf, fun z hz hz0 ↦ ?_⟩, fun ⟨hf, hlt⟩ ↦ ?_⟩
  · have hfz : f z ≠ 0 := fun h0 ↦ by
      have hds := hd z hz; rw [hf.dslope_eq_div hz0, h0, zero_div] at hds; exact hds rfl
    rw [← Complex.logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz]
    exact hlt z hz
  · have hfz_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 := fun z hz hz0 h0 ↦ by
      have h := hlt z hz hz0
      rw [h0, div_zero, zero_sub, zero_add, norm_neg, norm_one, mul_one] at h; linarith
    have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [hf.dslope_zero]; exact one_ne_zero
      · rw [hf.dslope_eq_div hz0]; exact div_ne_zero (hfz_ne z hz hz0) hz0
    refine ⟨hf, hd, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simp only [Complex.logDerivNormalized_zero, sub_self, norm_zero]
      rw [show ‖(1 : ℂ) + 1‖ = 2 by norm_num]; linarith
    · rw [Complex.logDerivNormalized_eq_mul_deriv_div
        (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0
        (hfz_ne z hz hz0)]
      exact hlt z hz hz0

/-- Close-to-convexity of order `β` relative to an explicit starlike function `g ∈ S*(0)`:
`f ∈ Complex.IsNormalizedAnalytic`, `g ∈ Complex.IsStarlikeOfOrder 0`, and
`β < (deriv f z / dslope g 0 z).re` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsCloseToConvexOfOrderWith (β : ℝ) (g f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ Complex.IsStarlikeOfOrder 0 g ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z / dslope g 0 z).re

/-- Definitional formula for `IsCloseToConvexOfOrderWith`. -/
theorem isCloseToConvexOfOrderWith_def {β : ℝ} {g f : ℂ → ℂ} :
    IsCloseToConvexOfOrderWith β g f ↔ Complex.IsNormalizedAnalytic f ∧
      Complex.IsStarlikeOfOrder 0 g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z / dslope g 0 z).re := by
  rw [IsCloseToConvexOfOrderWith]

/-- Definitional characterization of `IsCloseToConvexOfOrderWith`. -/
@[simp, grind =] theorem isCloseToConvexOfOrderWith_iff {β : ℝ} {g f : ℂ → ℂ} :
    IsCloseToConvexOfOrderWith β g f ↔ Complex.IsNormalizedAnalytic f ∧
      Complex.IsStarlikeOfOrder 0 g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z / dslope g 0 z).re := by
  rw [IsCloseToConvexOfOrderWith]

/-- For `g 0 = 0` and `z ≠ 0`, `deriv f z / dslope g 0 z = z * deriv f z / g z`. -/
theorem deriv_div_dslope_eq_mul_deriv_div (f : ℂ → ℂ) {g : ℂ → ℂ} (hg0 : g 0 = 0) {z : ℂ}
    (hz : z ≠ 0) : deriv f z / dslope g 0 z = z * deriv f z / g z := by
  rw [dslope_of_ne _ hz, slope_def_field, hg0, sub_zero, sub_zero, div_div_eq_mul_div,
    mul_comm (deriv f z) z]

/-- Punctured-disc equivalence for `IsCloseToConvexOfOrderWith`: for `β < 1`, `f` is close-to-convex
of order `β` with respect to `g` if and only if `f ∈ Complex.IsNormalizedAnalytic`,
`g ∈ Complex.IsStarlikeOfOrder 0`, and `β < (z * deriv f z / g z).re` for all nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isCloseToConvexOfOrderWith_iff_mul_deriv_div {β : ℝ} (hβ : β < 1) {g f : ℂ → ℂ} :
    IsCloseToConvexOfOrderWith β g f ↔ Complex.IsNormalizedAnalytic f ∧
      Complex.IsStarlikeOfOrder 0 g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → β < (z * deriv f z / g z).re := by
  rw [isCloseToConvexOfOrderWith_iff]
  refine ⟨fun ⟨hf, hg, hre⟩ ↦ ⟨hf, hg, fun z hz hz0 ↦ ?_⟩,
    fun ⟨hf, hg, hre⟩ ↦ ⟨hf, hg, fun z hz ↦ ?_⟩⟩
  · rw [← deriv_div_dslope_eq_mul_deriv_div f
      (Complex.isStarlikeOfOrder_zero_iff.mp hg).1.map_zero hz0]
    exact hre z hz
  · have hgA : Complex.IsNormalizedAnalytic g := (Complex.isStarlikeOfOrder_zero_iff.mp hg).1
    by_cases hz0 : z = 0
    · subst hz0; rw [hf.deriv_zero, hgA.dslope_zero, div_one, Complex.one_re]; exact hβ
    · rw [deriv_div_dslope_eq_mul_deriv_div f hgA.map_zero hz0]; exact hre z hz hz0

/-- Close-to-convexity of order `β` on `Metric.ball (0 : ℂ) 1`: there exists a starlike function
`g ∈ Complex.IsStarlikeOfOrder 0` such that `IsCloseToConvexOfOrderWith β g f`. -/
def IsCloseToConvexOfOrder (β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, IsCloseToConvexOfOrderWith β g f

/-- Definitional formula for `IsCloseToConvexOfOrder`. -/
theorem isCloseToConvexOfOrder_def {β : ℝ} {f : ℂ → ℂ} :
    IsCloseToConvexOfOrder β f ↔ ∃ g : ℂ → ℂ, IsCloseToConvexOfOrderWith β g f := by
  rw [IsCloseToConvexOfOrder]

/-- Definitional characterization of `IsCloseToConvexOfOrder`. -/
@[simp, grind =] theorem isCloseToConvexOfOrder_iff {β : ℝ} {f : ℂ → ℂ} :
    IsCloseToConvexOfOrder β f ↔ ∃ g : ℂ → ℂ, IsCloseToConvexOfOrderWith β g f := by
  rw [IsCloseToConvexOfOrder]

/-- Forgetful implication from `IsCloseToConvexOfOrderWith β g f` to `IsCloseToConvexOfOrder β f`.
-/
theorem IsCloseToConvexOfOrderWith.isCloseToConvexOfOrder {β : ℝ} {g f : ℂ → ℂ}
    (hf : IsCloseToConvexOfOrderWith β g f) : IsCloseToConvexOfOrder β f := ⟨g, hf⟩

/-- Close-to-convexity of order `β` with respect to the identity function reduces to
`f ∈ Complex.IsNormalizedAnalytic` and `β < (deriv f z).re` on `Metric.ball (0 : ℂ) 1`. -/
theorem isCloseToConvexOfOrderWith_id_iff {β : ℝ} {f : ℂ → ℂ} :
    IsCloseToConvexOfOrderWith β id f ↔
      Complex.IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z).re := by
  have hd : ∀ z : ℂ, dslope (id : ℂ → ℂ) 0 z = 1 := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [dslope_same]
    · rw [dslope_of_ne _ hz, slope_def_field]; simp [div_self hz]
  rw [isCloseToConvexOfOrderWith_iff]
  refine ⟨fun ⟨hf, _, hre⟩ ↦ ⟨hf, fun z hz ↦ by simpa [hd z] using hre z hz⟩,
    fun ⟨hf, hre⟩ ↦ ⟨hf, Complex.isStarlikeOfOrder_id zero_lt_one,
      fun z hz ↦ by simpa [hd z] using hre z hz⟩⟩

/-- **Alexander–Morera bridge for close-to-convexity of order `0`.** A function `f` belongs to
`IsCloseToConvexOfOrder 0` if and only if `f` belongs to `Complex.IsCloseToConvex`. -/
theorem isCloseToConvexOfOrder_zero_iff {f : ℂ → ℂ} :
    IsCloseToConvexOfOrder 0 f ↔ Complex.IsCloseToConvex f := by
  rw [isCloseToConvexOfOrder_iff, Complex.isCloseToConvex_iff]
  refine ⟨fun ⟨g, hf, hg, hre⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, G, hG, hre⟩ ↦ ?_⟩
  · have hgA : Complex.IsNormalizedAnalytic g := (Complex.isStarlikeOfOrder_zero_iff.mp hg).1
    obtain ⟨G, hG0, hG_deriv⟩ := hgA.differentiableOn_dslope.isExactOn_ball.with_val_at 0 0
    have hGA : Complex.IsNormalizedAnalytic G := Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hG_deriv z hz).differentiableAt.differentiableWithinAt, hG0,
        (hG_deriv 0 (mem_ball_self one_pos)).deriv.trans hgA.dslope_zero⟩
    have hmul_eq : Set.EqOn g (fun z ↦ z * deriv G z) (Metric.ball 0 1) := fun z hz ↦ by
      dsimp only; rw [(hG_deriv z hz).deriv, ← hgA.eq_mul_dslope z]
    exact ⟨G, Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero.mpr ⟨hGA, hg.congr hmul_eq⟩,
      fun z hz ↦ by rw [(hG_deriv z hz).deriv]; exact hre z hz⟩
  · obtain ⟨hGA, hg_star⟩ := Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero.mp hG
    let g : ℂ → ℂ := fun z ↦ z * deriv G z
    have hG1 : DifferentiableOn ℂ (deriv G) (Metric.ball 0 1) :=
      hGA.differentiableOn.deriv isOpen_ball
    have hg_at0 : HasDerivAt g (deriv G 0) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
        ((hG1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt)
    have hdslope : ∀ z : ℂ, dslope g 0 z = deriv G z := fun z ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, hg_at0.deriv]
      · rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
          mul_div_cancel_left₀ _ hz0]
    exact ⟨g, hf, hg_star, fun z hz ↦ by rw [hdslope z]; exact hre z hz⟩

end JanowskiStarlikeAndCloseToConvex

/-! ### Part 2: Generalized Bessel Function $u_{p,b,c}(z)$ -/

section GeneralizedBessel

/-- The shifted Bessel parameter $\kappa = p + (b + 1) / 2$. -/
noncomputable def besselKappa (p b : ℂ) : ℂ := p + (b + 1) / 2

/-- Definitional formula for `besselKappa`. -/
theorem besselKappa_def (p b : ℂ) : besselKappa p b = p + (b + 1) / 2 := by rw [besselKappa]

/-- Pointwise evaluation formula for `besselKappa`. -/
@[grind =] theorem besselKappa_apply (p b : ℂ) : besselKappa p b = p + (b + 1) / 2 := by
  rw [besselKappa]

/-- Shifting the order `p` by `+ 1` shifts `besselKappa p b` by `+ 1`. -/
@[simp] theorem besselKappa_add_one (p b : ℂ) : besselKappa (p + 1) b = besselKappa p b + 1 := by
  simp only [besselKappa_apply]; ring

/-- Shifting the order `p` by `- 1` shifts `besselKappa p b` by `- 1`. -/
@[simp] theorem besselKappa_sub_one (p b : ℂ) : besselKappa (p - 1) b = besselKappa p b - 1 := by
  simp only [besselKappa_apply]; ring

/-- Compatibility of `besselKappa` with real-to-complex coercion. -/
theorem besselKappa_ofReal (p b : ℝ) :
    besselKappa (p : ℂ) (b : ℂ) = ((p + (b + 1) / 2 : ℝ) : ℂ) := by simp [besselKappa_apply]

/-- The generalized and normalized Bessel function of the first kind
$u_{p,b,c}(z) = \Gamma(\kappa)\,{}_0\tilde{F}_1(; \kappa; -c z / 4)$ with
$\kappa = p + (b + 1) / 2$. -/
noncomputable def generalizedBesselU (p b c z : ℂ) : ℂ :=
  Complex.Gamma (besselKappa p b) * Complex.regularizedHGFun 0 {besselKappa p b} (-c * z / 4)

/-- Definitional formula for `generalizedBesselU`. -/
theorem generalizedBesselU_def (p b c z : ℂ) :
    generalizedBesselU p b c z =
      Complex.Gamma (besselKappa p b) *
        Complex.regularizedHGFun 0 {besselKappa p b} (-c * z / 4) := by rw [generalizedBesselU]

private lemma deriv_regularizedHGFun_zero_singleton (κ w : ℂ) :
    deriv (Complex.regularizedHGFun 0 {κ}) w = Complex.regularizedHGFun 0 {κ + 1} w := by
  have hd := Complex.hasSum_deriv_regularizedHGFun (a := 0) (b := {κ}) (by simp) w
  have hs := Complex.hasSum_regularizedHGFun (a := 0) (b := {κ + 1}) (by simp) w
  refine hd.unique (hs.congr_fun fun n ↦ ?_)
  rw [Complex.regularizedHGFunCoeff_zero_singleton, Complex.regularizedHGFunCoeff_zero_singleton]
  have h1 : κ + 1 + (n : ℂ) = κ + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have hfac : ((n + 1)! : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [h1, hfac]; field_simp [hne]

private lemma hasDerivAt_regularizedHGFun_neg_mul_div_four (κ c z : ℂ) :
    HasDerivAt (fun w ↦ Complex.regularizedHGFun 0 {κ} (-c * w / 4))
      ((-c / 4) * Complex.regularizedHGFun 0 {κ + 1} (-c * z / 4)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -c * w / 4) (-c / 4) z := by
    simpa [mul_div_assoc] using ((hasDerivAt_id z).const_mul (-c)).div_const (4 : ℂ)
  have hF : HasDerivAt (Complex.regularizedHGFun 0 {κ})
      (Complex.regularizedHGFun 0 {κ + 1} (-c * z / 4)) (-c * z / 4) := by
    rw [← deriv_regularizedHGFun_zero_singleton]
    exact (Complex.analyticAt_regularizedHGFun_zero (-c * z / 4)).differentiableAt.hasDerivAt
  exact (hF.comp z hlin).congr_deriv (by ring)

/-- Power-series representation of `generalizedBesselU p b c z` when `besselKappa p b` is not a
nonpositive integer:
$\sum_{k=0}^\infty \frac{(-1)^k c^k}{4^k (\kappa)_k} \frac{z^k}{k!} = u_{p,b,c}(z)$. -/
theorem hasSum_generalizedBesselU {p b : ℂ} (hκ : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ))
    (c z : ℂ) :
    HasSum (fun k : ℕ ↦
      ((-1 : ℂ) ^ k * c ^ k / (4 ^ k * (ascPochhammer ℂ k).eval (besselKappa p b))) *
        (z ^ k / (k ! : ℂ)))
      (generalizedBesselU p b c z) := by
  set κ := besselKappa p b
  have hΓ_ne : Complex.Gamma κ ≠ 0 := Complex.Gamma_ne_zero hκ
  have hs := (Complex.hasSum_regularizedHGFun (a := 0) (b := {κ}) (by simp)
    (-c * z / 4)).mul_left (Complex.Gamma κ)
  rw [← generalizedBesselU_def] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [Complex.regularizedHGFunCoeff_zero_singleton]
  have hpoch := Complex.Gamma_add_nat_div_Gamma_eq (n := k) κ hκ
  have hpoch_ne : (ascPochhammer ℂ k).eval κ ≠ 0 := fun h0 ↦ by
    rw [h0, div_eq_zero_iff] at hpoch
    refine hpoch.elim (fun hΓk ↦ ?_) hΓ_ne
    obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff (κ + k)).mp hΓk
    exact hκ (k + m) (by push_cast; linear_combination hm)
  have hΓk_eq : Complex.Gamma (κ + k) = Complex.Gamma κ * (ascPochhammer ℂ k).eval κ := by
    rw [← hpoch]; field_simp [hΓ_ne]
  have hpow : (-c * z / 4) ^ k = (-1 : ℂ) ^ k * c ^ k * z ^ k / 4 ^ k := by
    rw [div_pow, show -c * z = (-1 : ℂ) * c * z by ring, mul_pow, mul_pow]
  have hfac_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h4_ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hΓk_eq, hpow]; field_simp [hΓ_ne, hpoch_ne, hfac_ne, h4_ne]

/-- `generalizedBesselU p b c` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_generalizedBesselU (p b c : ℂ) :
    AnalyticOnNhd ℂ (generalizedBesselU p b c) Set.univ := fun z _ ↦
  analyticAt_const.mul ((Complex.analyticAt_regularizedHGFun_zero _).comp
    ((analyticAt_const.mul analyticAt_id).div analyticAt_const (by norm_num) :
      AnalyticAt ℂ (fun w : ℂ ↦ -c * w / 4) z))

/-- `generalizedBesselU p b c` is an entire complex differentiable function. -/
theorem differentiable_generalizedBesselU (p b c : ℂ) :
    Differentiable ℂ (generalizedBesselU p b c) := fun z ↦
  (analyticOnNhd_generalizedBesselU p b c z (mem_univ z)).differentiableAt

/-- `generalizedBesselU p b c` is complex differentiable on every subset `s ⊆ ℂ`. -/
theorem differentiableOn_generalizedBesselU (p b c : ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (generalizedBesselU p b c) s :=
  (differentiable_generalizedBesselU p b c).differentiableOn

/-- When `Complex.Gamma (besselKappa p b) ≠ 0`, `generalizedBesselU p b c 0 = 1`. -/
theorem generalizedBesselU_zero_of_gamma_ne_zero {p b : ℂ}
    (hΓ : Complex.Gamma (besselKappa p b) ≠ 0) (c : ℂ) :
    generalizedBesselU p b c 0 = 1 := by
  rw [generalizedBesselU_def, mul_zero, zero_div, Complex.regularizedHGFun_zero,
    Complex.regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero, Nat.cast_one, one_mul,
    Nat.cast_zero, add_zero, mul_inv_cancel₀ hΓ]

/-- Normalization at the origin: when `besselKappa p b` is not a nonpositive integer,
`generalizedBesselU p b c 0 = 1`. -/
theorem generalizedBesselU_zero {p b : ℂ} (hκ : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ))
    (c : ℂ) : generalizedBesselU p b c 0 = 1 :=
  generalizedBesselU_zero_of_gamma_ne_zero (Complex.Gamma_ne_zero hκ) c

/-- Explicit derivative of `generalizedBesselU p b c` in terms of `Complex.regularizedHGFun`. -/
theorem hasDerivAt_generalizedBesselU (p b c z : ℂ) :
    HasDerivAt (generalizedBesselU p b c)
      (Complex.Gamma (besselKappa p b) * (-c / 4) *
        Complex.regularizedHGFun 0 {besselKappa p b + 1} (-c * z / 4)) z :=
  ((hasDerivAt_regularizedHGFun_neg_mul_div_four (besselKappa p b) c z).const_mul
    (Complex.Gamma (besselKappa p b))).congr_deriv (by ring)

/-- Explicit second derivative of `generalizedBesselU p b c` in terms of
`Complex.regularizedHGFun`. -/
theorem hasDerivAt_deriv_generalizedBesselU (p b c z : ℂ) :
    HasDerivAt (deriv (generalizedBesselU p b c))
      (Complex.Gamma (besselKappa p b) * (c ^ 2 / 16) *
        Complex.regularizedHGFun 0 {besselKappa p b + 2} (-c * z / 4)) z := by
  rw [show deriv (generalizedBesselU p b c) = fun w ↦
      Complex.Gamma (besselKappa p b) * (-c / 4) *
        Complex.regularizedHGFun 0 {besselKappa p b + 1} (-c * w / 4) from
    funext fun w ↦ (hasDerivAt_generalizedBesselU p b c w).deriv]
  have hstep := hasDerivAt_regularizedHGFun_neg_mul_div_four (besselKappa p b + 1) c z
  rw [show besselKappa p b + 1 + 1 = besselKappa p b + 2 by ring] at hstep
  exact (hstep.const_mul (Complex.Gamma (besselKappa p b) * (-c / 4))).congr_deriv (by ring)

/-- Explicit third derivative of `generalizedBesselU p b c` in terms of
`Complex.regularizedHGFun`. -/
theorem hasDerivAt_deriv_deriv_generalizedBesselU (p b c z : ℂ) :
    HasDerivAt (deriv (deriv (generalizedBesselU p b c)))
      (Complex.Gamma (besselKappa p b) * (-c ^ 3 / 64) *
        Complex.regularizedHGFun 0 {besselKappa p b + 3} (-c * z / 4)) z := by
  rw [show deriv (deriv (generalizedBesselU p b c)) = fun w ↦
      Complex.Gamma (besselKappa p b) * (c ^ 2 / 16) *
        Complex.regularizedHGFun 0 {besselKappa p b + 2} (-c * w / 4) from
    funext fun w ↦ (hasDerivAt_deriv_generalizedBesselU p b c w).deriv]
  have hstep := hasDerivAt_regularizedHGFun_neg_mul_div_four (besselKappa p b + 2) c z
  rw [show besselKappa p b + 2 + 1 = besselKappa p b + 3 by ring] at hstep
  exact (hstep.const_mul (Complex.Gamma (besselKappa p b) * (c ^ 2 / 16))).congr_deriv (by ring)

/-- **Recurrence relation for the generalized Bessel function** (`4 κ u'_p(z) = -c u_{p+1}(z)`),
valid whenever `besselKappa p b ≠ 0`. -/
theorem four_mul_besselKappa_mul_deriv_generalizedBesselU_of_ne_zero {p b : ℂ}
    (hκ0 : besselKappa p b ≠ 0) (c z : ℂ) :
    4 * besselKappa p b * deriv (generalizedBesselU p b c) z =
      -c * generalizedBesselU (p + 1) b c z := by
  rw [(hasDerivAt_generalizedBesselU p b c z).deriv, generalizedBesselU_def, besselKappa_add_one,
    Complex.Gamma_add_one _ hκ0]
  ring

/-- **Recurrence relation for the generalized Bessel function** (`4 κ u'_p(z) = -c u_{p+1}(z)`),
stated under the parameter condition `∀ k : ℕ, besselKappa p b ≠ -k`. -/
theorem four_mul_besselKappa_mul_deriv_generalizedBesselU {p b : ℂ}
    (hκ : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ)) (c z : ℂ) :
    4 * besselKappa p b * deriv (generalizedBesselU p b c) z =
      -c * generalizedBesselU (p + 1) b c z :=
  four_mul_besselKappa_mul_deriv_generalizedBesselU_of_ne_zero (by simpa using hκ 0) c z

/-- Derivative of `generalizedBesselU p b c` expressed via `generalizedBesselU (p + 1) b c`. -/
theorem deriv_generalizedBesselU_eq {p b : ℂ} (hκ0 : besselKappa p b ≠ 0) (c z : ℂ) :
    deriv (generalizedBesselU p b c) z =
      (-c / (4 * besselKappa p b)) * generalizedBesselU (p + 1) b c z := by
  have h4κ : 4 * besselKappa p b ≠ 0 := mul_ne_zero (by norm_num) hκ0
  have hrec := four_mul_besselKappa_mul_deriv_generalizedBesselU_of_ne_zero hκ0 c z
  field_simp [h4κ]; linear_combination hrec

/-- Value of `deriv (generalizedBesselU p b c)` at `0` under `∀ k : ℕ, besselKappa p b ≠ -k`. -/
theorem deriv_generalizedBesselU_zero {p b : ℂ} (hκ : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ))
    (c : ℂ) : deriv (generalizedBesselU p b c) 0 = -c / (4 * besselKappa p b) := by
  have hκ1 : ∀ k : ℕ, besselKappa (p + 1) b ≠ -(k : ℂ) := fun k hk ↦ by
    rw [besselKappa_add_one] at hk; exact hκ (k + 1) (by push_cast; linear_combination hk)
  rw [deriv_generalizedBesselU_eq (by simpa using hκ 0) c 0, generalizedBesselU_zero hκ1 c, mul_one]

/-- **Divided second-order Bessel differential equation** (without the factor `z`), valid for all
`p b c z : ℂ`: `4 * z * u''(z) + 4 * κ * u'(z) + c * u(z) = 0`. -/
theorem generalizedBesselU_divided_ode (p b c z : ℂ) :
    4 * z * deriv (deriv (generalizedBesselU p b c)) z +
      4 * besselKappa p b * deriv (generalizedBesselU p b c) z +
      c * generalizedBesselU p b c z = 0 := by
  rw [generalizedBesselU_def, (hasDerivAt_generalizedBesselU p b c z).deriv,
    (hasDerivAt_deriv_generalizedBesselU p b c z).deriv,
    Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (besselKappa p b) (-c * z / 4)]
  ring

/-- **Second-order Bessel differential equation** (for all complex parameters and arguments):
`4 * z ^ 2 * u''(z) + 4 * κ * z * u'(z) + c * z * u(z) = 0`. -/
theorem generalizedBesselU_ode (p b c z : ℂ) :
    4 * z ^ 2 * deriv (deriv (generalizedBesselU p b c)) z +
      4 * besselKappa p b * z * deriv (generalizedBesselU p b c) z +
      c * z * generalizedBesselU p b c z = 0 := by
  linear_combination z * generalizedBesselU_divided_ode p b c z

/-- **Divided differentiated third-order Bessel differential equation** (without the factor `z`),
valid for all `p b c z : ℂ`: `4 * z * u'''(z) + 4 * (κ + 1) * u''(z) + c * u'(z) = 0`. -/
theorem generalizedBesselU_divided_third_order_ode (p b c z : ℂ) :
    4 * z * deriv (deriv (deriv (generalizedBesselU p b c))) z +
      4 * (besselKappa p b + 1) * deriv (deriv (generalizedBesselU p b c)) z +
      c * deriv (generalizedBesselU p b c) z = 0 := by
  have hcont := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul
    (besselKappa p b + 1) (-c * z / 4)
  rw [show besselKappa p b + 1 + 1 = besselKappa p b + 2 by ring,
    show besselKappa p b + 1 + 2 = besselKappa p b + 3 by ring] at hcont
  rw [(hasDerivAt_generalizedBesselU p b c z).deriv,
    (hasDerivAt_deriv_generalizedBesselU p b c z).deriv,
    (hasDerivAt_deriv_deriv_generalizedBesselU p b c z).deriv, hcont]
  ring

/-- **Differentiated third-order Bessel differential equation**, valid for all `p b c z : ℂ`:
`4 * z ^ 2 * u'''(z) + 4 * (κ + 1) * z * u''(z) + c * z * u'(z) = 0`. -/
theorem generalizedBesselU_third_order_ode (p b c z : ℂ) :
    4 * z ^ 2 * deriv (deriv (deriv (generalizedBesselU p b c))) z +
      4 * (besselKappa p b + 1) * z * deriv (deriv (generalizedBesselU p b c)) z +
      c * z * deriv (generalizedBesselU p b c) z = 0 := by
  linear_combination z * generalizedBesselU_divided_third_order_ode p b c z

/-- Derivative of the normalized function `z ↦ (-4 * besselKappa p b / c) * (u_p(z) - 1)` equals
`generalizedBesselU (p + 1) b c z` when `c ≠ 0` and `besselKappa p b ≠ 0`. -/
theorem deriv_neg_four_mul_div_mul_sub_one {p b c : ℂ} (hc : c ≠ 0) (hκ0 : besselKappa p b ≠ 0)
    (z : ℂ) :
    deriv (fun w ↦ (-4 * besselKappa p b / c) * (generalizedBesselU p b c w - 1)) z =
      generalizedBesselU (p + 1) b c z := by
  rw [(((hasDerivAt_generalizedBesselU p b c z).sub_const 1).const_mul
      (-4 * besselKappa p b / c)).deriv,
    ← (hasDerivAt_generalizedBesselU p b c z).deriv, deriv_generalizedBesselU_eq hκ0 c z]
  field_simp [hc, hκ0]

/-- Normalization in `Complex.IsNormalizedAnalytic` of
`z ↦ (-4 * besselKappa p b / c) * (generalizedBesselU p b c z - 1)` when `c ≠ 0` and
`∀ k : ℕ, besselKappa p b ≠ -k`. -/
theorem isNormalizedAnalytic_neg_four_mul_div_mul_sub_one {p b c : ℂ} (hc : c ≠ 0)
    (hκ : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ)) :
    Complex.IsNormalizedAnalytic
      (fun z ↦ (-4 * besselKappa p b / c) * (generalizedBesselU p b c z - 1)) := by
  have hκ1 : ∀ k : ℕ, besselKappa (p + 1) b ≠ -(k : ℂ) := fun k hk ↦ by
    rw [besselKappa_add_one] at hk; exact hκ (k + 1) (by push_cast; linear_combination hk)
  refine Complex.isNormalizedAnalytic_iff.mpr ⟨(differentiableOn_const _).mul
    ((differentiableOn_generalizedBesselU p b c _).sub (differentiableOn_const 1)),
    by simp [generalizedBesselU_zero hκ c], ?_⟩
  rw [deriv_neg_four_mul_div_mul_sub_one hc (by simpa using hκ 0) 0]
  exact generalizedBesselU_zero hκ1 c

/-- Difference quotient identity `dslope (fun z ↦ z * generalizedBesselU p b c z) 0 =
generalizedBesselU p b c`. -/
@[simp] theorem dslope_id_mul_generalizedBesselU (p b c : ℂ) :
    dslope (fun z ↦ z * generalizedBesselU p b c z) 0 = generalizedBesselU p b c := by
  ext z; by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same]
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul (hasDerivAt_generalizedBesselU p b c 0)).deriv
  · rw [dslope_of_ne _ hz0, slope_def_field]; simp [mul_div_cancel_left₀ _ hz0]

/-- Normalization in `Complex.IsNormalizedAnalytic` of `z ↦ z * generalizedBesselU p b c z` when
`∀ k : ℕ, besselKappa p b ≠ -k`. -/
theorem isNormalizedAnalytic_id_mul_generalizedBesselU {p b : ℂ}
    (hκ : ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ)) (c : ℂ) :
    Complex.IsNormalizedAnalytic (fun z ↦ z * generalizedBesselU p b c z) := by
  refine Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_id.mul (differentiableOn_generalizedBesselU p b c _), by simp, ?_⟩
  rw [← dslope_same, dslope_id_mul_generalizedBesselU, generalizedBesselU_zero hκ c]

/-- Logarithmic-derivative shift identity for `w ↦ w * generalizedBesselU p b c w` via
`Complex.logDerivNormalized`: when `c ≠ 0`, `besselKappa (p - 1) b ≠ 0`, and
`generalizedBesselU p b c z ≠ 0`,
`Complex.logDerivNormalized (fun w ↦ w * u_p(w)) z = 1 + z * u''_{p-1}(z) / u'_{p-1}(z)`. -/
theorem logDerivNormalized_id_mul_generalizedBesselU {p b c z : ℂ} (hc : c ≠ 0)
    (hκ_prev : besselKappa (p - 1) b ≠ 0) (hu : generalizedBesselU p b c z ≠ 0) :
    Complex.logDerivNormalized (fun w ↦ w * generalizedBesselU p b c w) z =
      1 + z * deriv (deriv (generalizedBesselU (p - 1) b c)) z /
        deriv (generalizedBesselU (p - 1) b c) z := by
  have hconst_ne : -c / (4 * besselKappa (p - 1) b) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero (by norm_num) hκ_prev)
  have hderiv_prev : deriv (generalizedBesselU (p - 1) b c) =
      fun w ↦ (-c / (4 * besselKappa (p - 1) b)) * generalizedBesselU p b c w := by
    ext w; rw [deriv_generalizedBesselU_eq hκ_prev c w, show p - 1 + 1 = p by ring]
  have hd2_prev : deriv (deriv (generalizedBesselU (p - 1) b c)) z =
      (-c / (4 * besselKappa (p - 1) b)) * deriv (generalizedBesselU p b c) z := by
    rw [hderiv_prev]
    exact (((differentiable_generalizedBesselU p b c z).hasDerivAt).const_mul _).deriv
  rw [Complex.logDerivNormalized_def, dslope_id_mul_generalizedBesselU, hd2_prev,
    congrFun hderiv_prev z]
  field_simp [hconst_ne, hu]

/-- Punctured-disc logarithmic-derivative shift identity: for `c ≠ 0`, `z ≠ 0`,
`besselKappa (p - 1) b ≠ 0`, and `generalizedBesselU p b c z ≠ 0`,
`z * (z u_p(z))' / (z u_p(z)) = 1 + z * u''_{p-1}(z) / u'_{p-1}(z)`. -/
theorem mul_deriv_div_id_mul_generalizedBesselU {p b c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0)
    (hκ_prev : besselKappa (p - 1) b ≠ 0) (hu : generalizedBesselU p b c z ≠ 0) :
    z * deriv (fun w ↦ w * generalizedBesselU p b c w) z / (z * generalizedBesselU p b c z) =
      1 + z * deriv (deriv (generalizedBesselU (p - 1) b c)) z /
        deriv (generalizedBesselU (p - 1) b c) z := by
  have hd_prod : deriv (fun w ↦ w * generalizedBesselU p b c w) z =
      generalizedBesselU p b c z + z * deriv (generalizedBesselU p b c) z := by
    simpa using
      ((hasDerivAt_id' z).fun_mul ((differentiable_generalizedBesselU p b c z).hasDerivAt)).deriv
  have hlog := logDerivNormalized_id_mul_generalizedBesselU hc hκ_prev hu
  rw [Complex.logDerivNormalized_def, dslope_id_mul_generalizedBesselU] at hlog
  rw [hd_prod, ← hlog]; field_simp [hz, hu]

/-- At real parameters `p, b, c` and real argument `x`, `generalizedBesselU p b c x` has zero
imaginary part. -/
@[simp] theorem generalizedBesselU_ofReal_im (p b c x : ℝ) :
    (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).im = 0 := by
  rw [generalizedBesselU_def, besselKappa_ofReal,
    show -(c : ℂ) * (x : ℂ) / 4 = ((-c * x / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.im_ofReal_mul,
    Complex.regularizedHGFun_zero_singleton_ofReal_im, mul_zero]

/-- Real power-series representation of `(generalizedBesselU p b c x).re` when
`0 < p + (b + 1) / 2`. -/
theorem hasSum_generalizedBesselU_ofReal_re {p b : ℝ} (hκ_pos : 0 < p + (b + 1) / 2) (c x : ℝ) :
    HasSum (fun k : ℕ ↦
      ((-c * x / 4) ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval (p + (b + 1) / 2))))
      (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re := by
  set κ : ℝ := p + (b + 1) / 2
  have hκ_ne : ∀ k : ℕ, κ ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ_pos : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ_pos
  rw [generalizedBesselU_def, besselKappa_ofReal,
    show -(c : ℂ) * (x : ℂ) / 4 = ((-c * x / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.re_ofReal_mul]
  refine ((Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re κ (-c * x / 4)).mul_left
    (Real.Gamma κ)).congr_fun fun k ↦ ?_
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := k) κ hκ_ne
  have hΓk_pos : 0 < Real.Gamma (κ + k) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpoch_ne : (ascPochhammer ℝ k).eval κ ≠ 0 := by
    rw [← hpoch]; exact div_ne_zero hΓk_pos.ne' hΓ_pos.ne'
  have hΓk_eq : Real.Gamma (κ + k) = Real.Gamma κ * (ascPochhammer ℝ k).eval κ := by
    rw [← hpoch]; field_simp [hΓ_pos.ne']
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hΓk_eq]; field_simp [hΓ_pos.ne', hpoch_ne, hfac_ne]

end GeneralizedBessel

/-! ### Part 3: Second-Order Jack's Lemma and Miller–Mocanu Subordination Lemmas -/

section MillerMocanu

private lemma second_deriv_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {g'' : ℝ}
    (hmax : IsLocalMax g 0) (hg1 : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg2 : HasDerivAt g' g'' 0) : g'' ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hg'0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero (hg1 0)
  have hslope : Tendsto (slope g' 0) (𝓝[>] (0 : ℝ)) (𝓝 g'') :=
    (hasDerivAt_iff_tendsto_slope.mp hg2).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < g' t := by
    filter_upwards [eventually_mem_nhdsWithin, hslope.eventually (Ioi_mem_nhds hpos)] with t ht hs
    have ht_pos : 0 < t := ht
    rwa [slope_def_field, hg'0, sub_zero, sub_zero, div_pos_iff_of_pos_right ht_pos] at hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hev_pos.and
    (hmax.filter_mono nhdsWithin_le_nhds))
  let t₁ : ℝ := δ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ_pos
  have ht₁_mem : t₁ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg ht₁_pos.le]; exact half_lt_self hδ_pos, ht₁_pos⟩
  have hle : g t₁ ≤ g 0 := (hδ ht₁_mem).2
  obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope g g' ht₁_pos
    (fun s _ ↦ (hg1 s).continuousAt.continuousWithinAt) fun s _ ↦ hg1 s
  have hc_pos : 0 < g' c := (hδ ⟨by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hc.1.le]
    exact hc.2.trans (half_lt_self hδ_pos), hc.1⟩).1
  rw [hmvt, div_pos_iff_of_pos_right (by linarith : 0 < t₁ - 0)] at hc_pos; linarith

private lemma hasDerivAt_normSq_comp {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ Complex.normSq (u s)) (2 * (starRingEnd ℂ (u t) * u').re) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp [Complex.normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]; ring

/-- **Second-order Jack's lemma.** If `ω : ℂ → ℂ` is holomorphic on `Metric.ball 0 R` (`0 < r < R`)
with `ω 0 = 0`, and `‖ω ·‖` attains its maximum on `Metric.closedBall 0 r` at a boundary point `z₀`
(`‖z₀‖ = r`) with `ω z₀ ≠ 0`, then there exists a real number `k ≥ 1` such that
`z₀ * deriv ω z₀ / ω z₀ = (k : ℂ)` and `k * (k - 1) ≤ (z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀).re`. -/
theorem jacks_lemma_second_order {ω : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 R)) (hω0 : ω 0 = 0) {z₀ : ℂ} (hz₀ : ‖z₀‖ = r)
    (hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀) (hωz₀ : ω z₀ ≠ 0) :
    ∃ k : ℝ, 1 ≤ k ∧ z₀ * deriv ω z₀ / ω z₀ = (k : ℂ) ∧
      k * (k - 1) ≤ (z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀).re := by
  obtain ⟨k, hk1, hk_eq⟩ := Complex.jacks_lemma_of_order hr hrR le_rfl hω
    (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]; exact hω0)
    hz₀ hmax hωz₀
  refine ⟨k, by simpa using hk1, hk_eq, ?_⟩
  let γ : ℝ → ℂ := fun t ↦ z₀ * Complex.exp ((t : ℂ) * Complex.I)
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγ_mem : ∀ t : ℝ, γ t ∈ Metric.ball (0 : ℂ) R := fun t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz₀]; exact hrR
  have hγ_cb : ∀ t : ℝ, γ t ∈ Metric.closedBall (0 : ℂ) r := fun t ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz₀]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Complex.I * γ t) t := fun t ↦
    (((by simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I :
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t).cexp).const_mul z₀).congr_deriv
      (by dsimp [γ]; ring)
  let u : ℝ → ℂ := fun t ↦ ω (γ t)
  let u' : ℝ → ℂ := fun t ↦ Complex.I * γ t * deriv ω (γ t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦
    (((hω.differentiableAt (isOpen_ball.mem_nhds (hγ_mem t))).hasDerivAt.scomp t
      (hγ_deriv t)).congr_deriv (by dsimp only [u']; rw [smul_eq_mul]))
  have hu'_deriv0 : HasDerivAt u' (-(z₀ * deriv ω z₀ + z₀ ^ 2 * deriv (deriv ω) z₀)) 0 := by
    have hd_γ : HasDerivAt (fun t : ℝ ↦ Complex.I * γ t) (-z₀) 0 :=
      ((hγ_deriv 0).const_mul Complex.I).congr_deriv (by rw [hγ0]; ring_nf; rw [Complex.I_sq]; ring)
    have hd_ω' : HasDerivAt (fun t : ℝ ↦ deriv ω (γ t))
        ((Complex.I * z₀) * deriv (deriv ω) z₀) 0 :=
      ((((hω.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hγ_mem 0))).hasDerivAt.scomp 0 (hγ_deriv 0)).congr_deriv
        (by rw [hγ0, smul_eq_mul, mul_comm]))
    exact ((hd_γ.mul hd_ω').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [hγ0]; linear_combination (z₀ ^ 2 * deriv (deriv ω) z₀) * Complex.I_sq)
  let g : ℝ → ℝ := fun t ↦ Complex.normSq (u t)
  let g' : ℝ → ℝ := fun t ↦ 2 * (starRingEnd ℂ (u t) * u' t).re
  have hconj_deriv0 : HasDerivAt (fun t : ℝ ↦ starRingEnd ℂ (u t)) (starRingEnd ℂ (u' 0)) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hu_deriv 0)
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hu_deriv 0)
    exact (((hre.ofReal_comp).sub ((him.ofReal_comp).mul_const Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp [Complex.ext_iff, Complex.reCLM_apply, Complex.imCLM_apply])).congr_deriv
      (by simp [Complex.ext_iff, Complex.reCLM_apply, Complex.imCLM_apply])
  have hg'_deriv0 : HasDerivAt g'
      (2 * (starRingEnd ℂ (u' 0) * u' 0 +
        starRingEnd ℂ (u 0) * -(z₀ * deriv ω z₀ + z₀ ^ 2 * deriv (deriv ω) z₀)).re) 0 :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hconj_deriv0.mul hu'_deriv0)).const_mul
      2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hloc_max : IsLocalMax g 0 := Eventually.of_forall fun t ↦ by
    simp only [g, u, hγ0, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax (hγ_cb t)) 2
  have hle0 := second_deriv_nonpos_of_isLocalMax hloc_max
    (fun t ↦ hasDerivAt_normSq_comp (hu_deriv t)) hg'_deriv0
  have hzω' : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hωz₀).mp hk_eq
  have hu0 : u 0 = ω z₀ := by simp [u, hγ0]
  have hu'0 : u' 0 = Complex.I * (k : ℂ) * ω z₀ := by
    dsimp only [u']; rw [hγ0, mul_assoc, hzω']; ring
  have hns_pos : 0 < Complex.normSq (ω z₀) := Complex.normSq_pos.mpr hωz₀
  have hcz : starRingEnd ℂ (ω z₀) * ω z₀ = (Complex.normSq (ω z₀) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have hterm1 : starRingEnd ℂ (u' 0) * u' 0 = ((k ^ 2 * Complex.normSq (ω z₀) : ℝ) : ℂ) := by
    rw [hu'0]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    calc (-Complex.I * (k : ℂ) * starRingEnd ℂ (ω z₀)) * (Complex.I * (k : ℂ) * ω z₀)
        = (-(Complex.I * Complex.I)) * (k : ℂ) ^ 2 * (starRingEnd ℂ (ω z₀) * ω z₀) := by ring
      _ = (k : ℂ) ^ 2 * (Complex.normSq (ω z₀) : ℂ) := by rw [hcz, Complex.I_mul_I]; ring
  have hdiv_conj : starRingEnd ℂ (ω z₀) * (z₀ ^ 2 * deriv (deriv ω) z₀) =
      (Complex.normSq (ω z₀) : ℂ) * (z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀) := by
    conv_lhs => rw [(div_mul_cancel₀ (z₀ ^ 2 * deriv (deriv ω) z₀) hωz₀).symm]
    linear_combination (z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀) * hcz
  have hterm2 : starRingEnd ℂ (u 0) * -(z₀ * deriv ω z₀ + z₀ ^ 2 * deriv (deriv ω) z₀) =
      -(Complex.normSq (ω z₀) : ℂ) * ((k : ℂ) + z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀) := by
    rw [hu0, hzω']; linear_combination -(k : ℂ) * hcz - hdiv_conj
  rw [hterm1, hterm2] at hle0
  simp only [Complex.add_re, Complex.ofReal_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    at hle0
  nlinarith

private lemma exists_first_exit_imaginary {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₁_re : (p z₁).re ≤ 0) :
    ∃ r₀ : ℝ, ∃ z₀ : ℂ, 0 < r₀ ∧ r₀ < 1 ∧ ‖z₀‖ = r₀ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₀, 0 ≤ (p z).re) ∧ (p z₀).re = 0 := by
  let S : Set ℝ := {r : ℝ | r ∈ Set.Ioo 0 1 ∧ ∃ z ∈ Metric.closedBall (0 : ℂ) r, (p z).re ≤ 0}
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₁_pos : 0 < ‖z₁‖ := by
    by_contra hle
    have hz0 : z₁ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg z₁))
    rw [hz0, hp0, Complex.one_re] at hz₁_re; linarith
  have hS_ne : S.Nonempty :=
    ⟨‖z₁‖, ⟨hz₁_pos, hz₁_lt⟩, z₁, mem_closedBall_zero_iff.mpr le_rfl, hz₁_re⟩
  have h0_cont : ContinuousAt (fun z ↦ (p z).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      ((hp.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt)
  have h0_pos : 0 < (p 0).re := by simp [hp0]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (h0_cont.eventually (Ioi_mem_nhds h0_pos))
  let δ₁ : ℝ := min (1 / 2) (δ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (half_pos hδ_pos)
  have hδ₁_lb : ∀ r ∈ S, δ₁ ≤ r := by
    rintro r ⟨_, z, hz_cb, hz_le⟩
    by_contra hlt; push Not at hlt
    have hpos : 0 < (p z).re := hδ_ball (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz_cb).trans_lt
        (hlt.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le))))
    linarith
  let r₀ : ℝ := sInf S
  have hr₀_pos : 0 < r₀ := hδ₁_pos.trans_le (le_csInf hS_ne hδ₁_lb)
  have hr₀_le_z₁ : r₀ ≤ ‖z₁‖ := csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩
    ⟨⟨hz₁_pos, hz₁_lt⟩, z₁, mem_closedBall_zero_iff.mpr le_rfl, hz₁_re⟩
  have hr₀_lt : r₀ < 1 := hr₀_le_z₁.trans_lt hz₁_lt
  have hball_pos : ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < (p z).re := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact h0_pos
    · have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let r' : ℝ := (‖z‖ + r₀) / 2
      have hr'_not_S : r' ∉ S := fun hm ↦
        not_le_of_gt (by dsimp [r']; linarith : r' < r₀) (csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩ hm)
      by_contra hle; push Not at hle
      exact hr'_not_S ⟨⟨by dsimp [r']; linarith [norm_nonneg z], by dsimp [r']; linarith⟩, z,
        mem_closedBall_zero_iff.mpr (by dsimp [r']; linarith), hle⟩
  have hcb_nonneg : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, 0 ≤ (p z).re := fun z hz ↦ by
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) r₀) := by rwa [closure_ball (0 : ℂ) hr₀_pos.ne']
    have : (𝓝[Metric.ball (0 : ℂ) r₀] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have hz_b1 : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt hz
    have hcont : ContinuousAt (fun w ↦ (p w).re) z :=
      Complex.continuous_re.continuousAt.comp
        ((hp.differentiableAt (isOpen_ball.mem_nhds hz_b1)).continuousAt)
    exact ge_of_tendsto hcont.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hball_pos w hw).le)
  have hex_z₀ : ∃ z₀ ∈ Metric.closedBall (0 : ℂ) r₀, (p z₀).re ≤ 0 := by
    by_cases heq : r₀ = ‖z₁‖
    · exact ⟨z₁, mem_closedBall_zero_iff.mpr heq.ge, hz₁_re⟩
    · have hlt_z₁ : r₀ < ‖z₁‖ := lt_of_le_of_ne hr₀_le_z₁ heq
      have hex_seq : ∀ n : ℕ, ∃ w ∈ Metric.closedBall (0 : ℂ) ‖z₁‖,
          ‖w‖ ≤ r₀ + 1 / ((n : ℝ) + 1) ∧ (p w).re ≤ 0 := fun n ↦ by
        have hinv_pos : 0 < 1 / ((n : ℝ) + 1) :=
          one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hlt_n : r₀ < min ‖z₁‖ (r₀ + 1 / ((n : ℝ) + 1)) :=
          lt_min hlt_z₁ (lt_add_of_pos_right r₀ hinv_pos)
        obtain ⟨r, ⟨_, z, hz_cb, hz_le⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_n
        have hzn : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz_cb
        exact ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans (hr_lt.le.trans (min_le_left _ _))),
          hzn.trans (hr_lt.le.trans (min_le_right _ _)), hz_le⟩
      choose w hw_cb hw_norm hw_re using hex_seq
      obtain ⟨z₀, hz₀_cb, subseq, hsub_mono, hsub_tend⟩ :=
        (isCompact_closedBall (0 : ℂ) ‖z₁‖).tendsto_subseq hw_cb
      have htend_rhs :
          Tendsto (fun n : ℕ ↦ r₀ + 1 / (((subseq n : ℕ) : ℝ) + 1)) atTop (𝓝 r₀) := by
        simpa using (tendsto_const_nhds (x := r₀)).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsub_mono.tendsto_atTop)
      have hz₀_norm_le : ‖z₀‖ ≤ r₀ :=
        le_of_tendsto_of_tendsto hsub_tend.norm htend_rhs
          (Eventually.of_forall fun n ↦ hw_norm (subseq n))
      have hp_cont : ContinuousAt (fun u ↦ (p u).re) z₀ :=
        Complex.continuous_re.continuousAt.comp
          ((hp.differentiableAt
            (isOpen_ball.mem_nhds (closedBall_subset_ball hz₁_lt hz₀_cb))).continuousAt)
      exact ⟨z₀, mem_closedBall_zero_iff.mpr hz₀_norm_le,
        le_of_tendsto (hp_cont.tendsto.comp hsub_tend)
          (Eventually.of_forall fun n ↦ hw_re (subseq n))⟩
  obtain ⟨z₀, hz₀_cb, hz₀_re_le⟩ := hex_z₀
  have hz₀_re_eq : (p z₀).re = 0 := le_antisymm hz₀_re_le (hcb_nonneg z₀ hz₀_cb)
  refine ⟨r₀, z₀, hr₀_pos, hr₀_lt, le_antisymm (mem_closedBall_zero_iff.mp hz₀_cb) ?_,
    hcb_nonneg, hz₀_re_eq⟩
  by_contra hlt; push Not at hlt; linarith [hball_pos z₀ (mem_ball_zero_iff.mpr hlt)]

private lemma exists_radius_one_add_ne_zero {p : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (p z).re) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, p z + 1 ≠ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | p z + 1 ≠ 0}
  have hU_open : IsOpen U :=
    (hp.continuousOn.add continuousOn_const).isOpen_inter_preimage isOpen_ball isOpen_ne
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ U := fun z hz ↦
    ⟨closedBall_subset_ball hr1 hz, fun h0 ↦ by
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
      linarith [hre z hz]⟩
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hU_open hsub
  refine ⟨min ((r + 1) / 2) (r + δ), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < r + δ := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
  by_cases hzr : ‖z‖ ≤ r
  · exact (hsub (mem_closedBall_zero_iff.mpr hzr)).2
  · have hrz : r < ‖z‖ := lt_of_not_ge hzr
    have hz_pos : 0 < ‖z‖ := hr0.trans hrz
    let w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr0.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
    have hdist : dist z w < δ := by
      rw [dist_eq_norm, show z - w = ((1 - r / ‖z‖ : ℝ) : ℂ) * z by dsimp [w]; push_cast; ring,
        norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hz_pos).mpr hrz.le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
      linarith
    exact (hthick (mem_thickening_iff.mpr ⟨w, hw_cb, hdist⟩)).2

/-- **Second-order Miller–Mocanu boundary extraction lemma.** If `p` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `p 0 = 1` and `(p z₁).re ≤ 0` at some `z₁ ∈ Metric.ball (0 : ℂ) 1`,
then there exist `z₀ ∈ Metric.ball (0 : ℂ) 1` and real numbers `ρ, σ, μ, ν` such that
`p z₀ = Complex.I * ρ`, `z₀ * deriv p z₀ = σ`, `z₀ ^ 2 * deriv (deriv p) z₀ = μ + Complex.I * ν`,
`σ ≤ -(1 + ρ ^ 2) / 2`, and `σ + μ ≤ 0`. -/
theorem exists_imaginary_point_of_re_le_zero {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hex : ∃ z₁ ∈ Metric.ball (0 : ℂ) 1, (p z₁).re ≤ 0) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ∃ ρ σ μ ν : ℝ,
      p z₀ = Complex.I * (ρ : ℂ) ∧ z₀ * deriv p z₀ = (σ : ℂ) ∧
      z₀ ^ 2 * deriv (deriv p) z₀ = (μ : ℂ) + Complex.I * (ν : ℂ) ∧
      σ ≤ -(1 + ρ ^ 2) / 2 ∧ σ + μ ≤ 0 := by
  obtain ⟨z₁, hz₁, hz₁_re⟩ := hex
  obtain ⟨r₀, z₀, hr₀_pos, hr₀_lt, hz₀_norm, hcb_nonneg, hz₀_re⟩ :=
    exists_first_exit_imaginary hp hp0 hz₁ hz₁_re
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz₀_norm]; exact hr₀_lt
  obtain ⟨R, hrR, hR1, hden⟩ := exists_radius_one_add_ne_zero hr₀_pos hr₀_lt hp hcb_nonneg
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + 1)
  have hp_R : DifferentiableOn ℂ p (Metric.ball 0 R) := hp.mono (ball_subset_ball hR1.le)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
    (hp_R.sub (differentiableOn_const 1)).div (hp_R.add (differentiableOn_const 1)) hden
  have hsq_diff : ∀ w : ℂ, Complex.normSq (w + 1) - Complex.normSq (w - 1) = 4 * w.re := fun _ ↦ by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.add_im, Complex.sub_im, Complex.one_im]; ring
  have hω_norm_le : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖ω z‖ ≤ 1 := fun z hz ↦ by
    have hns_le : ‖p z - 1‖ ^ 2 ≤ ‖p z + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith [hsq_diff (p z), hcb_nonneg z hz]
    rw [norm_div]
    exact div_le_one_of_le₀ (by nlinarith [norm_nonneg (p z - 1), norm_nonneg (p z + 1)])
      (norm_nonneg _)
  have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr hz₀_norm.le
  have hz₀_R : z₀ ∈ Metric.ball (0 : ℂ) R := closedBall_subset_ball hrR hz₀_cb
  have hden_z₀ : p z₀ + 1 ≠ 0 := hden z₀ hz₀_R
  have hωz₀_norm : ‖ω z₀‖ = 1 := by
    have hns_eq : ‖p z₀ + 1‖ ^ 2 = ‖p z₀ - 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith [hsq_diff (p z₀), hz₀_re]
    have hnorm_eq : ‖p z₀ + 1‖ = ‖p z₀ - 1‖ := by
      nlinarith [norm_nonneg (p z₀ + 1), norm_nonneg (p z₀ - 1)]
    rw [norm_div, ← hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_z₀)]
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨k, hk1, hk_eq, hk2⟩ := jacks_lemma_second_order hr₀_pos hrR hω_diff (by simp [ω, hp0])
    hz₀_norm (fun z hz ↦ (hω_norm_le z hz).trans_eq hωz₀_norm.symm) hωz₀_ne
  let ρ : ℝ := (p z₀).im
  have hp_z₀_eq : p z₀ = Complex.I * (ρ : ℂ) := by
    have h := (Complex.re_add_im (p z₀)).symm; rw [hz₀_re] at h; simpa [ρ, mul_comm] using h
  have h1_sub_ω : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - ω z = 2 / (p z + 1) := fun z hz ↦ by
    dsimp [ω]; field_simp [hden z hz]; ring
  have h1_sub_ω_ne : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - ω z ≠ 0 := fun z hz ↦ by
    rw [h1_sub_ω z hz]; exact div_ne_zero two_ne_zero (hden z hz)
  have hp_from_ω : ∀ z ∈ Metric.ball (0 : ℂ) R, p z = -1 + 2 / (1 - ω z) := fun z hz ↦ by
    rw [h1_sub_ω z hz]; field_simp [hden z hz]; ring
  have hdp_on : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt p (2 * deriv ω z / (1 - ω z) ^ 2) z := fun z hz ↦ by
    have hω_at := (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hne := h1_sub_ω_ne z hz
    exact ((((hasDerivAt_const z (2 : ℂ)).div (hω_at.const_sub 1) hne).const_add (-1)).congr_deriv
      (by field_simp [hne]; ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hp_from_ω)
  have hddp_z₀ : HasDerivAt (deriv p)
      (2 * deriv (deriv ω) z₀ / (1 - ω z₀) ^ 2 + 4 * (deriv ω z₀) ^ 2 / (1 - ω z₀) ^ 3) z₀ := by
    have hω_at := (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_R)).hasDerivAt
    have hω'_at :=
      ((hω_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz₀_R)).hasDerivAt
    have hd_sq : HasDerivAt (fun z ↦ (1 - ω z) ^ 2) (2 * (1 - ω z₀) * -deriv ω z₀) z₀ := by
      simpa using ((hω_at.const_sub 1).fun_pow 2)
    have h1z₀ := h1_sub_ω_ne z₀ hz₀_R
    exact (((hω'_at.const_mul 2).div hd_sq (pow_ne_zero 2 h1z₀)).congr_deriv
      (by field_simp [h1z₀]; ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_R) fun z hz ↦ (hdp_on z hz).deriv)
  have hfac_ω : 2 * ω z₀ / (1 - ω z₀) ^ 2 = -(((1 + ρ ^ 2) / 2 : ℝ) : ℂ) := by
    rw [h1_sub_ω z₀ hz₀_R]; dsimp only [ω]; field_simp [hden_z₀]; rw [hp_z₀_eq]
    push_cast; linear_combination ((ρ : ℂ) ^ 2) * Complex.I_sq
  have hratio_ω : 2 * ω z₀ / (1 - ω z₀) = Complex.I * (ρ : ℂ) - 1 := by
    rw [h1_sub_ω z₀ hz₀_R]; dsimp only [ω]; field_simp [hden_z₀]; rw [hp_z₀_eq]
  have hzω' : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hωz₀_ne).mp hk_eq
  let σ : ℝ := -k * (1 + ρ ^ 2) / 2
  have h1z₀ := h1_sub_ω_ne z₀ hz₀_R
  have hzp'_eq : z₀ * deriv p z₀ = (σ : ℂ) := by
    rw [(hdp_on z₀ hz₀_R).deriv,
      show z₀ * (2 * deriv ω z₀ / (1 - ω z₀) ^ 2) =
        ((z₀ * deriv ω z₀) / ω z₀) * (2 * ω z₀ / (1 - ω z₀) ^ 2) by field_simp [hωz₀_ne, h1z₀],
      hzω', mul_div_cancel_right₀ _ hωz₀_ne, hfac_ω]
    dsimp only [σ]; push_cast; ring
  let w₂ : ℂ := z₀ ^ 2 * deriv (deriv p) z₀
  let μ : ℝ := w₂.re
  let ν : ℝ := w₂.im
  have hw₂_eq : z₀ ^ 2 * deriv (deriv p) z₀ = (μ : ℂ) + Complex.I * (ν : ℂ) := by
    simpa [w₂, μ, ν, mul_comm Complex.I] using (Complex.re_add_im w₂).symm
  have halg_jet : ∀ w₀ d₁ d₂ : ℂ, w₀ ≠ 0 → 1 - w₀ ≠ 0 → z₀ * d₁ = (k : ℂ) * w₀ →
      z₀ * (2 * d₁ / (1 - w₀) ^ 2) +
        z₀ ^ 2 * (2 * d₂ / (1 - w₀) ^ 2 + 4 * d₁ ^ 2 / (1 - w₀) ^ 3) =
        (2 * w₀ / (1 - w₀) ^ 2) *
          (z₀ ^ 2 * d₂ / w₀ + (k : ℂ) ^ 2 * (2 * w₀ / (1 - w₀)) + (k : ℂ)) := by
    intro w₀ d₁ d₂ hw₀_ne hw₀_one hzd₁
    have hzd₁_sq : z₀ ^ 2 * d₁ ^ 2 = (k : ℂ) ^ 2 * w₀ ^ 2 := by
      linear_combination (z₀ * d₁ + (k : ℂ) * w₀) * hzd₁
    field_simp [hw₀_ne, hw₀_one]
    linear_combination 4 * hzd₁_sq + 2 * (1 - w₀) * hzd₁
  have hsum_eq : z₀ * deriv p z₀ + z₀ ^ 2 * deriv (deriv p) z₀ =
      -(((1 + ρ ^ 2) / 2 : ℝ) : ℂ) *
        (z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀ +
          (k : ℂ) ^ 2 * (Complex.I * (ρ : ℂ) - 1) + (k : ℂ)) := by
    rw [(hdp_on z₀ hz₀_R).deriv, hddp_z₀.deriv,
      halg_jet (ω z₀) (deriv ω z₀) (deriv (deriv ω) z₀) hωz₀_ne h1z₀ hzω', hfac_ω, hratio_ω]
  have hσμ_le : σ + μ ≤ 0 := by
    have hre_sum : (z₀ * deriv p z₀ + z₀ ^ 2 * deriv (deriv p) z₀).re = σ + μ := by
      rw [hzp'_eq, hw₂_eq]; simp [Complex.add_re, Complex.mul_re]
    rw [← hre_sum, hsum_eq, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    have hinner_re : (z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀ +
        (k : ℂ) ^ 2 * (Complex.I * (ρ : ℂ) - 1) + (k : ℂ)).re =
          (z₀ ^ 2 * deriv (deriv ω) z₀ / ω z₀).re - k * (k - 1) := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
      rw [show ((k : ℂ) ^ 2).re = k ^ 2 by norm_cast, show ((k : ℂ) ^ 2).im = 0 by norm_cast]; ring
    rw [hinner_re]; nlinarith [sq_nonneg ρ]
  exact ⟨z₀, hz₀_ball, ρ, σ, μ, ν, hp_z₀_eq, hzp'_eq, hw₂_eq,
    by dsimp only [σ]; nlinarith [sq_nonneg ρ], hσμ_le⟩

/-- **First-order Miller–Mocanu differential subordination lemma.** Let `Ω : Set ℂ` and
`Ψ : ℂ → ℂ → ℂ → ℂ` satisfy `Ψ (I * ρ) σ z ∉ Ω` whenever `z ∈ Metric.ball (0 : ℂ) 1`, `ρ : ℝ`, and
`σ ≤ -(1 + ρ ^ 2) / 2`. If `p` is holomorphic on `Metric.ball (0 : ℂ) 1` with `p 0 = 1` and
`Ψ (p z) (z * deriv p z) z ∈ Ω` for all `z ∈ Metric.ball (0 : ℂ) 1`, then `0 < (p z).re` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem miller_mocanu_first_order {Ω : Set ℂ} {Ψ : ℂ → ℂ → ℂ → ℂ} {p : ℂ → ℂ}
    (hΨ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ρ σ : ℝ,
      σ ≤ -(1 + ρ ^ 2) / 2 → Ψ (Complex.I * (ρ : ℂ)) (σ : ℂ) z ∉ Ω)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, Ψ (p z) (z * deriv p z) z ∈ Ω) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  intro z hz
  by_contra hle; push Not at hle
  obtain ⟨z₀, hz₀, ρ, σ, _, _, hpz₀, hzp', _, hσ, _⟩ :=
    exists_imaginary_point_of_re_le_zero hp hp0 ⟨z, hz, hle⟩
  have hmem := hin z₀ hz₀
  rw [hpz₀, hzp'] at hmem
  exact hΨ z₀ hz₀ ρ σ hσ hmem

/-- **Second-order Miller–Mocanu differential subordination lemma.** Let `Ω : Set ℂ` and
`Ψ : ℂ → ℂ → ℂ → ℂ → ℂ` satisfy `Ψ (I * ρ) σ (μ + I * ν) z ∉ Ω` whenever
`z ∈ Metric.ball (0 : ℂ) 1`, `ρ σ μ ν : ℝ`, `σ + μ ≤ 0`, and `σ ≤ -(1 + ρ ^ 2) / 2`. If `p` is
holomorphic on `Metric.ball (0 : ℂ) 1` with `p 0 = 1` and
`Ψ (p z) (z * deriv p z) (z ^ 2 * deriv (deriv p) z) z ∈ Ω` for all `z ∈ Metric.ball (0 : ℂ) 1`,
then `0 < (p z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem miller_mocanu_second_order {Ω : Set ℂ} {Ψ : ℂ → ℂ → ℂ → ℂ → ℂ} {p : ℂ → ℂ}
    (hΨ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ρ σ μ ν : ℝ,
      σ + μ ≤ 0 → σ ≤ -(1 + ρ ^ 2) / 2 →
        Ψ (Complex.I * (ρ : ℂ)) (σ : ℂ) ((μ : ℂ) + Complex.I * (ν : ℂ)) z ∉ Ω)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hin : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Ψ (p z) (z * deriv p z) (z ^ 2 * deriv (deriv p) z) z ∈ Ω) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  intro z hz
  by_contra hle; push Not at hle
  obtain ⟨z₀, hz₀, ρ, σ, μ, ν, hpz₀, hzp', hzp'', hσ, hσμ⟩ :=
    exists_imaginary_point_of_re_le_zero hp hp0 ⟨z, hz, hle⟩
  have hmem := hin z₀ hz₀
  rw [hpz₀, hzp', hzp''] at hmem
  exact hΨ z₀ hz₀ ρ σ μ ν hσμ hσ hmem

end MillerMocanu

end Papers.arxiv_1506_03138
