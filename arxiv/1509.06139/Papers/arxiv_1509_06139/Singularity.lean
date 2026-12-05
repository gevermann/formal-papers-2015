module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Gittenberger, Zbigniew
   Gołębiewski, "On the number of lambda terms with prescribed size of their De Bruijn
   representation", arXiv:1509.06139 (v1), https://arxiv.org/abs/1509.06139. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_06139.LInfConvergence

import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Analytic Continuation of `L_∞(z)` and Proposition 1

This module constructs the analytic continuation `lInfFun w` of `(lInfSeries w).evalAt` to a
rescaled `Δ`-domain around `rho w` (Proposition 1 and Corollary 1 in Section 2 of
`arXiv:1509.06139v1`):

1. **Glued square root of the discriminant**: local positive real part near `rho w`, uniform
   positivity of `Re(1 - F(z))` away from `rho w` on a rescaled `Δ`-domain, and branch-cut
   gluing across `ball (rho w) ε`.
2. **Holomorphic continuation `lInfFun w`**: agrees with `(lInfSeries w).evalAt` on
   `ball 0 (rho w)` and satisfies Equation (2) throughout `rescaledDeltaDomain (rho w) φ R`.
3. **Proposition 1 & Corollary 1**: `lInfFun_hasHalfExp` (`HasHalfExp` with `aInf w > 0` and
   `bInf w < 0`) and `lInfCount_asymp` (`[z^n] L_∞(z) ~ (-b_∞ / (2 √π)) n^{-3/2} ρ^{-n}`).

## Source correspondence

- Equation (2) continuation, Proposition 1, and Equation (3)
  (`arxiv_ver.tex:198-225`).
- Corollary 1 `[z^n] L_∞(z) ~ (-b_∞ / (2 √π)) ρ^{-n} n^{-3/2}` (`arxiv_ver.tex:227-230`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

private lemma disc_re_gt_zero_near_rho (w : SizeWeights) [hw : IsAdmissible w] :
    ∃ ε > 0, (rho w + ε < 1) ∧ ε < rho w ∧
      (∀ z ∈ Metric.ball (rho w : ℂ) ε, 0 < (1 - z ^ w.c).re ∧
        0 < (Complex.simpleZeroQuotient (charPolyC w) (rho w : ℂ) z / (1 - z ^ w.b)).re ∧
        0 < (Complex.simpleZeroQuotient (charPolyC w) (rho w : ℂ) z /
          ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2)).re ∧
        0 < ((1 - z ^ w.c) *
          (Complex.simpleZeroQuotient (charPolyC w) (rho w : ℂ) z /
            ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2)) ^ (1 / 2 : ℂ)).re) := by
  let Q := Complex.simpleZeroQuotient (charPolyC w) (rho w : ℂ)
  let P₁ : ℂ → ℂ := fun z ↦ 1 - z ^ w.c
  let P₂ : ℂ → ℂ := fun z ↦ Q z / (1 - z ^ w.b)
  let P₃ : ℂ → ℂ := fun z ↦ Q z / ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2)
  let P₄ : ℂ → ℂ := fun z ↦ P₁ z * (P₃ z) ^ (1 / 2 : ℂ)
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hρ_ne : (rho w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    Complex.differentiableOn_simpleZeroQuotient
      (by rw [show charPolyC w = fun z : ℂ ↦
            (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * z ^ (w.a + w.d) from
            funext (charPolyC_def w)]; fun_prop)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1) hρ_ne
      (by simp [charPoly_rho w])
  have hQ_cont : ContinuousAt Q (rho w : ℂ) :=
    hQ_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1))
  have h1b_pos : 0 < 1 - (rho w) ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))
  have h1c_pos : 0 < 1 - (rho w) ^ w.c :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.abs_pos))
  have hQρ_pos : 0 < (Q (rho w : ℂ)).re := by
    have hself : Q (rho w : ℂ) = -(rho w : ℂ) * deriv (charPolyC w) (rho w : ℂ) :=
      Complex.simpleZeroQuotient_self (charPolyC w) (rho w : ℂ)
    rw [hself, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hr0 (deriv_charPolyC_rho_neg w))
  have h1b_cont : ContinuousAt (fun z : ℂ ↦ 1 - z ^ w.b) (rho w : ℂ) := by fun_prop
  have h1c_cont : ContinuousAt P₁ (rho w : ℂ) := by unfold P₁; fun_prop
  have h1b_c_ne : 1 - (rho w : ℂ) ^ w.b ≠ 0 := by exact_mod_cast h1b_pos.ne'
  have h1c_c_ne : 1 - (rho w : ℂ) ^ w.c ≠ 0 := by exact_mod_cast h1c_pos.ne'
  have hP₂_cont : ContinuousAt P₂ (rho w : ℂ) := hQ_cont.div h1b_cont h1b_c_ne
  have hP₃_cont : ContinuousAt P₃ (rho w : ℂ) :=
    hQ_cont.div (h1b_cont.mul (h1c_cont.pow 2)) (mul_ne_zero h1b_c_ne (pow_ne_zero 2 h1c_c_ne))
  have hP₁_re : 0 < (P₁ (rho w : ℂ)).re := by
    have hP₁_eq : P₁ (rho w : ℂ) = ((1 - (rho w) ^ w.c : ℝ) : ℂ) := by push_cast [P₁]; rfl
    rw [hP₁_eq, Complex.ofReal_re]
    exact h1c_pos
  have hP₂_re : 0 < (P₂ (rho w : ℂ)).re := by
    have hcast : (1 - (rho w : ℂ) ^ w.b) = ((1 - (rho w) ^ w.b : ℝ) : ℂ) := by push_cast; rfl
    change 0 < (Q (rho w : ℂ) / (1 - (rho w : ℂ) ^ w.b)).re
    rw [hcast, Complex.div_ofReal_re]
    exact div_pos hQρ_pos h1b_pos
  have hP₃_re : 0 < (P₃ (rho w : ℂ)).re := by
    have hcast : (1 - (rho w : ℂ) ^ w.b) * (1 - (rho w : ℂ) ^ w.c) ^ 2 =
        (((1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    change 0 < (Q (rho w : ℂ) / ((1 - (rho w : ℂ) ^ w.b) * (1 - (rho w : ℂ) ^ w.c) ^ 2)).re
    rw [hcast, Complex.div_ofReal_re]
    exact div_pos hQρ_pos (mul_pos h1b_pos (sq_pos_of_pos h1c_pos))
  have hP₃_diffAt : DifferentiableAt ℂ P₃ (rho w : ℂ) :=
    ((hQ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1))).div
      ((differentiableAt_const _ |>.sub (differentiableAt_id.pow _)).mul
        ((differentiableAt_const _ |>.sub (differentiableAt_id.pow _)).pow 2))
      (mul_ne_zero h1b_c_ne (pow_ne_zero 2 h1c_c_ne)))
  have hP₄_cont : ContinuousAt P₄ (rho w : ℂ) :=
    h1c_cont.mul (hP₃_diffAt.cpow_const (Or.inl hP₃_re)).continuousAt
  have hP₄_re : 0 < (P₄ (rho w : ℂ)).re := by
    have hP₁_eq : P₁ (rho w : ℂ) = ((1 - (rho w) ^ w.c : ℝ) : ℂ) := by push_cast [P₁]; rfl
    have hsqrt_re : 0 < ((P₃ (rho w : ℂ)) ^ (1 / 2 : ℂ)).re :=
      re_cpow_half_pos_of_mem_slitPlane (Or.inl hP₃_re)
    change 0 < (P₁ (rho w : ℂ) * (P₃ (rho w : ℂ)) ^ (1 / 2 : ℂ)).re
    rw [hP₁_eq, Complex.re_ofReal_mul]
    exact mul_pos h1c_pos hsqrt_re
  have hev₁ : ∀ᶠ z in 𝓝 (rho w : ℂ), 0 < (P₁ z).re :=
    (Complex.continuous_re.continuousAt.comp h1c_cont).eventually (Ioi_mem_nhds hP₁_re)
  have hev₂ : ∀ᶠ z in 𝓝 (rho w : ℂ), 0 < (P₂ z).re :=
    (Complex.continuous_re.continuousAt.comp hP₂_cont).eventually (Ioi_mem_nhds hP₂_re)
  have hev₃ : ∀ᶠ z in 𝓝 (rho w : ℂ), 0 < (P₃ z).re :=
    (Complex.continuous_re.continuousAt.comp hP₃_cont).eventually (Ioi_mem_nhds hP₃_re)
  have hev₄ : ∀ᶠ z in 𝓝 (rho w : ℂ), 0 < (P₄ z).re :=
    (Complex.continuous_re.continuousAt.comp hP₄_cont).eventually (Ioi_mem_nhds hP₄_re)
  obtain ⟨ε₀, hε₀, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hev₁.and (hev₂.and (hev₃.and hev₄)))
  let ε := min ε₀ (min ((1 - rho w) / 2) (rho w / 2))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min (half_pos (sub_pos.mpr hr1)) (half_pos hr0))
  have hερ1 : rho w + ε < 1 := by
    have h1 : ε ≤ (1 - rho w) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_lt : ε < rho w := by
    have h1 : ε ≤ rho w / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  exact ⟨ε, hε_pos, hερ1, hε_lt, fun z hz ↦ hball z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩

private lemma exists_deltaDomain_one_sub_F_re_pos (w : SizeWeights) [hw : IsAdmissible w]
    {ε : ℝ} (hε : 0 < ε) (hερ : rho w + ε < 1) (hεr : ε < rho w) :
    ∃ R > 1, (rho w * R < 1) ∧
      ∀ z : ℂ, ‖z‖ < rho w * R → ε / 2 ≤ ‖z - (rho w : ℂ)‖ →
        0 < (1 - (charRatioSeries w).evalAt z).re := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) (rho w) \ Metric.ball (rho w : ℂ) (ε / 4)
  have hK_compact : IsCompact K := (isCompact_closedBall 0 (rho w)).diff Metric.isOpen_ball
  have hcont_re : ContinuousOn (fun z : ℂ ↦ (1 - (charRatioSeries w).evalAt z).re)
      (Metric.ball (0 : ℂ) 1) := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - (charRatioSeries w).evalAt z)
        (Metric.ball (0 : ℂ) 1) := by
      have hrat : DifferentiableOn ℂ
          (fun z : ℂ ↦ 4 * z ^ (w.a + w.d) / ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2))
          (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hx
        have h1b : 1 - x ^ w.b ≠ 0 := fun h0 ↦ by
          have : ‖x‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
          linarith [pow_lt_one₀ (norm_nonneg x) hx (Nat.ne_of_gt hw.succ_pos)]
        have h1c : 1 - x ^ w.c ≠ 0 := fun h0 ↦ by
          have : ‖x‖ ^ w.c = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
          linarith [pow_lt_one₀ (norm_nonneg x) hx (Nat.ne_of_gt hw.abs_pos)]
        have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * z ^ (w.a + w.d)) x := by fun_prop
        have hden : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2) x := by
          fun_prop
        exact (hnum.div hden (mul_ne_zero h1b (pow_ne_zero 2 h1c))).differentiableWithinAt
      have hsub : DifferentiableOn ℂ (fun z : ℂ ↦ (charRatioSeries w).evalAt z)
          (Metric.ball (0 : ℂ) 1) :=
        hrat.congr fun x hx ↦ evalAt_charRatioSeries w (by simpa [dist_zero_right] using hx)
      exact (differentiableOn_const (1 : ℂ)).sub hsub
    exact Complex.continuous_re.comp_continuousOn hdiff.continuousOn
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hz_le : ‖z‖ ≤ rho w := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz.1
    exact hz_le.trans_lt (rho_lt_one w)
  have hK_open_pos : ∀ z ∈ K, 0 < (1 - (charRatioSeries w).evalAt z).re := fun z hz ↦
    one_sub_evalAt_charRatioSeries_re_pos w (by simpa [dist_zero_right] using hz.1) fun hzeq ↦
      hz.2 (hzeq ▸ Metric.mem_ball_self (by positivity))
  have hU_open : IsOpen {z : ℂ | z ∈ Metric.ball 0 1 ∧
      0 < (1 - (charRatioSeries w).evalAt z).re} :=
    hcont_re.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  have hK_sub_U : K ⊆ {z : ℂ | z ∈ Metric.ball 0 1 ∧
      0 < (1 - (charRatioSeries w).evalAt z).re} :=
    fun z hz ↦ ⟨hK_sub hz, hK_open_pos z hz⟩
  have hKne : K.Nonempty := by
    refine ⟨-(rho w : ℂ), ⟨by simp [dist_zero_right, Real.norm_of_nonneg (rho_pos w).le], ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, show -(rho w : ℂ) - (rho w : ℂ) = ((-2 * rho w : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [rho_pos w])]
    linarith
  obtain ⟨δ, hδ, hthick⟩ := hK_compact.exists_thickening_subset_open hU_open hK_sub_U
  let δ' := min δ (min ((1 - rho w) / 2) (ε / 8))
  have hδ' : 0 < δ' := lt_min hδ (lt_min (half_pos (sub_pos.mpr (rho_lt_one w))) (by positivity))
  let R := 1 + δ' / (2 * rho w)
  have hR1 : 1 < R := lt_add_of_pos_right 1 (div_pos hδ' (mul_pos zero_lt_two (rho_pos w)))
  have hR_lt1 : rho w * R < 1 := by
    have h1 : rho w * R = rho w + δ' / 2 := by
      dsimp only [R]; field_simp [(rho_pos w).ne']
    linarith [min_le_right δ (min ((1 - rho w) / 2) (ε / 8)),
      min_le_left ((1 - rho w) / 2) (ε / 8)]
  refine ⟨R, hR1, hR_lt1, fun z hz_norm hz_dist ↦ ?_⟩
  rcases le_or_gt ‖z‖ (rho w) with hle | hgt
  · exact one_sub_evalAt_charRatioSeries_re_pos w hle fun heq ↦ by
      rw [heq, sub_self, norm_zero] at hz_dist; linarith
  · let z₀ : ℂ := ((rho w / ‖z‖ : ℝ) : ℂ) * z
    have hz0_norm : ‖z₀‖ = rho w := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (rho_pos w).le (norm_nonneg z)),
        div_mul_cancel₀ _ (by linarith [rho_pos w])]
    have hz0_dist : dist z z₀ < δ' := by
      have hdiff : z - z₀ = ((1 - rho w / ‖z‖ : ℝ) : ℂ) * z := by push_cast [z₀]; ring
      rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hgt.le (norm_nonneg z))),
        sub_mul, one_mul, div_mul_cancel₀ _ (by linarith [rho_pos w])]
      have : rho w * R = rho w + δ' / 2 := by
        dsimp only [R]; field_simp [(rho_pos w).ne']
      linarith
    rcases lt_or_ge (‖z₀ - (rho w : ℂ)‖) (ε / 4) with hlt0 | hge0
    · exfalso
      have htri : ‖z - (rho w : ℂ)‖ ≤ ‖z - z₀‖ + ‖z₀ - (rho w : ℂ)‖ := by
        calc ‖z - (rho w : ℂ)‖ = ‖(z - z₀) + (z₀ - (rho w : ℂ))‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀ - (rho w : ℂ)‖ := norm_add_le _ _
      have hδ'_le : δ' ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : ‖z - z₀‖ < ε / 8 := lt_of_lt_of_le (by simpa [dist_eq_norm] using hz0_dist) hδ'_le
      linarith
    · have hz0_K : z₀ ∈ K := ⟨by simpa [dist_zero_right] using hz0_norm.le,
        by simpa [dist_eq_norm] using hge0⟩
      have hz_mem : z ∈ Metric.thickening δ K :=
        Metric.mem_thickening_iff.mpr ⟨z₀, hz0_K, lt_of_lt_of_le hz0_dist (min_le_left _ _)⟩
      exact (hthick hz_mem).2

private lemma cpow_half_mul_of_re_pos {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Complex.slitPlane) (hw₂ : 0 < w₂.re)
    (hprod : 0 < (w₁ * w₂).re) :
    (w₁ * w₂) ^ (1 / 2 : ℂ) = w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ) := by
  have hw₁_ne : w₁ ≠ 0 := Complex.slitPlane_ne_zero hw₁
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ by simp [h0] at hw₂
  have harg1_gt : -Real.pi < w₁.arg := Complex.neg_pi_lt_arg w₁
  have harg1_lt : w₁.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w₁) (Complex.mem_slitPlane_iff_arg.mp hw₁).1
  have harg2_abs : |w₂.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₂)
  have harg2_gt : -(Real.pi / 2) < w₂.arg := (abs_lt.mp harg2_abs).1
  have harg2_lt : w₂.arg < Real.pi / 2 := (abs_lt.mp harg2_abs).2
  have hpolar : w₁ * w₂ =
      ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) * Complex.exp (((w₁.arg + w₂.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w₁, ← Complex.norm_mul_exp_arg_mul_I w₂]
    push_cast
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    ring
  have hcos_pos : 0 < Real.cos (w₁.arg + w₂.arg) := by
    have hre : (w₁ * w₂).re = ‖w₁‖ * ‖w₂‖ * Real.cos (w₁.arg + w₂.arg) := by
      rw [hpolar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hnorm_pos : 0 < ‖w₁‖ * ‖w₂‖ := mul_pos (norm_pos_iff.mpr hw₁_ne) (norm_pos_iff.mpr hw₂_ne)
    nlinarith
  have hsum_abs : |w₁.arg + w₂.arg| < Real.pi / 2 := by
    rw [abs_lt]
    constructor
    · by_contra hle
      push Not at hle
      have hcos_le : Real.cos (w₁.arg + w₂.arg) ≤ 0 := by
        have := Real.cos_nonneg_of_mem_Icc
          (show w₁.arg + w₂.arg + Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
            ⟨by linarith, by linarith⟩)
        rw [Real.cos_add_pi] at this
        linarith
      linarith
    · by_contra hle
      push Not at hle
      have hcos_le : Real.cos (w₁.arg + w₂.arg) ≤ 0 := by
        have := Real.cos_nonneg_of_mem_Icc
          (show w₁.arg + w₂.arg - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
            ⟨by linarith, by linarith⟩)
        rw [Real.cos_sub_pi] at this
        linarith
      linarith
  let v := (w₁ * w₂) ^ (1 / 2 : ℂ)
  let u := w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ)
  have hv_sq : v ^ 2 = w₁ * w₂ := by
    have hcp := Complex.cpow_nat_mul (w₁ * w₂) 2 (1 / 2 : ℂ)
    simpa [v, sq] using hcp.symm
  have hu_sq : u ^ 2 = w₁ * w₂ := by
    have hcp1 := Complex.cpow_nat_mul w₁ 2 (1 / 2 : ℂ)
    have hcp2 := Complex.cpow_nat_mul w₂ 2 (1 / 2 : ℂ)
    have h1 : (w₁ ^ (1 / 2 : ℂ)) ^ 2 = w₁ := by simpa [sq] using hcp1.symm
    have h2 : (w₂ ^ (1 / 2 : ℂ)) ^ 2 = w₂ := by simpa [sq] using hcp2.symm
    calc u ^ 2 = (w₁ ^ (1 / 2 : ℂ)) ^ 2 * (w₂ ^ (1 / 2 : ℂ)) ^ 2 := by ring
      _ = w₁ * w₂ := by rw [h1, h2]
  have hv_re : 0 < v.re := re_cpow_half_pos_of_mem_slitPlane (Or.inl hprod)
  have hu_re : 0 < u.re := by
    have heq1 : w₁ ^ (1 / 2 : ℂ) = Complex.exp (Complex.log w₁ * (1 / 2 : ℂ)) :=
      Complex.cpow_def_of_ne_zero hw₁_ne _
    have heq2 : w₂ ^ (1 / 2 : ℂ) = Complex.exp (Complex.log w₂ * (1 / 2 : ℂ)) :=
      Complex.cpow_def_of_ne_zero hw₂_ne _
    have hprod_exp : u = Complex.exp ((Complex.log w₁ + Complex.log w₂) * (1 / 2 : ℂ)) := by
      rw [show u = w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ) from rfl, heq1, heq2, ← Complex.exp_add]
      congr 1; ring
    have him : ((Complex.log w₁ + Complex.log w₂) * (1 / 2 : ℂ)).im =
        (w₁.arg + w₂.arg) / 2 := by
      simp [Complex.log_im]; ring
    rw [hprod_exp, Complex.exp_re, him]
    have hbounds := abs_lt.mp hsum_abs
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hsum_ne : v + u ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at this; linarith
  have hmul0 : (v - u) * (v + u) = 0 := by linear_combination hv_sq - hu_sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hsum_ne)

private lemma exists_lInfContinuation (w : SizeWeights) [hw : IsAdmissible w] :
    ∃ (φ R : ℝ) (f : ℂ → ℂ),
      0 < φ ∧ φ < Real.pi / 2 ∧ 1 < R ∧ rho w * R < 1 ∧
      HasHalfExp (rho w) φ R f (aInf w) (bInf w) ∧
      Set.EqOn f (fun z : ℂ ↦ (lInfSeries w).evalAt z) (Metric.ball 0 (rho w)) ∧
      (∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) φ R,
        f z = z ^ w.a / (1 - z ^ w.b) + z ^ w.c * f z + z ^ w.d * (f z) ^ 2) := by
  classical
  obtain ⟨ε, hε_pos, hερ1, hερ_lt, hnear⟩ := disc_re_gt_zero_near_rho w
  obtain ⟨R, hR1, hR_lt1, hfar⟩ := exists_deltaDomain_one_sub_F_re_pos w hε_pos hερ1 hερ_lt
  let φ : ℝ := Real.pi / 4
  have hφ0 : 0 < φ := by positivity
  have hφπ : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hφπ' : φ < Real.pi := hφπ.trans (by linarith [Real.pi_pos])
  let Δ := Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) φ R
  have hΔ_lt1 : ∀ z ∈ Δ, ‖z‖ < 1 := fun z hz ↦ by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
      Combinatorics.Analytic.mem_deltaDomain_iff] at hz
    have hnorm : ‖z‖ = ‖z / (rho w : ℂ)‖ * rho w := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le,
        div_mul_cancel₀ _ (rho_pos w).ne']
    nlinarith [hz.1, rho_pos w]
  have hΔ_ltR : ∀ z ∈ Δ, ‖z‖ < rho w * R := fun z hz ↦ by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
      Combinatorics.Analytic.mem_deltaDomain_iff] at hz
    have hnorm : ‖z‖ = ‖z / (rho w : ℂ)‖ * rho w := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le,
        div_mul_cancel₀ _ (rho_pos w).ne']
    nlinarith [hz.1, rho_pos w]
  let Q := Complex.simpleZeroQuotient (charPolyC w) (rho w : ℂ)
  let P₂ : ℂ → ℂ := fun z ↦ Q z / (1 - z ^ w.b)
  let P₃ : ℂ → ℂ := fun z ↦ Q z / ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2)
  let sIn : ℂ → ℂ := fun z ↦ (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ) * (P₂ z) ^ (1 / 2 : ℂ)
  let sOut : ℂ → ℂ := fun z ↦ (1 - z ^ w.c) * (1 - (charRatioSeries w).evalAt z) ^ (1 / 2 : ℂ)
  let sqrtD : ℂ → ℂ := fun z ↦ if z ∈ Metric.ball (rho w : ℂ) ε then sIn z else sOut z
  have h1b_ne : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ^ w.b ≠ 0 := fun z hz h0 ↦ by
    have : ‖z‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt hw.succ_pos)]
  have h1c_ne : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ^ w.c ≠ 0 := fun z hz h0 ↦ by
    have : ‖z‖ ^ w.c = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt hw.abs_pos)]
  have h1c_re_pos : ∀ z : ℂ, ‖z‖ < 1 → 0 < (1 - z ^ w.c).re := fun z hz ↦ by
    have hlt : (z ^ w.c).re < 1 :=
      (Complex.re_le_norm (z ^ w.c)).trans_lt
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt hw.abs_pos))
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    Complex.differentiableOn_simpleZeroQuotient
      (by rw [show charPolyC w = fun z : ℂ ↦
            (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * z ^ (w.a + w.d) from
            funext (charPolyC_def w)]; fun_prop)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le] using rho_lt_one w)
      (Complex.ofReal_ne_zero.mpr (rho_pos w).ne') (by simp [charPoly_rho w])
  have hF_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - (charRatioSeries w).evalAt z)
      (Metric.ball (0 : ℂ) 1) := by
    have hrat : DifferentiableOn ℂ
        (fun z : ℂ ↦ 4 * z ^ (w.a + w.d) / ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2))
        (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * z ^ (w.a + w.d)) x := by fun_prop
      have hden : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2) x := by
        fun_prop
      exact (hnum.div hden
        (mul_ne_zero (h1b_ne x hx) (pow_ne_zero 2 (h1c_ne x hx)))).differentiableWithinAt
    have hsub : DifferentiableOn ℂ (fun z : ℂ ↦ (charRatioSeries w).evalAt z)
        (Metric.ball (0 : ℂ) 1) :=
      hrat.congr fun x hx ↦ evalAt_charRatioSeries w (by simpa [dist_zero_right] using hx)
    exact (differentiableOn_const (1 : ℂ)).sub hsub
  have hglue : ∀ z ∈ Δ ∩ Metric.ball (rho w : ℂ) ε, ε / 2 ≤ ‖z - (rho w : ℂ)‖ →
      sIn z = sOut z := by
    rintro z ⟨hzΔ, hzB⟩ hzdist
    have hz1 := hΔ_lt1 z hzΔ
    have hzR := hΔ_ltR z hzΔ
    have hslit := Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
      hφ0.le hzΔ
    have hnear_z := hnear z hzB
    have hfar_z := hfar z hzR hzdist
    have hF_fac : 1 - (charRatioSeries w).evalAt z = (1 - z / (rho w : ℂ)) * P₃ z := by
      rw [evalAt_charRatioSeries w hz1]
      have hsub_fac : (1 - z / (rho w : ℂ)) * Q z = charPolyC w z :=
        Complex.one_sub_div_mul_simpleZeroQuotient (Complex.ofReal_ne_zero.mpr (rho_pos w).ne')
          (by simp [charPoly_rho w])
      dsimp only [P₃]
      rw [← mul_div_assoc, hsub_fac, charPolyC_def]
      field_simp [h1b_ne z hz1, h1c_ne z hz1]
    have hsqrt_prod : (1 - (charRatioSeries w).evalAt z) ^ (1 / 2 : ℂ) =
        (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ) * (P₃ z) ^ (1 / 2 : ℂ) := by
      rw [hF_fac]
      exact cpow_half_mul_of_re_pos hslit hnear_z.2.2.1 (hF_fac ▸ hfar_z)
    have hP₂_fac : (1 - z ^ w.c) * (P₃ z) ^ (1 / 2 : ℂ) = (P₂ z) ^ (1 / 2 : ℂ) := by
      let u := (1 - z ^ w.c) * (P₃ z) ^ (1 / 2 : ℂ)
      let v := (P₂ z) ^ (1 / 2 : ℂ)
      have hu_sq : u ^ 2 = P₂ z := by
        have hcp := Complex.cpow_nat_mul (P₃ z) 2 (1 / 2 : ℂ)
        have h3 : ((P₃ z) ^ (1 / 2 : ℂ)) ^ 2 = P₃ z := by simpa [sq] using hcp.symm
        calc u ^ 2 = (1 - z ^ w.c) ^ 2 * ((P₃ z) ^ (1 / 2 : ℂ)) ^ 2 := by dsimp [u]; ring
          _ = (1 - z ^ w.c) ^ 2 * P₃ z := by rw [h3]
          _ = P₂ z := by dsimp [P₃, P₂]; field_simp [h1b_ne z hz1, h1c_ne z hz1]
      have hv_sq : v ^ 2 = P₂ z := by
        have hcp := Complex.cpow_nat_mul (P₂ z) 2 (1 / 2 : ℂ)
        simpa [v, sq] using hcp.symm
      have hu_re : 0 < u.re := hnear_z.2.2.2
      have hv_re : 0 < v.re := re_cpow_half_pos_of_mem_slitPlane (Or.inl hnear_z.2.1)
      have hsum_ne : u + v ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.zero_re] at this; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hu_sq - hv_sq :
        (u - v) * (u + v) = 0)).resolve_right hsum_ne)
    dsimp only [sOut, sIn]
    rw [hsqrt_prod, ← hP₂_fac]; ring
  have hsqrtD_sq : ∀ z ∈ Δ, sqrtD z ^ 2 =
      (1 - z ^ w.c) ^ 2 * (1 - (charRatioSeries w).evalAt z) := by
    intro z hzΔ
    have hz1 := hΔ_lt1 z hzΔ
    by_cases hzB : z ∈ Metric.ball (rho w : ℂ) ε
    · dsimp only [sqrtD]
      split_ifs
      dsimp only [sIn]
      have h1 := Complex.cpow_nat_mul (1 - z / (rho w : ℂ)) 2 (1 / 2 : ℂ)
      have h2 := Complex.cpow_nat_mul (P₂ z) 2 (1 / 2 : ℂ)
      have hs1 : ((1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = 1 - z / (rho w : ℂ) := by
        simpa [sq] using h1.symm
      have hs2 : ((P₂ z) ^ (1 / 2 : ℂ)) ^ 2 = P₂ z := by simpa [sq] using h2.symm
      have hsub_fac : (1 - z / (rho w : ℂ)) * Q z = charPolyC w z :=
        Complex.one_sub_div_mul_simpleZeroQuotient (Complex.ofReal_ne_zero.mpr (rho_pos w).ne')
          (by simp [charPoly_rho w])
      calc (((1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ) * (P₂ z) ^ (1 / 2 : ℂ)) ^ 2)
          = (1 - z / (rho w : ℂ)) * P₂ z := by rw [mul_pow, hs1, hs2]
        _ = charPolyC w z / (1 - z ^ w.b) := by
            dsimp [P₂]; rw [← mul_div_assoc, hsub_fac]
        _ = (1 - z ^ w.c) ^ 2 * (1 - (charRatioSeries w).evalAt z) := by
            rw [evalAt_charRatioSeries w hz1, charPolyC_def]
            field_simp [h1b_ne z hz1, h1c_ne z hz1]
    · dsimp only [sqrtD]
      split_ifs
      dsimp only [sOut]
      have h1 := Complex.cpow_nat_mul (1 - (charRatioSeries w).evalAt z) 2 (1 / 2 : ℂ)
      have hs1 : ((1 - (charRatioSeries w).evalAt z) ^ (1 / 2 : ℂ)) ^ 2 =
          1 - (charRatioSeries w).evalAt z := by simpa [sq] using h1.symm
      rw [mul_pow, hs1]
  have hsqrtD_ne : ∀ z ∈ Δ, sqrtD z ≠ 0 := by
    intro z hzΔ
    have hz1 := hΔ_lt1 z hzΔ
    have hzR := hΔ_ltR z hzΔ
    by_cases hzB : z ∈ Metric.ball (rho w : ℂ) ε
    · dsimp only [sqrtD]
      split_ifs
      dsimp only [sIn]
      have hne1 := Complex.slitPlane_ne_zero
        (Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0.le hzΔ)
      have hne2 := Complex.slitPlane_ne_zero (Or.inl (hnear z hzB).2.1)
      have hc1 : (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hne1]; exact Complex.exp_ne_zero _
      have hc2 : (P₂ z) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hne2]; exact Complex.exp_ne_zero _
      exact mul_ne_zero hc1 hc2
    · dsimp only [sqrtD]
      split_ifs
      dsimp only [sOut]
      have hdist : ε / 2 ≤ ‖z - (rho w : ℂ)‖ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hzB; linarith
      have hre2 := hfar z hzR hdist
      have hne1 : 1 - z ^ w.c ≠ 0 := fun h0 ↦ by
        have := h1c_re_pos z hz1; rw [h0, Complex.zero_re] at this; linarith
      have hne2 : 1 - (charRatioSeries w).evalAt z ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hre2; linarith
      have hc2 : (1 - (charRatioSeries w).evalAt z) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hne2]; exact Complex.exp_ne_zero _
      exact mul_ne_zero hne1 hc2
  have hsqrtD_diff : DifferentiableOn ℂ sqrtD Δ := by
    let U₁ : Set ℂ := Δ ∩ Metric.ball (rho w : ℂ) ε
    let U₂ : Set ℂ := Δ ∩ {z : ℂ | ε / 2 < ‖z - (rho w : ℂ)‖}
    have hΔ_open : IsOpen Δ := Combinatorics.Analytic.isOpen_rescaledDeltaDomain hφ0.le hφπ'
    have hU₁_open : IsOpen U₁ := hΔ_open.inter Metric.isOpen_ball
    have hU₂_open : IsOpen U₂ := hΔ_open.inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    have hsIn_diff : DifferentiableOn ℂ sIn U₁ := by
      have hd1 : DifferentiableOn ℂ (fun z ↦ (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ)) U₁ :=
        (differentiableOn_const _ |>.sub (differentiableOn_id.div_const _)).cpow_const
          fun z hz ↦ Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
            hφ0.le hz.1
      have hP₂_diff : DifferentiableOn ℂ P₂ U₁ :=
        (hQ_diff.mono fun z hz ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using hΔ_lt1 z hz.1).div
          (differentiableOn_const _ |>.sub (differentiableOn_id.pow _))
          fun z hz ↦ h1b_ne z (hΔ_lt1 z hz.1)
      have hd2 : DifferentiableOn ℂ (fun z ↦ (P₂ z) ^ (1 / 2 : ℂ)) U₁ :=
        hP₂_diff.cpow_const fun z hz ↦ Or.inl (hnear z hz.2).2.1
      exact hd1.mul hd2
    have hsOut_diff : DifferentiableOn ℂ sOut U₂ := by
      have hd1 : DifferentiableOn ℂ (fun z ↦ 1 - z ^ w.c) U₂ :=
        differentiableOn_const _ |>.sub (differentiableOn_id.pow _)
      have hd2 : DifferentiableOn ℂ (fun z ↦ (1 - (charRatioSeries w).evalAt z) ^ (1 / 2 : ℂ))
          U₂ :=
        (hF_diff.mono fun z hz ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using hΔ_lt1 z hz.1).cpow_const
          fun z hz ↦ Or.inl (hfar z (hΔ_ltR z hz.1) hz.2.le)
      exact hd1.mul hd2
    intro z hzΔ
    by_cases hzB : z ∈ Metric.ball (rho w : ℂ) ε
    · have hzU₁ : z ∈ U₁ := ⟨hzΔ, hzB⟩
      have heq : Set.EqOn sqrtD sIn U₁ := fun y hy ↦ by
        dsimp only [sqrtD]
        split_ifs with h
        · rfl
        · exact (h hy.2).elim
      have hdat := (hsIn_diff.differentiableAt (hU₁_open.mem_nhds hzU₁)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₁, hU₁_open.mem_nhds hzU₁, heq⟩)
      exact hdat.differentiableWithinAt
    · have hzdist : ε / 2 < ‖z - (rho w : ℂ)‖ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hzB; linarith
      have hzU₂ : z ∈ U₂ := ⟨hzΔ, hzdist⟩
      have heq : Set.EqOn sqrtD sOut U₂ := fun y hy ↦ by
        dsimp only [sqrtD]
        split_ifs with hyB
        · exact hglue y ⟨hy.1, hyB⟩ hy.2.le
        · rfl
      have hdat := (hsOut_diff.differentiableAt (hU₂_open.mem_nhds hzU₂)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₂, hU₂_open.mem_nhds hzU₂, heq⟩)
      exact hdat.differentiableWithinAt
  have hball_sub_Δ : Metric.ball (0 : ℂ) (rho w) ⊆ Δ := fun z hz ↦ by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
    refine Combinatorics.Analytic.ball_subset_deltaDomain hφπ hR1.le ?_
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le, div_lt_one (rho_pos w)]
    exact hz
  have hsqrtD_0 : sqrtD 0 = 1 := by
    have h0B : (0 : ℂ) ∉ Metric.ball (rho w : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_left, Complex.norm_real,
        Real.norm_of_nonneg (rho_pos w).le]; linarith
    have hc0 : (0 : ℂ) ^ w.c = 0 := zero_pow (Nat.ne_of_gt hw.abs_pos)
    have hF0 : (charRatioSeries w).evalAt (0 : ℂ) = 0 := by
      rw [evalAt_charRatioSeries w (by simp), zero_pow (Nat.ne_of_gt hw.add_pos)]; simp
    dsimp only [sqrtD]
    split_ifs
    simp [sOut, hc0, hF0]
  have heval_eq_sqrt : ∀ z ∈ Metric.ball (0 : ℂ) (rho w),
      1 - z ^ w.c - 2 * z ^ w.d * (lInfSeries w).evalAt z = sqrtD z := by
    let g₁ : ℂ → ℂ := fun z ↦ 1 - z ^ w.c - 2 * z ^ w.d * (lInfSeries w).evalAt z
    have hg₁_sq : ∀ z ∈ Metric.ball (0 : ℂ) (rho w), g₁ z ^ 2 = sqrtD z ^ 2 := fun z hz ↦ by
      have hzρ : ‖z‖ < rho w := by simpa [dist_zero_right] using hz
      have hz1 : ‖z‖ < 1 := hzρ.trans (rho_lt_one w)
      have heq := lInfSeries_evalAt_eq w hzρ
      have hdisc : g₁ z ^ 2 = (1 - z ^ w.c) ^ 2 - 4 * z ^ (w.a + w.d) / (1 - z ^ w.b) := by
        dsimp only [g₁]
        have hdiff : z ^ w.a + z ^ w.c * (lInfSeries w).evalAt z * (1 - z ^ w.b) +
            z ^ w.d * ((lInfSeries w).evalAt z) ^ 2 * (1 - z ^ w.b) -
            (lInfSeries w).evalAt z * (1 - z ^ w.b) = 0 := by
          have h0 : z ^ w.a / (1 - z ^ w.b) + z ^ w.c * (lInfSeries w).evalAt z +
              z ^ w.d * ((lInfSeries w).evalAt z) ^ 2 - (lInfSeries w).evalAt z = 0 := by
            linear_combination -heq
          have hmul := congrArg (· * (1 - z ^ w.b)) h0
          rw [zero_mul, sub_mul, add_mul, add_mul, div_mul_cancel₀ _ (h1b_ne z hz1)] at hmul
          exact hmul
        rw [pow_add]
        field_simp [h1b_ne z hz1]
        calc (1 - z ^ w.c - 2 * z ^ w.d * (lInfSeries w).evalAt z) ^ 2 * (1 - z ^ w.b)
            = (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * (z ^ w.a * z ^ w.d) +
                4 * z ^ w.d * (z ^ w.a + z ^ w.c * (lInfSeries w).evalAt z * (1 - z ^ w.b) +
                  z ^ w.d * ((lInfSeries w).evalAt z) ^ 2 * (1 - z ^ w.b) -
                  (lInfSeries w).evalAt z * (1 - z ^ w.b)) := by ring
          _ = (1 - z ^ w.c) ^ 2 * (1 - z ^ w.b) - z ^ w.d * 4 * z ^ w.a := by
                rw [hdiff, mul_zero, add_zero]; ring
      rw [hdisc, hsqrtD_sq z (hball_sub_Δ hz), evalAt_charRatioSeries w hz1]
      field_simp [h1b_ne z hz1, h1c_ne z hz1]
    have hg₁_0 : g₁ 0 = sqrtD 0 := by
      rw [hsqrtD_0]; dsimp only [g₁]
      rw [zero_pow (Nat.ne_of_gt hw.abs_pos)]
      rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
      · have ha : 0 < w.a := by have := hw.add_pos; omega
        have hc0 : coeff 0 (lInfSeries w) = 0 := coeff_zero_lInfSeries_of_a_pos ha
        have hs0 := (lInfSeries_onOpenDisc_rho w).hasSum_evalAt (b := (0 : ℂ))
          (by simpa using rho_pos w)
        have hev0 : (lInfSeries w).evalAt (0 : ℂ) = 0 := by
          rw [← hs0.tsum_eq, tsum_eq_single 0]
          · simp [hc0]
          · intro n hn; simp [zero_pow hn]
        simp [hd0, hev0]
      · simp [zero_pow hdpos.ne']
    have hg₁_cont : ContinuousOn g₁ (Metric.ball (0 : ℂ) (rho w)) :=
      ((differentiableOn_const _ |>.sub (differentiableOn_id.pow _)).sub
        ((differentiableOn_const _ |>.mul (differentiableOn_id.pow _)).mul
          (differentiableOn_evalAt_ball (rho_pos w) (rho_le_radius_lInfSeries w)))).continuousOn
    have hs_cont : ContinuousOn sqrtD (Metric.ball (0 : ℂ) (rho w)) :=
      (hsqrtD_diff.mono hball_sub_Δ).continuousOn
    let B := Metric.ball (0 : ℂ) (rho w)
    let S₁ : Set ℂ := {z | g₁ z - sqrtD z = 0}
    let S₂ : Set ℂ := {z | g₁ z + sqrtD z = 0}
    have hB_pre : IsPreconnected B := (convex_ball (0 : ℂ) (rho w)).isPreconnected
    have hB_sub : B ⊆ S₁ ∪ S₂ := fun z hz ↦ by
      have : (g₁ z - sqrtD z) * (g₁ z + sqrtD z) = 0 := by
        linear_combination hg₁_sq z hz
      exact mul_eq_zero.mp this
    have hS₁_closed : IsClosed (Subtype.val ⁻¹' S₁ : Set B) :=
      isClosed_eq ((hg₁_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).sub
        (hs_cont.comp_continuous continuous_subtype_val fun x ↦ x.2)) continuous_const
    have hS₂_closed : IsClosed (Subtype.val ⁻¹' S₂ : Set B) :=
      isClosed_eq ((hg₁_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).add
        (hs_cont.comp_continuous continuous_subtype_val fun x ↦ x.2)) continuous_const
    have hpre_sub : IsPreconnected (Set.univ : Set B) :=
      (Subtype.preconnectedSpace hB_pre).isPreconnected_univ
    have hsub_univ : (Set.univ : Set B) ⊆ (Subtype.val ⁻¹' S₁) ∪ (Subtype.val ⁻¹' S₂) :=
      fun x _ ↦ hB_sub x.2
    have hdisj_univ : (Set.univ : Set B) ∩ ((Subtype.val ⁻¹' S₁) ∩ (Subtype.val ⁻¹' S₂)) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_preimage, true_and,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      dsimp only [S₁, S₂, Set.mem_ofPred_eq] at h1 h2
      have h1' : g₁ x.1 - sqrtD x.1 = 0 := h1
      have h2' : g₁ x.1 + sqrtD x.1 = 0 := h2
      have hs0 : sqrtD x.1 = 0 := mul_left_cancel₀ two_ne_zero
        (by linear_combination h2' - h1' : (2 : ℂ) * sqrtD x.1 = 2 * 0)
      exact hsqrtD_ne x.1 (hball_sub_Δ x.2) hs0
    have hdisj_pair : (Subtype.val ⁻¹' S₁ : Set B) ∩ (Subtype.val ⁻¹' S₂) = ∅ := by
      simpa using hdisj_univ
    have hcov_or := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp hpre_sub
      (Subtype.val ⁻¹' S₁) (Subtype.val ⁻¹' S₂) hS₁_closed hS₂_closed hsub_univ
      (Set.disjoint_iff_inter_eq_empty.mpr hdisj_pair)
    have hcov : (Set.univ : Set B) ⊆ Subtype.val ⁻¹' S₁ := by
      rcases hcov_or with h1 | h2
      · exact h1
      · exfalso
        have h0_mem : (⟨0, Metric.mem_ball_self (rho_pos w)⟩ : B) ∈
            (Subtype.val ⁻¹' S₁ : Set B) ∩ (Subtype.val ⁻¹' S₂) :=
          ⟨sub_eq_zero.mpr hg₁_0, h2 (Set.mem_univ _)⟩
        rw [hdisj_pair] at h0_mem
        exact h0_mem
    intro z hz
    exact sub_eq_zero.mp (hcov (Set.mem_univ (⟨z, hz⟩ : B)))
  let f : ℂ → ℂ := fun z ↦
    if z ∈ Metric.ball (0 : ℂ) (rho w) then (lInfSeries w).evalAt z
    else (1 - z ^ w.c - sqrtD z) / (2 * z ^ w.d)
  have hf_eq_rat : ∀ z ∈ Δ \ {0}, f z = (1 - z ^ w.c - sqrtD z) / (2 * z ^ w.d) := by
    rintro z ⟨_, hznz⟩
    dsimp only [f]
    split_ifs with hzB
    · have hev := heval_eq_sqrt z hzB
      have h2zd : 2 * z ^ w.d ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hznz)
      rw [eq_div_iff h2zd]
      linear_combination -hev
    · rfl
  have hf_diff : DifferentiableOn ℂ f Δ := by
    have hΔ_open : IsOpen Δ := Combinatorics.Analytic.isOpen_rescaledDeltaDomain hφ0.le hφπ'
    have hnz_open : IsOpen (Δ \ {(0 : ℂ)}) := hΔ_open.sdiff isClosed_singleton
    have hball_diff := differentiableOn_evalAt_ball (rho_pos w) (rho_le_radius_lInfSeries w)
    have hrat_diff : DifferentiableOn ℂ (fun z ↦ (1 - z ^ w.c - sqrtD z) / (2 * z ^ w.d))
        (Δ \ {(0 : ℂ)}) := by
      refine (((differentiableOn_const _ |>.sub (differentiableOn_id.pow _)).sub
          (hsqrtD_diff.mono Set.sdiff_subset)).div
        (differentiableOn_const _ |>.mul (differentiableOn_id.pow _))) fun z hz ↦ ?_
      exact mul_ne_zero two_ne_zero (pow_ne_zero _ hz.2)
    intro z hzΔ
    by_cases hzB : z ∈ Metric.ball (0 : ℂ) (rho w)
    · have heq : Set.EqOn f (fun y ↦ (lInfSeries w).evalAt y)
          (Metric.ball (0 : ℂ) (rho w)) := fun y hy ↦ by
        dsimp only [f]; split_ifs; rfl
      have hdat := (hball_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds hzB)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball (0 : ℂ) (rho w), Metric.isOpen_ball.mem_nhds hzB, heq⟩)
      exact hdat.differentiableWithinAt
    · have hznz : z ≠ 0 := fun h0 ↦ by subst h0; exact hzB (Metric.mem_ball_self (rho_pos w))
      have hzU : z ∈ Δ \ {(0 : ℂ)} := ⟨hzΔ, hznz⟩
      have hdat := (hrat_diff.differentiableAt (hnz_open.mem_nhds hzU)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Δ \ {(0 : ℂ)}, hnz_open.mem_nhds hzU, hf_eq_rat⟩)
      exact hdat.differentiableWithinAt
  have hf_exp : (fun z : ℂ ↦ f z - (aInf w : ℂ) -
        (bInf w : ℂ) * (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ)) =O[𝓝[Δ] (rho w : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (rho w : ℂ)‖) := by
    let A : ℂ → ℂ := fun z ↦ (1 - z ^ w.c) / (2 * z ^ w.d)
    let B : ℂ → ℂ := fun z ↦ -((P₂ z) ^ (1 / 2 : ℂ)) / (2 * z ^ w.d)
    have hρ_ne : (rho w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos w).ne'
    have h2ρd_ne : 2 * (rho w : ℂ) ^ w.d ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hρ_ne)
    have hA_diff : DifferentiableAt ℂ A (rho w : ℂ) :=
      ((differentiableAt_const _ |>.sub (differentiableAt_id.pow _)).div
        (differentiableAt_const _ |>.mul (differentiableAt_id.pow _)) h2ρd_ne)
    have h1b_ρ : 1 - (rho w : ℂ) ^ w.b ≠ 0 := h1b_ne (rho w : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le] using rho_lt_one w)
    have hP₂_diff : DifferentiableAt ℂ P₂ (rho w : ℂ) :=
      (hQ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (rho_pos w).le] using rho_lt_one w))).div
        (differentiableAt_const _ |>.sub (differentiableAt_id.pow _)) h1b_ρ
    have hP₂_re : 0 < (P₂ (rho w : ℂ)).re := (hnear (rho w : ℂ) (Metric.mem_ball_self hε_pos)).2.1
    have hB_diff : DifferentiableAt ℂ B (rho w : ℂ) :=
      ((hP₂_diff.cpow_const (Or.inl hP₂_re)).neg.div
        (differentiableAt_const _ |>.mul (differentiableAt_id.pow _)) h2ρd_ne)
    have hA_val : A (rho w : ℂ) = (aInf w : ℂ) := by
      dsimp only [A]; rw [aInf_def]; push_cast; rfl
    have hB_val : B (rho w : ℂ) = (bInf w : ℂ) := by
      let q : ℝ := -(rho w * (deriv (charPolyC w) (rho w : ℂ)).re) / (1 - (rho w) ^ w.b)
      have h1b_pos : 0 < 1 - (rho w) ^ w.b :=
        sub_pos.mpr (pow_lt_one₀ (rho_pos w).le (rho_lt_one w) (Nat.ne_of_gt hw.succ_pos))
      have hq_pos : 0 < q :=
        div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (rho_pos w) (deriv_charPolyC_rho_neg w)))
          h1b_pos
      have hder_eq : deriv (charPolyC w) (rho w : ℂ) =
          ((deriv (charPolyC w) (rho w : ℂ)).re : ℂ) := by
        rw [deriv_charPolyC_rho_eq, Complex.ofReal_re]
      have hQρ : Q (rho w : ℂ) =
          ((-(rho w * (deriv (charPolyC w) (rho w : ℂ)).re) : ℝ) : ℂ) := by
        dsimp only [Q]
        rw [Complex.simpleZeroQuotient_self, hder_eq]
        simp [Complex.ofReal_neg, Complex.ofReal_mul]
      have hP₂ρ : P₂ (rho w : ℂ) = (q : ℂ) := by
        dsimp only [P₂, q]; rw [hQρ]; push_cast; rfl
      have hcp_q : (q : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt q : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq_pos.le (1 / 2 : ℝ)]; norm_num
      dsimp only [B]
      rw [hP₂ρ, hcp_q, bInf_def]; push_cast; rfl
    have hnorm_scale : (fun z : ℂ ↦ z - (rho w : ℂ)) =O[𝓝 (rho w : ℂ)]
        (fun z ↦ ‖1 - z / (rho w : ℂ)‖) := by
      refine Asymptotics.IsBigO.of_bound (rho w) ?_
      filter_upwards with z
      have hmul : z - (rho w : ℂ) = -((rho w : ℂ) * (1 - z / (rho w : ℂ))) := by
        field_simp [hρ_ne]; ring
      rw [hmul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le,
        Real.norm_of_nonneg (norm_nonneg _)]
    have hA_big : (fun z : ℂ ↦ A z - (aInf w : ℂ)) =O[𝓝[Δ] (rho w : ℂ)]
        (fun z ↦ ‖1 - z / (rho w : ℂ)‖) := by
      rw [← hA_val]
      exact (hA_diff.isBigO_sub.trans hnorm_scale).mono nhdsWithin_le_nhds
    have hB_big : (fun z : ℂ ↦ B z - (bInf w : ℂ)) =O[𝓝[Δ] (rho w : ℂ)]
        (fun z ↦ ‖1 - z / (rho w : ℂ)‖) := by
      rw [← hB_val]
      exact (hB_diff.isBigO_sub.trans hnorm_scale).mono nhdsWithin_le_nhds
    have hs_one : (fun z : ℂ ↦ (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ)) =O[𝓝[Δ] (rho w : ℂ)]
        (fun _ ↦ (1 : ℝ)) := by
      have hlim : Tendsto (fun z : ℂ ↦ ‖1 - z / (rho w : ℂ)‖) (𝓝 (rho w : ℂ)) (𝓝 0) := by
        have h0 : ‖(1 : ℂ) - (rho w : ℂ) / (rho w : ℂ)‖ = 0 := by simp [div_self hρ_ne]
        rw [← h0]
        exact ((continuous_const.sub
          (continuous_id.div_const (rho w : ℂ))).norm).continuousAt.tendsto
      refine Asymptotics.IsBigO.of_bound 1 ?_
      have hball : ∀ᶠ z in 𝓝[Δ] (rho w : ℂ), z ∈ Δ ∧ ‖1 - z / (rho w : ℂ)‖ ≤ 1 :=
        eventually_mem_nhdsWithin.and
          (nhdsWithin_le_nhds ((hlim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le))
      filter_upwards [hball] with z ⟨hzΔ, hzle⟩
      have hslit := Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
        hφ0.le hzΔ
      have hne := Complex.slitPlane_ne_zero hslit
      have hnorm : ‖(1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ)‖ =
          ‖1 - z / (rho w : ℂ)‖ ^ (1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_of_ne_zero hne]; simp
      rw [hnorm, norm_one, one_mul]
      exact Real.rpow_le_one (norm_nonneg _) hzle (by norm_num)
    have hcomb : (fun z : ℂ ↦ (A z - (aInf w : ℂ)) +
          (B z - (bInf w : ℂ)) * (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ)) =O[𝓝[Δ] (rho w : ℂ)]
        (fun z ↦ ‖1 - z / (rho w : ℂ)‖) :=
      hA_big.add (by simpa only [mul_one] using hB_big.mul hs_one)
    refine hcomb.congr' ?_ EventuallyEq.rfl
    have hmem : ∀ᶠ z in 𝓝[Δ] (rho w : ℂ), z ∈ Δ ∩ Metric.ball (rho w : ℂ) ε :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hε_pos)))
    filter_upwards [hmem] with z ⟨hzΔ, hzB⟩
    have hznz : z ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_ball, dist_zero_left, Complex.norm_real,
        Real.norm_of_nonneg (rho_pos w).le] at hzB
      linarith
    have h2zd : 2 * z ^ w.d ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hznz)
    rw [hf_eq_rat z ⟨hzΔ, hznz⟩]
    have hsqz : sqrtD z = (1 - z / (rho w : ℂ)) ^ (1 / 2 : ℂ) * (P₂ z) ^ (1 / 2 : ℂ) := by
      dsimp only [sqrtD]; split_ifs; rfl
    rw [hsqz]
    dsimp only [A, B]
    field_simp [h2zd]
    ring
  have hf_eqOn : Set.EqOn f (fun z : ℂ ↦ (lInfSeries w).evalAt z) (Metric.ball 0 (rho w)) :=
    fun z hz ↦ by dsimp only [f]; split_ifs; rfl
  have hf_eq : ∀ z ∈ Δ,
      f z = z ^ w.a / (1 - z ^ w.b) + z ^ w.c * f z + z ^ w.d * (f z) ^ 2 := by
    intro z hzΔ
    by_cases hzB : z ∈ Metric.ball (0 : ℂ) (rho w)
    · rw [hf_eqOn hzB]
      exact lInfSeries_evalAt_eq w (by simpa [Metric.mem_ball, dist_zero_right] using hzB)
    · have hznz : z ≠ 0 := fun h0 ↦ by subst h0; exact hzB (Metric.mem_ball_self (rho_pos w))
      have hz1 := hΔ_lt1 z hzΔ
      have h1b : 1 - z ^ w.b ≠ 0 := h1b_ne z hz1
      have h2zd : 2 * z ^ w.d ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hznz)
      rw [hf_eq_rat z ⟨hzΔ, hznz⟩]
      have hsq := hsqrtD_sq z hzΔ
      rw [evalAt_charRatioSeries w hz1] at hsq
      have h1c : 1 - z ^ w.c ≠ 0 := h1c_ne z hz1
      have hmul : sqrtD z ^ 2 * (1 - z ^ w.b) =
          (1 - z ^ w.c) ^ 2 * (1 - z ^ w.b) - 4 * (z ^ w.a * z ^ w.d) := by
        rw [hsq, ← pow_add]; field_simp [h1b, h1c]
      have hsub : z ^ w.a / (1 - z ^ w.b) +
          z ^ w.c * ((1 - z ^ w.c - sqrtD z) / (2 * z ^ w.d)) +
          z ^ w.d * ((1 - z ^ w.c - sqrtD z) / (2 * z ^ w.d)) ^ 2 -
          (1 - z ^ w.c - sqrtD z) / (2 * z ^ w.d) = 0 := by
        field_simp [h1b, h2zd]
        calc 2 * (z ^ w.a * 2 * z ^ w.d + (1 - z ^ w.b) * z ^ w.c * (1 - z ^ w.c - sqrtD z)) +
              (1 - z ^ w.b) * (1 - z ^ w.c - sqrtD z) ^ 2 -
              (1 - z ^ w.b) * (1 - z ^ w.c - sqrtD z) * 2
            = sqrtD z ^ 2 * (1 - z ^ w.b) -
                ((1 - z ^ w.c) ^ 2 * (1 - z ^ w.b) - 4 * (z ^ w.a * z ^ w.d)) := by ring
          _ = 0 := by rw [hmul, sub_self]
          _ = (1 - z ^ w.b) * 2 ^ 2 * z ^ w.d * 0 := by ring
      exact (sub_eq_zero.mp hsub).symm
  exact ⟨φ, R, f, hφ0, hφπ, hR1, hR_lt1, ⟨hf_diff, hf_exp⟩, hf_eqOn, hf_eq⟩

/-- Chosen `Δ`-domain opening angle `φ ∈ (0, π / 2)` for `L_∞(z)`. -/
noncomputable def lInfPhi (w : SizeWeights) [IsAdmissible w] : ℝ :=
  Classical.choose (exists_lInfContinuation w)

/-- Chosen `Δ`-domain outer radius `R > 1` (`rho w * R < 1`) for `L_∞(z)`. -/
noncomputable def lInfRadius (w : SizeWeights) [IsAdmissible w] : ℝ :=
  Classical.choose (Classical.choose_spec (exists_lInfContinuation w))

/-- Holomorphic continuation of `L_∞(z)` to
`rescaledDeltaDomain (rho w) (lInfPhi w) (lInfRadius w)`. -/
noncomputable def lInfFun (w : SizeWeights) [IsAdmissible w] : ℂ → ℂ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_lInfContinuation w)))

theorem lInfPhi_pos (w : SizeWeights) [IsAdmissible w] : 0 < lInfPhi w :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_lInfContinuation w)))).1

theorem lInfPhi_lt_pi_div_two (w : SizeWeights) [IsAdmissible w] : lInfPhi w < Real.pi / 2 :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_lInfContinuation w)))).2.1

theorem one_lt_lInfRadius (w : SizeWeights) [IsAdmissible w] : 1 < lInfRadius w :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_lInfContinuation w)))).2.2.1

theorem rho_mul_lInfRadius_lt_one (w : SizeWeights) [IsAdmissible w] :
    rho w * lInfRadius w < 1 :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_lInfContinuation w)))).2.2.2.1

/-- Proposition 1 (`arxiv_ver.tex:208-215`): `L_∞(z)` has a holomorphic
continuation on `rescaledDeltaDomain (rho w) (lInfPhi w) (lInfRadius w)` satisfying the
square-root Puiseux expansion `aInf w + bInf w (1 - z / ρ)^{1/2} + O(|1 - z / ρ|)` with
`aInf w > 0` and `bInf w < 0`. -/
theorem lInfFun_hasHalfExp (w : SizeWeights) [IsAdmissible w] :
    HasHalfExp (rho w) (lInfPhi w) (lInfRadius w) (lInfFun w) (aInf w) (bInf w) :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_lInfContinuation w)))).2.2.2.2.1

theorem lInfFun_eqOn_ball (w : SizeWeights) [IsAdmissible w] :
    Set.EqOn (lInfFun w) (fun z : ℂ ↦ (lInfSeries w).evalAt z) (Metric.ball 0 (rho w)) :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_lInfContinuation w)))).2.2.2.2.2.1

theorem lInfFun_eq (w : SizeWeights) [IsAdmissible w] {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) (lInfRadius w)) :
    lInfFun w z = z ^ w.a / (1 - z ^ w.b) + z ^ w.c * lInfFun w z +
      z ^ w.d * (lInfFun w z) ^ 2 :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_lInfContinuation w)))).2.2.2.2.2.2 z hz

/-- Corollary 1 (`arxiv_ver.tex:227-230`):
`[z^n] L_∞(z) ~ (-bInf w / (2 √π)) * n^{-3/2} * ρ^{-n}`. -/
theorem lInfCount_asymp (w : SizeWeights) [IsAdmissible w] :
    (fun n : ℕ ↦ (lInfCount w n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (-bInf w / (2 * √Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ ((lInfCount w n : ℝ) : ℂ) * z ^ n) (lInfFun w z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rho_pos w)] with z hz
    have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsum := (lInfSeries_onOpenDisc_rho w).hasSum_evalAt hz_norm
    rw [lInfFun_eqOn_ball w hz]
    simpa only [coeff_lInfSeries, Complex.real_smul] using hsum
  exact (lInfFun_hasHalfExp w).isEquivalent_coeff (lInfPhi_pos w) (lInfPhi_lt_pi_div_two w)
    (one_lt_lInfRadius w) (rho_pos w) (bInf_neg w).ne hc

end Papers.arxiv_1509_06139
