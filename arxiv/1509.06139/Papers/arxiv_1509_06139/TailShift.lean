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

public import Papers.arxiv_1509_06139.Radii

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Puiseux Continuation Helpers, `Δ`-Domain Positivity, and Tail Shifts

This module provides shared analytic and formal-power-series infrastructure used across
Sections 3–5 (`UpperBound`, `LowerBound`, `ImprovedBounds`) of Gittenberger and Gołębiewski
(`arXiv:1509.06139v1`):

1. **Puiseux algebra and transfer extensions**: `HasHalfExp.tendsto_nhdsWithin_rho`,
   `HasHalfExp.const_eq_of_eqOn_ball`, `HasHalfExp.sum`, `HasHalfExp.prod`,
   `HasHalfExp.isLittleO_coeff`, `hasHalfExp_pow`, and `hasHalfExp_pow_div_one_sub`.
2. **Boundary evaluation and `Δ`-domain compactness**: `norm_evalAt_le_of_summable`,
   `continuousOn_evalAt_closedBall_of_summable`, `lInfFun_eqOn_closedBall_sdiff`, and
   `exists_rescaledDeltaDomain_re_pos`.
3. **Tail shift recurrence**: `varTailSeries_succ_eq`, `tailSeries_succ_eq_of_ge`,
   `varTailSeries_onOpenDisc`, and `evalAt_varTailSeries`.
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### `Δ`-Domain Inclusion Helpers and Puiseux Extensions -/

/-- Any point of `rescaledDeltaDomain ρ φ R` lies in `ball 0 (ρ * R)` when `0 < ρ`. -/
theorem rescaledDeltaDomain_subset_ball {ρ φ R : ℝ} (hρ : 0 < ρ) :
    Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R ⊆ Metric.ball (0 : ℂ) (ρ * R) := by
  intro z hz
  rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
    Combinatorics.Analytic.mem_deltaDomain_iff, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ] at hz
  rw [Metric.mem_ball, dist_zero_right]
  linarith [hz.1]

/-- For `φ < π / 2` and `1 ≤ R`, `ball 0 ρ` sits inside `rescaledDeltaDomain ρ φ R`. -/
theorem ball_subset_rescaledDeltaDomain {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ : φ < Real.pi / 2)
    (hR : 1 ≤ R) :
    Metric.ball (0 : ℂ) ρ ⊆ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R := by
  intro z hz
  rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
  refine Combinatorics.Analytic.ball_subset_deltaDomain hφ hR ?_
  rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, div_lt_one hρ]
  simpa [Metric.mem_ball, dist_zero_right] using hz

/-- Convergence of a `HasHalfExp` function to its constant term as `z → ρ` within `Δ`. -/
theorem HasHalfExp.tendsto_nhdsWithin_rho {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ0 : 0 ≤ φ)
    {f : ℂ → ℂ} {a b : ℝ} (hf : HasHalfExp ρ φ R f a b) :
    Tendsto f (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ))
      (𝓝 (a : ℂ)) := by
  have hlim : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) := by
    have h0 : ‖(1 : ℂ) - (ρ : ℂ) / (ρ : ℂ)‖ = 0 := by
      simp [div_self (Complex.ofReal_ne_zero.mpr hρ.ne')]
    rw [← h0]
    exact ((continuous_const.sub
      (continuous_id.div_const (ρ : ℂ))).norm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub1 : (fun z : ℂ ↦ f z - (a : ℂ) - (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
        (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖) := hf.exp
  have hrem0 : Tendsto
      (fun z : ℂ ↦ f z - (a : ℂ) - (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) :=
    hsub1.trans_tendsto hlim
  have hhalf0 : Tendsto (fun z : ℂ ↦ (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) := by
    have hnorm : (fun z : ℂ ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
        =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
        (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hslit := Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
        hφ0 hz
      have hne : (1 - z / (ρ : ℂ)) ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hre : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by simp
      have him : (1 / 2 : ℂ).im = 0 := by simp
      rw [one_mul, Complex.norm_cpow_of_ne_zero hne, hre, him, mul_zero, Real.exp_zero, div_one,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hlim_half : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ))
        (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) := by
      have h0 : ‖(1 : ℂ) - (ρ : ℂ) / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) = 0 := by
        simp [div_self (Complex.ofReal_ne_zero.mpr hρ.ne')]
      rw [← h0]
      exact (((continuous_const.sub (continuous_id.div_const (ρ : ℂ))).norm).rpow_const
        (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (hnorm.const_mul_left (b : ℂ)).trans_tendsto hlim_half
  have hdiff0 : Tendsto (fun z : ℂ ↦ f z - (a : ℂ))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) := by
    simpa using hrem0.add hhalf0
  simpa using hdiff0.add_const (a : ℂ)

/-- Two `HasHalfExp` functions agreeing on `ball 0 ρ` must have the same constant term. -/
theorem HasHalfExp.const_eq_of_eqOn_ball {ρ φ₁ R₁ φ₂ R₂ : ℝ} (hρ : 0 < ρ)
    (hφ1_0 : 0 ≤ φ₁) (hφ1_π : φ₁ < Real.pi / 2) (hR1 : 1 ≤ R₁)
    (hφ2_0 : 0 ≤ φ₂) (hφ2_π : φ₂ < Real.pi / 2) (hR2 : 1 ≤ R₂)
    {f₁ f₂ : ℂ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hf1 : HasHalfExp ρ φ₁ R₁ f₁ a₁ b₁) (hf2 : HasHalfExp ρ φ₂ R₂ f₂ a₂ b₂)
    (heq : Set.EqOn f₁ f₂ (Metric.ball (0 : ℂ) ρ)) : a₁ = a₂ := by
  let u : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (ρ : ℂ)
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) ρ := fun n ↦ by
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn2.le
      linarith
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
      linarith
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h0, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_left hρ h1
  have hu_tend : Tendsto u atTop (𝓝 (ρ : ℂ)) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hct := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using ht)).mul_const (ρ : ℂ)
    simpa [u, one_mul] using hct
  have hsub1 : ∀ n, u n ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ₁ R₁ :=
    fun n ↦ ball_subset_rescaledDeltaDomain hρ hφ1_π hR1 (hu_ball n)
  have hsub2 : ∀ n, u n ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ₂ R₂ :=
    fun n ↦ ball_subset_rescaledDeltaDomain hρ hφ2_π hR2 (hu_ball n)
  have ht1 : Tendsto (fun n ↦ f₁ (u n)) atTop (𝓝 (a₁ : ℂ)) :=
    (hf1.tendsto_nhdsWithin_rho hρ hφ1_0).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hsub1⟩)
  have ht2 : Tendsto (fun n ↦ f₂ (u n)) atTop (𝓝 (a₂ : ℂ)) :=
    (hf2.tendsto_nhdsWithin_rho hρ hφ2_0).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hsub2⟩)
  have hfun : (fun n ↦ f₁ (u n)) = fun n ↦ f₂ (u n) := funext fun n ↦ heq (hu_ball n)
  rw [hfun] at ht1
  exact Complex.ofReal_inj.mp (tendsto_nhds_unique ht1 ht2)

/-- Finite sum of `HasHalfExp` functions. -/
theorem HasHalfExp.sum {ι : Type*} {ρ φ R : ℝ} (s : Finset ι) {f : ι → ℂ → ℂ} {a b : ι → ℝ}
    (hf : ∀ i ∈ s, HasHalfExp ρ φ R (f i) (a i) (b i)) :
    HasHalfExp ρ φ R (fun z : ℂ ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasHalfExp_const ρ φ R 0
  | @insert i s hi ih =>
    have hf_i := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, HasHalfExp ρ φ R (f j) (a j) (b j) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_s := ih hf_s
    have hadd := hf_i.add hsum_s
    simp_rw [Finset.sum_insert hi]
    exact hadd

/-- Product over a `Finset` of `HasHalfExp` functions with nonzero constant terms. -/
theorem HasHalfExp.prod {ι : Type*} {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ0 : 0 ≤ φ)
    (s : Finset ι) {f : ι → ℂ → ℂ} {a b : ι → ℝ}
    (hf : ∀ i ∈ s, HasHalfExp ρ φ R (f i) (a i) (b i))
    (ha : ∀ i ∈ s, a i ≠ 0) :
    HasHalfExp ρ φ R (fun z : ℂ ↦ ∏ i ∈ s, f i z) (∏ i ∈ s, a i)
      ((∑ i ∈ s, b i / a i) * ∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hasHalfExp_const ρ φ R 1
  | @insert i s hi ih =>
    have hf_i := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, HasHalfExp ρ φ R (f j) (a j) (b j) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have ha_i : a i ≠ 0 := ha i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, a j ≠ 0 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hprod_s := ih hf_s ha_s
    have hmul := hf_i.mul hρ hφ0 hprod_s
    have hprod_ne : ∏ j ∈ s, a j ≠ 0 := Finset.prod_ne_zero_iff.mpr ha_s
    have hca : a i * ∏ j ∈ s, a j = ∏ j ∈ insert i s, a j :=
      (Finset.prod_insert hi).symm
    have hcb : a i * ((∑ j ∈ s, b j / a j) * ∏ j ∈ s, a j) + b i * ∏ j ∈ s, a j =
        (∑ j ∈ insert i s, b j / a j) * ∏ j ∈ insert i s, a j := by
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      field_simp [ha_i, hprod_ne]
      ring
    have hfun : (fun z : ℂ ↦ ∏ j ∈ insert i s, f j z) =
        fun z : ℂ ↦ f i z * ∏ j ∈ s, f j z :=
      funext fun z ↦ Finset.prod_insert hi
    rw [hfun, ← hcb, ← hca]
    exact hmul

/-- Any monomial `z ↦ z ^ k` has trivial Puiseux expansion `(ρ^k, 0)` on `rescaledDeltaDomain`. -/
theorem hasHalfExp_pow {ρ φ R : ℝ} (hρ : 0 < ρ) (hR : 1 < R) (k : ℕ) :
    HasHalfExp ρ φ R (fun z : ℂ ↦ z ^ k) (ρ ^ k) 0 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) (Metric.ball 0 (ρ * R)) :=
    (differentiableOn_id.pow k)
  exact hasHalfExp_of_differentiableOn_ball hρ hR le_rfl hdiff (by push_cast; rfl)

/-- Rational monomial `z ↦ z ^ k / (1 - z ^ b)` has trivial Puiseux expansion
`(ρ^k / (1 - ρ^b), 0)` when `0 < b` and `ρ * R ≤ 1`. -/
theorem hasHalfExp_pow_div_one_sub {ρ φ R : ℝ} (hρ : 0 < ρ) (hR : 1 < R)
    {b : ℕ} (hb : 0 < b) (hR_le : ρ * R ≤ 1) (k : ℕ) :
    HasHalfExp ρ φ R (fun z : ℂ ↦ z ^ k / (1 - z ^ b)) (ρ ^ k / (1 - ρ ^ b)) 0 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k / (1 - z ^ b)) (Metric.ball 0 1) := by
    refine (differentiableOn_id.pow k).div
      (differentiableOn_const _ |>.sub (differentiableOn_id.pow b)) fun z hz h0 ↦ ?_
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hnorm : ‖z‖ ^ b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz1 hb.ne']
  exact hasHalfExp_of_differentiableOn_ball hρ hR hR_le hdiff (by push_cast; rfl)

/-- Little-o coefficient transfer for `HasHalfExp` when `b = 0`. -/
theorem HasHalfExp.isLittleO_coeff {φ R ρ a₀ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2)
    (hR : 1 < R) (hρ : 0 < ρ) {f : ℂ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (f z))
    (hf : HasHalfExp ρ φ R f a₀ 0) :
    c =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := by
  let E : ℂ → ℂ := fun z ↦ f z - (a₀ : ℂ)
  have hE_diff : DifferentiableOn ℂ E (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R) :=
    hf.diff.sub (differentiableOn_const _)
  have hE_O : E =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    simpa [E] using hf.exp
  have hnorm_o : (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-(-(1 / 2 : ℝ)))) := by
    have hlim : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) (𝓝 (ρ : ℂ)) (𝓝 0) := by
      have h0 : ‖(1 : ℂ) - (ρ : ℂ) / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) = 0 := by
        simp [div_self (Complex.ofReal_ne_zero.mpr hρ.ne')]
      rw [← h0]
      exact (((continuous_const.sub (continuous_id.div_const (ρ : ℂ))).norm).rpow_const
        (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (hlim.eventually (Iio_mem_nhds hε))] with z hz
    have hz_lt : ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) < ε := by simpa only [Set.mem_Iio] using hz
    have hsq : ‖1 - z / (ρ : ℂ)‖ =
        ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) * ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]; norm_num
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), neg_neg]
    conv_lhs => rw [hsq]
    exact mul_le_mul_of_nonneg_right hz_lt.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hE_o : E =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-(-(1 / 2 : ℝ)))) :=
    hE_O.trans_isLittleO hnorm_o
  have hlo := Combinatorics.Analytic.isLittleO_iteratedDeriv_div_factorial_of_deltaDomain hφ0 hφπ hR
    (Complex.ofReal_ne_zero.mpr hρ.ne') hE_diff (-(1 / 2 : ℝ)) hE_o
  rw [Metric.eventually_nhds_iff] at hc
  obtain ⟨r₀, hr₀, hsum_ball⟩ := hc
  have hfps : HasFPowerSeriesOnBall f (.ofScalars ℂ fun n : ℕ ↦ (c n : ℂ)) 0
      (ENNReal.ofReal (r₀ / 2)) := by
    refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
      ENNReal.ofReal_pos.mpr (half_pos hr₀), fun {y} hy ↦ ?_⟩
    · have hr'_lt : (r' : ℝ) < r₀ / 2 := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (half_pos hr₀)] at hr'
        exact hr'
      have hs := hsum_ball (y := ((r' : ℝ) : ℂ)) (by
        simpa [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r'.2] using
          hr'_lt.trans (half_lt_self hr₀))
      have hbd := tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
      let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦
          ‖(c n : ℂ) * ((r' : ℝ) : ℂ) ^ n‖)
      refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hnorm_eq : ‖(c n : ℂ)‖ * (r' : ℝ) ^ n = ‖(c n : ℂ) * ((r' : ℝ) : ℂ) ^ n‖ := by
        rw [norm_mul, norm_pow]; simp
      rw [hnorm_eq]
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖(c k : ℂ) * ((r' : ℝ) : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this.le.trans (le_max_left _ _)
    · have hy_lt : ‖y‖ < r₀ / 2 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
          ENNReal.ofReal_lt_ofReal_iff (half_pos hr₀)] at hy
        exact hy
      simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        hsum_ball (by simpa [dist_zero_right] using hy_lt.trans (half_lt_self hr₀))
  have hE_eq : ∀ n : ℕ, 1 ≤ n → (c n : ℂ) = iteratedDeriv n E 0 / (n.factorial : ℂ) := by
    intro n hn
    have h1 := hfps.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at h1
    have hE_deriv : iteratedDeriv n E 0 = iteratedDeriv n f 0 := by
      have hcon : E = f - fun _ : ℂ ↦ (a₀ : ℂ) := rfl
      rw [hcon, iteratedDeriv_sub hfps.analyticAt.contDiffAt analyticAt_const.contDiffAt,
        iteratedDeriv_const]
      simp [Nat.ne_of_gt hn]
    rw [hE_deriv, ← h1, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  have hlo' : (fun n : ℕ ↦ (c n : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := by
    refine hlo.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hE_eq n hn).symm)
      (Eventually.of_forall fun n ↦ ?_)
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  rw [Asymptotics.isLittleO_iff] at hlo' ⊢
  intro ε hε
  filter_upwards [hlo' hε] with n hn
  simpa only [Complex.norm_real] using hn

/-! ### Boundary Evaluation and Uniform `Δ`-Domain Positivity -/

/-- Uniform norm bound on `closedBall 0 r` for nonnegative power series summable at `r`. -/
theorem norm_evalAt_le_of_summable {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {r : ℝ}
    (hs : Summable (fun n : ℕ ↦ coeff n f * r ^ n)) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f.evalAt z‖ ≤ f.evalAt r := by
  have hsC : Summable (fun n : ℕ ↦ (coeff n f : ℝ) • z ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ coeff n f * r ^ n) hs fun n ↦ ?_
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg f n),
      norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (coeff_nonneg f n)
  rw [evalAt_def, evalAt_def]
  calc ‖∑' n : ℕ, (coeff n f : ℝ) • z ^ n‖
      ≤ ∑' n : ℕ, ‖(coeff n f : ℝ) • z ^ n‖ := norm_tsum_le_tsum_norm hsC.norm
    _ ≤ ∑' n : ℕ, coeff n f • r ^ n := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsC.norm (by simpa [smul_eq_mul] using hs)
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg f n),
        norm_pow, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (coeff_nonneg f n)

/-- Continuity on `closedBall 0 r` for nonnegative power series summable at `r`. -/
theorem continuousOn_evalAt_closedBall_of_summable {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {r : ℝ}
    (hs : Summable (fun n : ℕ ↦ coeff n f * r ^ n)) :
    ContinuousOn (fun z : ℂ ↦ f.evalAt z) (Metric.closedBall 0 r) := by
  have heq : (fun z : ℂ ↦ f.evalAt z) =
      fun z : ℂ ↦ ∑' n : ℕ, ((coeff (R := ℝ) n f : ℝ) : ℂ) * z ^ n := by
    ext z; simp [evalAt_def, Complex.real_smul]
  rw [heq]
  refine continuousOn_tsum (fun n ↦ by fun_prop) hs fun n z hz ↦ ?_
  have hz' : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg f n), norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz' n) (coeff_nonneg f n)

/-- `lInfFun w z` equals `(lInfSeries w).evalAt z` throughout `closedBall 0 (rho w) \ {rho w}`. -/
theorem lInfFun_eqOn_closedBall_sdiff (w : SizeWeights) [IsAdmissible w] :
    Set.EqOn (lInfFun w) (fun z : ℂ ↦ (lInfSeries w).evalAt z)
      (Metric.closedBall (0 : ℂ) (rho w) \ {(rho w : ℂ)}) := by
  rintro z ⟨hz_cb, hz_ne⟩
  have hΔ_mem : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (lInfRadius w) := by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
    refine Combinatorics.Analytic.closedBall_sdiff_one_subset_deltaDomain
      (lInfPhi_lt_pi_div_two w) (one_lt_lInfRadius w) ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (rho_pos w).le, div_le_one (rho_pos w)]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
    · intro heq
      apply hz_ne
      have hρ_ne : (rho w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos w).ne'
      simpa [div_eq_one_iff_eq hρ_ne] using heq
  have hΔ_open : IsOpen (Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (lInfRadius w)) :=
    Combinatorics.Analytic.isOpen_rescaledDeltaDomain (lInfPhi_pos w).le
      ((lInfPhi_lt_pi_div_two w).trans (half_lt_self Real.pi_pos))
  have hcont_fun : ContinuousAt (lInfFun w) z :=
    (lInfFun_hasHalfExp w).diff.continuousOn.continuousAt (hΔ_open.mem_nhds hΔ_mem)
  have hcont_ser : ContinuousWithinAt (fun u : ℂ ↦ (lInfSeries w).evalAt u)
      (Metric.closedBall (0 : ℂ) (rho w)) z :=
    continuousOn_evalAt_closedBall_of_summable (lInfSeries_summable_rho w) z hz_cb
  let u : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z
  have hu_tend : Tendsto u atTop (𝓝 z) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hct : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z) atTop
        (𝓝 ((1 : ℂ) * z)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using ht)).mul_const z
    simpa [u, one_mul] using hct
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) (rho w) := fun n ↦ by
    have hz_le : ‖z‖ ≤ rho w := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hc_pos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn2.le
      linarith
    have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
      linarith
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos]
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hz_pos
    · rw [← h0, mul_zero]; exact rho_pos w
    · calc (1 - 1 / ((n : ℝ) + 2)) * ‖z‖ < 1 * ‖z‖ := mul_lt_mul_of_pos_right hc_lt hz_pos
        _ = ‖z‖ := one_mul _
        _ ≤ rho w := hz_le
  have hu_cb : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : ℂ) (rho w) :=
    fun n ↦ Metric.ball_subset_closedBall (hu_ball n)
  have heq_u : (fun n : ℕ ↦ lInfFun w (u n)) = fun n : ℕ ↦ (lInfSeries w).evalAt (u n) :=
    funext fun n ↦ lInfFun_eqOn_ball w (hu_ball n)
  have ht1 : Tendsto (fun n : ℕ ↦ lInfFun w (u n)) atTop (𝓝 (lInfFun w z)) :=
    hcont_fun.tendsto.comp hu_tend
  have ht2 : Tendsto (fun n : ℕ ↦ (lInfSeries w).evalAt (u n)) atTop
      (𝓝 ((lInfSeries w).evalAt z)) :=
    hcont_ser.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hu_cb⟩)
  rw [← heq_u] at ht2
  exact tendsto_nhds_unique ht1 ht2

/-- General compactness-thickening helper on a sub-domain `R₀ > 1`: if finitely many functions
`g i` are continuous on `Δ(R₀) ∩ ball 0 R_cap`, have positive real part on `closedBall 0 ρ \ {ρ}`,
and have positive real limits in `𝓝[Δ(R₀)] ρ`, then all `(g i z).re > 0` on a shrunk
`rescaledDeltaDomain` inside `ball 0 R_cap` and `Δ(R₀)`. -/
theorem exists_rescaledDeltaDomain_re_pos_on (w : SizeWeights) [IsAdmissible w]
    {ι : Type*} [Finite ι] [Nonempty ι] {R₀ R_cap : ℝ} (hR₀1 : 1 < R₀) (hR_cap : rho w < R_cap)
    (g : ι → ℂ → ℂ)
    (hg_cont : ∀ i : ι, ContinuousOn (g i)
      (Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R₀ ∩
        Metric.ball (0 : ℂ) R_cap))
    (hg_cb : ∀ i : ι, ∀ z ∈ Metric.closedBall (0 : ℂ) (rho w) \ {(rho w : ℂ)},
      0 < (g i z).re)
    (hg_lim : ∀ i : ι, ∃ c : ℝ, 0 < c ∧
      Tendsto (g i) (𝓝[Combinatorics.Analytic.rescaledDeltaDomain
        (rho w : ℂ) (lInfPhi w) R₀] (rho w : ℂ)) (𝓝 (c : ℂ))) :
    ∃ R : ℝ, 1 < R ∧ R ≤ R₀ ∧ rho w * R < R_cap ∧
      ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        ∀ i : ι, 0 < (g i z).re := by
  let := Fintype.ofFinite ι
  let Δ₀ := Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R₀
  have hnear_i : ∀ i : ι, ∃ ε > 0,
      ∀ z ∈ Metric.ball (rho w : ℂ) ε ∩ Δ₀, 0 < (g i z).re := fun i ↦ by
    obtain ⟨c, hc, hlim⟩ := hg_lim i
    have hre : Tendsto (fun z ↦ (g i z).re) (𝓝[Δ₀] (rho w : ℂ)) (𝓝 c) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hlim).congr (fun _ ↦ rfl)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp (hre.eventually (Ioi_mem_nhds hc)))
    refine ⟨ε, hε, fun z hz ↦ ?_⟩
    exact hball z hz.1 hz.2
  choose ε₀ hε₀_pos hε₀_ball using hnear_i
  let ε : ℝ := min ((R_cap - rho w) / 2)
    (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ε₀ i) / 2)
  have hε_inf : ∀ i : ι, ε < ε₀ i := fun i ↦ by
    have h1 : ε ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ε₀ j) / 2 := min_le_right _ _
    have h2 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ε₀ j) ≤ ε₀ i :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ε₀ j) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hε₀_pos j
    linarith
  have hε_pos : 0 < ε := by
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ε₀ j) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hε₀_pos j
    exact lt_min (half_pos (sub_pos.mpr hR_cap)) (half_pos hpos)
  let K : Set ℂ := Metric.closedBall (0 : ℂ) (rho w) \ Metric.ball (rho w : ℂ) (ε / 4)
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 (rho w)).diff Metric.isOpen_ball
  let U : Set ℂ := (Δ₀ ∩ Metric.ball (0 : ℂ) R_cap) ∩
    {z : ℂ | ∀ i : ι, 0 < (g i z).re}
  have hΔ_open : IsOpen Δ₀ := Combinatorics.Analytic.isOpen_rescaledDeltaDomain
    (lInfPhi_pos w).le ((lInfPhi_lt_pi_div_two w).trans (half_lt_self Real.pi_pos))
  have hU₀_open : IsOpen (Δ₀ ∩ Metric.ball (0 : ℂ) R_cap) := hΔ_open.inter Metric.isOpen_ball
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : ι, {z ∈ Δ₀ ∩ Metric.ball (0 : ℂ) R_cap | 0 < (g i z).re} := by
      ext z
      simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1, h2 i⟩, fun h ↦
        ⟨(h (Classical.arbitrary ι)).1, fun i ↦ (h i).2⟩⟩
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    exact (Complex.continuous_re.comp_continuousOn (hg_cont i)).isOpen_inter_preimage
      hU₀_open isOpen_Ioi
  have hK_sub_U : K ⊆ U := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (rho w) := hz.1
    have hz_ne : z ≠ (rho w : ℂ) := fun h0 ↦ hz.2 (h0 ▸ Metric.mem_ball_self (by positivity))
    have hz_norm : ‖z‖ ≤ rho w := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
    have hz_Δ : z ∈ Δ₀ := by
      rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
      refine Combinatorics.Analytic.closedBall_sdiff_one_subset_deltaDomain
        (lInfPhi_lt_pi_div_two w) hR₀1 ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (rho_pos w).le, div_le_one (rho_pos w)]
        exact hz_norm
      · intro heq
        apply hz_ne
        have hρ_ne : (rho w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos w).ne'
        simpa [div_eq_one_iff_eq hρ_ne] using heq
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R_cap := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz_norm.trans_lt hR_cap
    exact ⟨⟨hz_Δ, hz_ball⟩, fun i ↦ hg_cb i z ⟨hz_cb, hz_ne⟩⟩
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub_U
  let δ' : ℝ := min δ (min ((R_cap - rho w) / 2)
    (min (rho w * (R₀ - 1)) (ε / 8)))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min (half_pos (sub_pos.mpr hR_cap))
    (lt_min (mul_pos (rho_pos w) (sub_pos.mpr hR₀1)) (by positivity)))
  let R : ℝ := 1 + δ' / (2 * rho w)
  have hR1 : 1 < R := lt_add_of_pos_right 1 (div_pos hδ'_pos (mul_pos zero_lt_two (rho_pos w)))
  have hρR_eq : rho w * R = rho w + δ' / 2 := by
    dsimp only [R]; field_simp [(rho_pos w).ne']
  have hR_le : R ≤ R₀ := by
    have h1 : δ' ≤ rho w * (R₀ - 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : rho w * R ≤ rho w * R₀ := by linarith
    exact (mul_le_mul_iff_right₀ (rho_pos w)).mp h2
  have hρR_cap : rho w * R < R_cap := by
    have h1 : δ' ≤ (R_cap - rho w) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨R, hR1, hR_le, hρR_cap, fun z hz i ↦ ?_⟩
  have hz_Δ0 : z ∈ Δ₀ :=
    Combinatorics.Analytic.rescaledDeltaDomain_mono le_rfl hR_le hz
  by_cases hz_ball : z ∈ Metric.ball (rho w : ℂ) ε
  · exact hε₀_ball i z ⟨Metric.ball_subset_ball (hε_inf i).le hz_ball, hz_Δ0⟩
  · have hz_dist : ε ≤ ‖z - (rho w : ℂ)‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    rcases le_or_gt ‖z‖ (rho w) with hle | hgt
    · have hz_ne : z ≠ (rho w : ℂ) := fun h0 ↦ by
        rw [h0, sub_self, norm_zero] at hz_dist; linarith
      exact hg_cb i z ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hz_ne⟩
    · have hz_ltR : ‖z‖ < rho w * R := by
        rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
          Combinatorics.Analytic.mem_deltaDomain_iff, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (rho_pos w).le, div_lt_iff₀ (rho_pos w)] at hz
        simpa [mul_comm] using hz.1
      let z₀ : ℂ := ((rho w / ‖z‖ : ℝ) : ℂ) * z
      have hz0_norm : ‖z₀‖ = rho w := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (rho_pos w).le (norm_nonneg z)),
          div_mul_cancel₀ _ (by linarith [rho_pos w])]
      have hz0_dist : dist z z₀ < δ' := by
        have hdiff : z - z₀ = ((1 - rho w / ‖z‖ : ℝ) : ℂ) * z := by push_cast [z₀]; ring
        rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hgt.le (norm_nonneg z))),
          sub_mul, one_mul, div_mul_cancel₀ _ (by linarith [rho_pos w])]
        linarith
      have hz0_dist_rho : ε / 4 ≤ ‖z₀ - (rho w : ℂ)‖ := by
        have htri : ‖z - (rho w : ℂ)‖ ≤ ‖z - z₀‖ + ‖z₀ - (rho w : ℂ)‖ := by
          calc ‖z - (rho w : ℂ)‖ = ‖(z - z₀) + (z₀ - (rho w : ℂ))‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀ - (rho w : ℂ)‖ := norm_add_le _ _
        have hδ'_le : δ' ≤ ε / 8 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have h1 : ‖z - z₀‖ < ε / 8 := lt_of_lt_of_le (by simpa [dist_eq_norm] using hz0_dist) hδ'_le
        linarith
      have hz0_K : z₀ ∈ K := ⟨by simpa [dist_zero_right] using hz0_norm.le,
        by simpa [Metric.mem_ball, dist_eq_norm] using hz0_dist_rho⟩
      have hz_th : z ∈ Metric.thickening δ K :=
        Metric.mem_thickening_iff.mpr ⟨z₀, hz0_K, lt_of_lt_of_le hz0_dist (min_le_left _ _)⟩
      exact (hthick hz_th).2 i

/-- Compactness-thickening helper: if finitely many functions `g i` are continuous on
`ΔInf ∩ ball 0 R_cap`, have positive real part on `closedBall 0 ρ \ {ρ}`, and have positive
real limits in `𝓝[ΔInf] ρ`, then all `(g i z).re > 0` on a shrunk `rescaledDeltaDomain` inside
`ball 0 R_cap`. -/
theorem exists_rescaledDeltaDomain_re_pos (w : SizeWeights) [IsAdmissible w]
    {ι : Type*} [Finite ι] [Nonempty ι] {R_cap : ℝ} (hR_cap : rho w < R_cap) (g : ι → ℂ → ℂ)
    (hg_cont : ∀ i : ι, ContinuousOn (g i)
      (Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) (lInfRadius w) ∩
        Metric.ball (0 : ℂ) R_cap))
    (hg_cb : ∀ i : ι, ∀ z ∈ Metric.closedBall (0 : ℂ) (rho w) \ {(rho w : ℂ)},
      0 < (g i z).re)
    (hg_lim : ∀ i : ι, ∃ c : ℝ, 0 < c ∧
      Tendsto (g i) (𝓝[Combinatorics.Analytic.rescaledDeltaDomain
        (rho w : ℂ) (lInfPhi w) (lInfRadius w)] (rho w : ℂ)) (𝓝 (c : ℂ))) :
    ∃ R : ℝ, 1 < R ∧ R ≤ lInfRadius w ∧ rho w * R < R_cap ∧
      ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        ∀ i : ι, 0 < (g i z).re :=
  exists_rescaledDeltaDomain_re_pos_on w (one_lt_lInfRadius w) hR_cap g hg_cont hg_cb hg_lim

/-! ### Tail Shift Identities and Evaluation of `varTailSeries` -/

/-- `varTailSeries w (m + 1) = X^{w.b} * varTailSeries w m`. -/
theorem varTailSeries_succ_eq (w : SizeWeights) [hw : IsAdmissible w] (m : ℕ) :
    varTailSeries w (m + 1) = (X : PowerSeries ℝ) ^ w.b * varTailSeries w m := by
  ext n
  rw [coeff_varTailSeries, coeff_X_pow_mul']
  by_cases hbn : w.b ≤ n
  · simp only [hbn, ↓reduceIte, coeff_varTailSeries]
    have hsub : w.a + w.b * (m + 1) ≤ n ↔ w.a + w.b * m ≤ n - w.b := by
      rw [Nat.mul_succ]; omega
    by_cases h1 : w.a + w.b * (m + 1) ≤ n
    · have h2 : w.a + w.b * m ≤ n - w.b := hsub.mp h1
      have hdvd : w.b ∣ (n - w.a) ↔ w.b ∣ (n - w.b - w.a) := by
        have heq : n - w.a = (n - w.b - w.a) + w.b := by omega
        rw [heq, Nat.dvd_add_self_right]
      by_cases h3 : w.b ∣ (n - w.a)
      · have h4 : w.b ∣ (n - w.b - w.a) := hdvd.mp h3
        simp [h1, h2, h3, h4]
      · have h4 : ¬ w.b ∣ (n - w.b - w.a) := fun h ↦ h3 (hdvd.mpr h)
        simp [h1, h2, h3, h4]
    · have h2 : ¬ w.a + w.b * m ≤ n - w.b := fun h ↦ h1 (hsub.mpr h)
      simp [h1, h2]
  · have hnot : ¬ (w.a + w.b * (m + 1) ≤ n) := by rw [Nat.mul_succ]; omega
    simp [hbn, hnot]

/-- General tail shift lemma: any family `F` satisfying
`F m = varTail m + X^c F (m + 1) + X^d F m G m` with `G m = G M₀` (`m ≥ M₀`) and
`[z^0](X^d G M₀) = 0` satisfies `F (m + 1) = X^b F m` for `m ≥ M₀`. -/
theorem tailSeries_succ_eq_of_ge (w : SizeWeights) [hw : IsAdmissible w]
    (F G : ℕ → PowerSeries ℝ) (M₀ : ℕ)
    (hG_const : ∀ m : ℕ, M₀ ≤ m → G m = G M₀)
    (hG_zero : coeff 0 ((X : PowerSeries ℝ) ^ w.d * G M₀) = 0)
    (hF_eq : ∀ m : ℕ, F m = varTailSeries w m + (X : PowerSeries ℝ) ^ w.c * F (m + 1) +
      (X : PowerSeries ℝ) ^ w.d * F m * G m) :
    ∀ m : ℕ, M₀ ≤ m → F (m + 1) = (X : PowerSeries ℝ) ^ w.b * F m := by
  have hcoeff : ∀ n : ℕ, ∀ m : ℕ, M₀ ≤ m →
      coeff n (F (m + 1)) = coeff n ((X : PowerSeries ℝ) ^ w.b * F m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm
      have hm1 : M₀ ≤ m + 1 := hm.trans (Nat.le_succ m)
      have hlhs := congrArg (coeff n) (hF_eq (m + 1))
      have hrhs := congrArg (coeff n) (congrArg ((X : PowerSeries ℝ) ^ w.b * ·) (hF_eq m))
      have hmul_lhs : (X : PowerSeries ℝ) ^ w.d * F (m + 1) * G (m + 1) =
          F (m + 1) * ((X : PowerSeries ℝ) ^ w.d * G M₀) := by
        rw [hG_const (m + 1) hm1]; ring
      have hmul_rhs : (X : PowerSeries ℝ) ^ w.b * ((X : PowerSeries ℝ) ^ w.d * F m * G m) =
          ((X : PowerSeries ℝ) ^ w.b * F m) * ((X : PowerSeries ℝ) ^ w.d * G M₀) := by
        rw [hG_const m hm]; ring
      have hc1 : coeff n (varTailSeries w (m + 1)) =
          coeff n ((X : PowerSeries ℝ) ^ w.b * varTailSeries w m) :=
        congrArg (coeff n) (varTailSeries_succ_eq w m)
      have hc2 : coeff n ((X : PowerSeries ℝ) ^ w.c * F (m + 1 + 1)) =
          coeff n ((X : PowerSeries ℝ) ^ w.b *
            ((X : PowerSeries ℝ) ^ w.c * F (m + 1))) := by
        rw [← mul_assoc, mul_comm ((X : PowerSeries ℝ) ^ w.b) ((X : PowerSeries ℝ) ^ w.c),
          mul_assoc, coeff_X_pow_mul', coeff_X_pow_mul']
        split_ifs with hcn
        · exact ih (n - w.c) (by have := hw.abs_pos; omega) (m + 1) hm1
        · rfl
      have hc3 : coeff n ((X : PowerSeries ℝ) ^ w.d * F (m + 1) * G (m + 1)) =
          coeff n ((X : PowerSeries ℝ) ^ w.b * ((X : PowerSeries ℝ) ^ w.d * F m * G m)) := by
        rw [hmul_lhs, hmul_rhs, coeff_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun j k ↦ coeff j (F (m + 1)) * coeff k ((X : PowerSeries ℝ) ^ w.d * G M₀)),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun j k ↦ coeff j ((X : PowerSeries ℝ) ^ w.b * F m) *
              coeff k ((X : PowerSeries ℝ) ^ w.d * G M₀)),
          Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, hG_zero, mul_zero,
          mul_zero, add_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj) m hm]
      rw [map_add, map_add] at hlhs
      rw [mul_add, mul_add, map_add, map_add] at hrhs
      rw [hlhs, hrhs, hc1, hc2, hc3]
  intro m hm
  ext n
  exact hcoeff n m hm

theorem varTailSeries_onOpenDisc (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    (varTailSeries w m).OnOpenDisc 1 := by
  refine onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [coeff_varTailSeries]
  split_ifs <;> norm_num

theorem evalAt_varTailSeries (w : SizeWeights) [hw : IsAdmissible w] (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (varTailSeries w m).evalAt z = z ^ (w.a + w.b * m) / (1 - z ^ w.b) := by
  have hb : 1 - z ^ w.b ≠ 0 := fun h0 ↦ by
    have : ‖z‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt hw.succ_pos)]
  have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) (one_sub_X_pow_mul_varTailSeries w m)
  have hsub : ((1 - (X : PowerSeries ℝ) ^ w.b) : PowerSeries ℝ).OnOpenDisc 1 :=
    onOpenDisc_one.sub (onOpenDisc_X.pow w.b)
  rw [OnOpenDisc.evalAt_mul hsub (varTailSeries_onOpenDisc w m) hz,
    onOpenDisc_evalAt_sub onOpenDisc_one (onOpenDisc_X.pow w.b) hz, evalAt_one,
    onOpenDisc_evalAt_pow onOpenDisc_X w.b hz,
    onOpenDisc_evalAt_pow onOpenDisc_X (w.a + w.b * m) hz, evalAt_X] at h1
  rw [eq_div_iff hb]; linear_combination h1

end Papers.arxiv_1509_06139
