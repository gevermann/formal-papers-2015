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

public import Papers.arxiv_1509_06139.ImprovedSeries

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Improved Bounds Analytic Continuation and Asymptotics (Section 5)

This module completes Section 5 of Gittenberger and
Gołębiewski (`arXiv:1509.06139v1`):

1. **Analytic continuation and Puiseux propagation**: `exists_imp_step_continuation` propagates
   `HasHalfExp` backwards from `m = M` down to any `m ≤ M` for both `lImpUpperSeries` and
   (assuming `HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M)`) `lImpLowerSeries`.
2. **Asymptotic upper and lower bounds**: `lCount_limsup_le_cImpBar` and
   `lCount_liminf_ge_cImpUnder`.
3. **Nested radicals**: `impUpper_nested_radical_discriminant` (the repaired nested-radical
   recurrence) and `section5_nested_radical_literal_false` (counterexample to the literal
   innermost radical typo in `arxiv_ver.tex:745,750-751`).

## Source correspondence

- Section 5 (`arxiv_ver.tex:708-760`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Boundary Agreement and Single-Step Puiseux Propagation -/

private lemma eqOn_closedBall_sdiff_of_hasHalfExp {ρ φ R : ℝ} (hρ : 0 < ρ)
    (hφ0 : 0 ≤ φ) (hφπ : φ < Real.pi / 2) (hR1 : 1 < R)
    {f : ℂ → ℂ} {S : PowerSeries ℝ} {a b : ℝ} [HasNonnegCoeffs S]
    (hf : HasHalfExp ρ φ R f a b)
    (hball : Set.EqOn f (fun z : ℂ ↦ S.evalAt z) (Metric.ball 0 ρ))
    (hs : Summable (fun n : ℕ ↦ coeff n S * ρ ^ n)) :
    Set.EqOn f (fun z : ℂ ↦ S.evalAt z) (Metric.closedBall (0 : ℂ) ρ \ {(ρ : ℂ)}) := by
  rintro z ⟨hz_cb, hz_ne⟩
  have hΔ_mem : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R := by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
    refine Combinatorics.Analytic.closedBall_sdiff_one_subset_deltaDomain hφπ hR1 ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, div_le_one hρ]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
    · intro heq
      apply hz_ne
      have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      simpa [div_eq_one_iff_eq hρ_ne] using heq
  have hΔ_open : IsOpen (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R) :=
    Combinatorics.Analytic.isOpen_rescaledDeltaDomain hφ0 (hφπ.trans (half_lt_self Real.pi_pos))
  have hcont_fun : ContinuousAt f z :=
    hf.diff.continuousOn.continuousAt (hΔ_open.mem_nhds hΔ_mem)
  have hcont_ser : ContinuousWithinAt (fun u : ℂ ↦ S.evalAt u) (Metric.closedBall (0 : ℂ) ρ) z :=
    continuousOn_evalAt_closedBall_of_summable hs z hz_cb
  let u : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z
  have hu_tend : Tendsto u atTop (𝓝 z) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hct : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z) atTop
        (𝓝 ((1 : ℂ) * z)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using ht)).mul_const z
    simpa [u, one_mul] using hct
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) ρ := fun n ↦ by
    have hz_le : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hc_pos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn2.le
      linarith
    have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
      linarith
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos]
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hz_pos
    · rw [← h0, mul_zero]; exact hρ
    · calc (1 - 1 / ((n : ℝ) + 2)) * ‖z‖ < 1 * ‖z‖ := mul_lt_mul_of_pos_right hc_lt hz_pos
        _ = ‖z‖ := one_mul _
        _ ≤ ρ := hz_le
  have heq_u : (fun n : ℕ ↦ f (u n)) = fun n ↦ S.evalAt (u n) :=
    funext fun n ↦ hball (hu_ball n)
  have ht1 : Tendsto (fun n : ℕ ↦ f (u n)) atTop (𝓝 (f z)) :=
    hcont_fun.tendsto.comp hu_tend
  have ht2 : Tendsto (fun n : ℕ ↦ S.evalAt (u n)) atTop (𝓝 (S.evalAt z)) :=
    hcont_ser.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu_tend, Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_ball n)⟩)
  rw [← heq_u] at ht2
  exact tendsto_nhds_unique ht1 ht2

private lemma evalAt_rho_eq_of_hasHalfExp {ρ φ R : ℝ} (hρ : 0 < ρ)
    (hφ0 : 0 ≤ φ) (hφπ : φ < Real.pi / 2) (hR1 : 1 ≤ R)
    {f : ℂ → ℂ} {S : PowerSeries ℝ} {a b : ℝ} [HasNonnegCoeffs S]
    (hf : HasHalfExp ρ φ R f a b)
    (hball : Set.EqOn f (fun z : ℂ ↦ S.evalAt z) (Metric.ball 0 ρ))
    (hs : Summable (fun n : ℕ ↦ coeff n S * ρ ^ n)) :
    a = S.evalAt ρ := by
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
  have hu_Δ : ∀ n : ℕ, u n ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R :=
    fun n ↦ ball_subset_rescaledDeltaDomain hρ hφπ hR1 (hu_ball n)
  have ht1 : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (a : ℂ)) :=
    (hf.tendsto_nhdsWithin_rho hρ hφ0).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hu_Δ⟩)
  have hcont : ContinuousWithinAt (fun z : ℂ ↦ S.evalAt z)
      (Metric.closedBall (0 : ℂ) ρ) (ρ : ℂ) :=
    continuousOn_evalAt_closedBall_of_summable hs (ρ : ℂ)
      (by simp [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hρ.le])
  have ht2 : Tendsto (fun n ↦ S.evalAt (u n)) atTop (𝓝 ((S.evalAt ρ : ℝ) : ℂ)) := by
    rw [← evalAt_complex_ofReal]
    exact hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu_tend, Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_ball n)⟩)
  have hfun : (fun n ↦ f (u n)) = fun n ↦ S.evalAt (u n) := funext fun n ↦ hball (hu_ball n)
  rw [hfun] at ht1
  exact Complex.ofReal_inj.mp (tendsto_nhds_unique ht1 ht2)

private lemma exists_imp_step_continuation (w : SizeWeights) [hw : IsAdmissible w]
    {m : ℕ} {R_next cNext dNext : ℝ} (hR1 : 1 < R_next)
    {fNext : ℂ → ℂ} {SNext SC : PowerSeries ℝ} [HasNonnegCoeffs SNext] [HasNonnegCoeffs SC]
    (hfNext : HasHalfExp (rho w) (lInfPhi w) R_next fNext cNext dNext)
    (hballNext : Set.EqOn fNext (fun z : ℂ ↦ SNext.evalAt z) (Metric.ball 0 (rho w)))
    (hSNext_le : ∀ n : ℕ, coeff n SNext ≤ coeff n (lInfSeries w))
    (hc_bound : 0 ≤ cNext ∧ cNext ≤ aInf w)
    (hC_eq : SC = varBoundedSeries w m + (X : PowerSeries ℝ) ^ w.c * SNext +
      (X : PowerSeries ℝ) ^ w.d * SC ^ 2)
    (hC_le : ∀ n : ℕ, coeff n SC ≤ coeff n (lInfSeries w)) :
    let ga := (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) + (rho w) ^ w.c * cNext
    let Da := 1 - 4 * (rho w) ^ w.d * ga
    let cCur := (1 - Real.sqrt Da) / (2 * (rho w) ^ w.d)
    let dCur := (rho w) ^ w.c * dNext / Real.sqrt Da
    ∃ R : ℝ, 1 < R ∧ R ≤ R_next ∧ rho w * R < 1 ∧
      ∃ f : ℂ → ℂ, HasHalfExp (rho w) (lInfPhi w) R f cCur dCur ∧
        Set.EqOn f (fun z : ℂ ↦ SC.evalAt z) (Metric.ball 0 (rho w)) := by
  intro ga Da cCur dCur
  have hρ := rho_pos w
  have hφ0 := (lInfPhi_pos w).le
  have hφπ := lInfPhi_lt_pi_div_two w
  have hs_next := summable_rho_of_coeff_le_lInf w hSNext_le
  have hSC_disc := onOpenDisc_rho_of_coeff_le_lInf w hC_le
  have hSNext_disc := onOpenDisc_rho_of_coeff_le_lInf w hSNext_le
  have hcNext_eq : cNext = SNext.evalAt (rho w) :=
    evalAt_rho_eq_of_hasHalfExp hρ hφ0 hφπ hR1.le hfNext hballNext hs_next
  let G : ℂ → ℂ := fun z ↦ (∑ j ∈ Finset.range m, z ^ (w.a + w.b * j)) + z ^ w.c * fNext z
  let D : ℂ → ℂ := fun z ↦ 1 - 4 * z ^ w.d * G z
  have hDa_bounds := disc_rho_step_bounds w m hc_bound.1 hc_bound.2
  have hDa_pos : 0 < Da := (pow_pos hρ _).trans hDa_bounds.1
  have hD_cont : ContinuousOn D
      (Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R_next ∩
        Metric.ball (0 : ℂ) 1) := by
    have hdiffG : DifferentiableOn ℂ G
        (Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R_next ∩
          Metric.ball (0 : ℂ) 1) := by
      have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range m, z ^ (w.a + w.b * j))
          Set.univ := by fun_prop
      have h2 : DifferentiableOn ℂ fNext
          (Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R_next ∩
            Metric.ball (0 : ℂ) 1) := hfNext.diff.mono Set.inter_subset_left
      exact (h1.mono (Set.subset_univ _)).add ((differentiableOn_id.pow w.c).mul h2)
    exact (differentiableOn_const 1 |>.sub
      ((differentiableOn_const 4 |>.mul (differentiableOn_id.pow w.d)).mul hdiffG)).continuousOn
  have hD_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) (rho w) \ {(rho w : ℂ)}, 0 < (D z).re := by
    intro z hz
    have hz_norm : ‖z‖ ≤ rho w := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hf_eq := eqOn_closedBall_sdiff_of_hasHalfExp hρ hφ0 hφπ hR1 hfNext hballNext hs_next hz
    have hnorm_f : ‖fNext z‖ ≤ aInf w := by
      rw [hf_eq]
      calc ‖SNext.evalAt z‖ ≤ SNext.evalAt (rho w) := norm_evalAt_le_of_summable hs_next hz_norm
        _ = cNext := hcNext_eq.symm
        _ ≤ aInf w := hc_bound.2
    have hnorm_v : ‖∑ j ∈ Finset.range m, z ^ (w.a + w.b * j)‖ ≤
        ∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j) := by
      calc ‖∑ j ∈ Finset.range m, z ^ (w.a + w.b * j)‖
          ≤ ∑ j ∈ Finset.range m, ‖z ^ (w.a + w.b * j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz_norm _
    have hnorm_G : ‖G z‖ ≤ (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
        (rho w) ^ w.c * aInf w := by
      dsimp only [G]
      calc ‖(∑ j ∈ Finset.range m, z ^ (w.a + w.b * j)) + z ^ w.c * fNext z‖
          ≤ ‖∑ j ∈ Finset.range m, z ^ (w.a + w.b * j)‖ + ‖z ^ w.c * fNext z‖ :=
            norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) + (rho w) ^ w.c * aInf w := by
            refine add_le_add hnorm_v ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_norm w.c) hnorm_f
              (norm_nonneg _) (pow_nonneg hρ.le w.c)
    have hbd : ‖4 * z ^ w.d * G z‖ < 1 := by
      have hga_lt : (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) + (rho w) ^ w.c * aInf w <
          (rho w) ^ w.a / (1 - (rho w) ^ w.b) + (rho w) ^ w.c * aInf w := by
        linarith [sum_varBounded_rho_lt w m]
      have hG_nn : 0 ≤ (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
          (rho w) ^ w.c * aInf w :=
        add_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg hρ.le _)
          (mul_nonneg (pow_nonneg hρ.le _) (aInf_pos w).le)
      have h4_eq := four_rho_d_lim_eq w
      have h4_lt1 : 4 * (rho w) ^ w.d *
          ((rho w) ^ w.a / (1 - (rho w) ^ w.b) + (rho w) ^ w.c * aInf w) < 1 := by
        have hp : 0 < (rho w) ^ (2 * w.c) := pow_pos hρ _
        linarith
      rw [norm_mul, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
      calc 4 * ‖z‖ ^ w.d * ‖G z‖
          ≤ 4 * (rho w) ^ w.d * ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
              (rho w) ^ w.c * aInf w) := by
            have h4nn : (0 : ℝ) ≤ 4 := by norm_num
            have hpow : ‖z‖ ^ w.d ≤ (rho w) ^ w.d := pow_le_pow_left₀ (norm_nonneg z) hz_norm _
            gcongr
        _ ≤ 4 * (rho w) ^ w.d *
              ((rho w) ^ w.a / (1 - (rho w) ^ w.b) + (rho w) ^ w.c * aInf w) := by
            by_cases hd0 : w.d = 0
            · simp only [hd0, pow_zero, mul_one]; linarith
            · have hrd : 0 < 4 * (rho w) ^ w.d := by positivity
              exact mul_le_mul_of_nonneg_left hga_lt.le hrd.le
        _ < 1 := h4_lt1
    have hre : (4 * z ^ w.d * G z).re ≤ ‖4 * z ^ w.d * G z‖ := Complex.re_le_norm _
    dsimp only [D]; simp only [Complex.sub_re, Complex.one_re]; linarith
  have hD_lim : ∃ c : ℝ, 0 < c ∧
      Tendsto D (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R_next]
        (rho w : ℂ)) (𝓝 (c : ℂ)) := by
    refine ⟨Da, hDa_pos, ?_⟩
    have hf_lim := hfNext.tendsto_nhdsWithin_rho hρ hφ0
    have hpow_lim : ∀ k : ℕ, Tendsto (fun z : ℂ ↦ z ^ k)
        (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R_next] (rho w : ℂ))
        (𝓝 (((rho w) ^ k : ℝ) : ℂ)) := fun k ↦ by
      simpa using ((continuous_pow k).continuousAt (x := (rho w : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hsum_lim : Tendsto (fun z : ℂ ↦ ∑ j ∈ Finset.range m, z ^ (w.a + w.b * j))
        (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R_next] (rho w : ℂ))
        (𝓝 ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j) : ℝ) : ℂ)) := by
      have hc : Continuous fun z : ℂ ↦ ∑ j ∈ Finset.range m, z ^ (w.a + w.b * j) := by fun_prop
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub
      (((tendsto_const_nhds (x := (4 : ℂ))).mul (hpow_lim w.d)).mul
        (hsum_lim.add ((hpow_lim w.c).mul hf_lim)))
    simpa only [Da, ga, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_add] using ht
  obtain ⟨R, hR1', hR_le, hρR_lt1, hD_pos⟩ := exists_rescaledDeltaDomain_re_pos_on w hR1
    (rho_lt_one w) (fun (_ : Unit) z ↦ D z) (fun _ ↦ hD_cont) (fun _ ↦ hD_cb) (fun _ ↦ hD_lim)
  let Δ := Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R
  have hG_exp : HasHalfExp (rho w) (lInfPhi w) R G ga ((rho w) ^ w.c * dNext) := by
    have hvar : HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ ∑ j ∈ Finset.range m, z ^ (w.a + w.b * j))
        (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) 0 := by
      simpa only [Finset.sum_const_zero] using
        HasHalfExp.sum (Finset.range m) fun j _ ↦ hasHalfExp_pow hρ hR1' (w.a + w.b * j)
    have hmul := (hasHalfExp_pow hρ hR1' w.c).mul hρ hφ0 (hfNext.mono le_rfl hR_le)
    simpa only [zero_mul, add_zero, zero_add, ga] using hvar.add hmul
  have hD_exp : HasHalfExp (rho w) (lInfPhi w) R D Da (-4 * (rho w) ^ w.d *
      ((rho w) ^ w.c * dNext)) := by
    have h4G := hG_exp.const_mul (-4)
    have hmul := (hasHalfExp_pow hρ hR1' w.d).mul hρ hφ0 h4G
    have hadd := (hasHalfExp_const (rho w) (lInfPhi w) R 1).add hmul
    have hfun : (fun z : ℂ ↦ (1 : ℝ) + z ^ w.d * ((-4 : ℝ) * G z)) = D := by
      ext z; dsimp only [D]; push_cast; ring
    have ha_eq : (1 : ℝ) + (rho w) ^ w.d * (-4 * ga) = Da := by dsimp only [Da]; ring
    have hb_eq : 0 + ((rho w) ^ w.d * (-4 * ((rho w) ^ w.c * dNext)) + 0 * (-4 * ga)) =
        -4 * (rho w) ^ w.d * ((rho w) ^ w.c * dNext) := by ring
    rw [hfun, ha_eq, hb_eq] at hadd
    exact hadd
  have hD_slit : ∀ z ∈ Δ, D z ∈ Complex.slitPlane := fun z hz ↦ Or.inl (hD_pos z hz ())
  have hsqrtD_exp := hD_exp.sqrt hρ hφ0 hDa_pos hD_slit
  let f : ℂ → ℂ := fun z ↦ 2 * G z / (1 + (D z) ^ (1 / 2 : ℂ))
  have hDa_ne : Real.sqrt Da ≠ 0 := (Real.sqrt_pos.mpr hDa_pos).ne'
  have h1s_ne : 1 + Real.sqrt Da ≠ 0 := by
    have : 0 ≤ Real.sqrt Da := Real.sqrt_nonneg _; linarith
  have hinv_exp : HasHalfExp (rho w) (lInfPhi w) R (fun z : ℂ ↦ (1 + (D z) ^ (1 / 2 : ℂ))⁻¹)
      (1 + Real.sqrt Da)⁻¹
      (-((-4 * (rho w) ^ w.d * ((rho w) ^ w.c * dNext)) / (2 * Real.sqrt Da)) /
        (1 + Real.sqrt Da) ^ 2) := by
    have h1sub : HasHalfExp (rho w) (lInfPhi w) R (fun z : ℂ ↦ 1 - (D z) ^ (1 / 2 : ℂ))
        (1 - Real.sqrt Da)
        (-((-4 * (rho w) ^ w.d * ((rho w) ^ w.c * dNext)) / (2 * Real.sqrt Da))) := by
      have hneg := hsqrtD_exp.const_mul (-1)
      have hadd := (hasHalfExp_const (rho w) (lInfPhi w) R 1).add hneg
      have hfun : (fun z : ℂ ↦ (1 : ℝ) + ((-1 : ℝ) : ℂ) * (D z) ^ (1 / 2 : ℂ)) =
          fun z : ℂ ↦ 1 - (D z) ^ (1 / 2 : ℂ) := by
        ext z; push_cast; ring
      have ha_eq : (1 : ℝ) + (-1 : ℝ) * Real.sqrt Da = 1 - Real.sqrt Da := by ring
      have hb_eq : 0 + (-1 : ℝ) * (-4 * (rho w) ^ w.d * ((rho w) ^ w.c * dNext) /
            (2 * Real.sqrt Da)) =
          -((-4 * (rho w) ^ w.d * ((rho w) ^ w.c * dNext)) / (2 * Real.sqrt Da)) := by ring
      rw [hfun, ha_eq, hb_eq] at hadd
      exact hadd
    have hne_pt : (1 - Real.sqrt Da) ≠ 2 := by
      have : 0 ≤ Real.sqrt Da := Real.sqrt_nonneg _; linarith
    have hne_dom : ∀ z ∈ Δ, (2 : ℂ) - (1 - (D z) ^ (1 / 2 : ℂ)) ≠ 0 := fun z hz h0 ↦ by
      have hre := re_cpow_half_pos_of_mem_slitPlane (hD_slit z hz)
      have h1 : (2 - (1 - (D z) ^ (1 / 2 : ℂ))).re = 1 + ((D z) ^ (1 / 2 : ℂ)).re := by
        simp only [Complex.sub_re, Complex.re_ofNat, Complex.one_re]; ring
      rw [h0, Complex.zero_re] at h1
      linarith
    have hinv := h1sub.inv_sub hρ hφ0 2 hne_pt hne_dom
    have hfun : (fun z : ℂ ↦ (((2 : ℝ) : ℂ) - (1 - (D z) ^ (1 / 2 : ℂ)))⁻¹) =
        fun z : ℂ ↦ (1 + (D z) ^ (1 / 2 : ℂ))⁻¹ := by
      ext z; push_cast; congr 1; ring
    have ha_eq : (2 - (1 - Real.sqrt Da))⁻¹ = (1 + Real.sqrt Da)⁻¹ := by congr 1; ring
    have hb_eq : 2 - (1 - Real.sqrt Da) = 1 + Real.sqrt Da := by ring
    rw [hfun, ha_eq, hb_eq] at hinv
    exact hinv
  have hf_exp : HasHalfExp (rho w) (lInfPhi w) R f cCur dCur := by
    have h2G := hG_exp.const_mul 2
    have hmul := h2G.mul hρ hφ0 hinv_exp
    have hfun : (fun z : ℂ ↦ ((2 : ℝ) : ℂ) * G z * (1 + (D z) ^ (1 / 2 : ℂ))⁻¹) = f := by
      ext z; dsimp only [f]; simp [div_eq_mul_inv]
    have h4ga : 4 * (rho w) ^ w.d * ga = 1 - Da := by dsimp only [Da]; ring
    have hsq : Real.sqrt Da ^ 2 = Da := Real.sq_sqrt hDa_pos.le
    have ha_eq : 2 * ga * (1 + Real.sqrt Da)⁻¹ = cCur := by
      dsimp only [cCur]
      field_simp [(pow_pos hρ w.d).ne', h1s_ne]
      linarith
    have hb_eq : 2 * ga * (-((-4 * (rho w) ^ w.d * ((rho w) ^ w.c * dNext)) /
            (2 * Real.sqrt Da)) / (1 + Real.sqrt Da) ^ 2) +
          2 * ((rho w) ^ w.c * dNext) * (1 + Real.sqrt Da)⁻¹ = dCur := by
      have h_alg : 2 * ga * (-((-4 * (rho w) ^ w.d * ((rho w) ^ w.c * dNext)) /
              (2 * Real.sqrt Da)) / (1 + Real.sqrt Da) ^ 2) +
            2 * ((rho w) ^ w.c * dNext) * (1 + Real.sqrt Da)⁻¹ =
          (4 * (rho w) ^ w.d * ga + 2 * Real.sqrt Da * (1 + Real.sqrt Da)) *
            ((rho w) ^ w.c * dNext) / (Real.sqrt Da * (1 + Real.sqrt Da) ^ 2) := by
        field_simp [hDa_ne, h1s_ne]
      have h1mDa : 1 - Da = 1 - Real.sqrt Da ^ 2 := by rw [hsq]
      rw [h_alg, h4ga, h1mDa]
      dsimp only [dCur]
      field_simp [hDa_ne, h1s_ne]
      ring
    rw [hfun, ha_eq, hb_eq] at hmul
    exact hmul
  have hf_rel : ∀ z ∈ Δ,
      D z ∈ Complex.slitPlane ∧ (D z) ^ (1 / 2 : ℂ) = 1 - 2 * z ^ w.d * f z := by
    intro z hz
    have hslit := hD_slit z hz
    have hsq : ((D z) ^ (1 / 2 : ℂ)) ^ 2 = D z := by
      simpa [sq] using (Complex.cpow_nat_mul (D z) 2 (1 / 2 : ℂ)).symm
    have hden_ne : 1 + (D z) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := re_cpow_half_pos_of_mem_slitPlane hslit
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have h1sub : 4 * z ^ w.d * G z = (1 - (D z) ^ (1 / 2 : ℂ)) * (1 + (D z) ^ (1 / 2 : ℂ)) := by
      calc 4 * z ^ w.d * G z = 1 - D z := by dsimp only [D]; ring
        _ = 1 - ((D z) ^ (1 / 2 : ℂ)) ^ 2 := by rw [hsq]
        _ = (1 - (D z) ^ (1 / 2 : ℂ)) * (1 + (D z) ^ (1 / 2 : ℂ)) := by ring
    refine ⟨hslit, ?_⟩
    dsimp only [f]
    rw [show (1 : ℂ) - 2 * z ^ w.d * (2 * G z / (1 + (D z) ^ (1 / 2 : ℂ))) =
        ((1 + (D z) ^ (1 / 2 : ℂ)) - 2 * z ^ w.d * (2 * G z)) / (1 + (D z) ^ (1 / 2 : ℂ)) by
      field_simp [hden_ne]]
    rw [eq_div_iff hden_ne]
    calc (D z) ^ (1 / 2 : ℂ) * (1 + (D z) ^ (1 / 2 : ℂ))
        = (1 + (D z) ^ (1 / 2 : ℂ)) -
            (1 - (D z) ^ (1 / 2 : ℂ)) * (1 + (D z) ^ (1 / 2 : ℂ)) := by ring
      _ = (1 + (D z) ^ (1 / 2 : ℂ)) - 4 * z ^ w.d * G z := by rw [← h1sub]
      _ = (1 + (D z) ^ (1 / 2 : ℂ)) - 2 * z ^ w.d * (2 * G z) := by ring
  have hball : Set.EqOn f (fun z : ℂ ↦ SC.evalAt z) (Metric.ball 0 (rho w)) := by
    let B : Set ℂ := Metric.ball (0 : ℂ) (rho w)
    let g₁ : ℂ → ℂ := fun z ↦ 1 - 2 * z ^ w.d * SC.evalAt z
    let sD : ℂ → ℂ := fun z ↦ (D z) ^ (1 / 2 : ℂ)
    have hB_sub_Δ : B ⊆ Δ := ball_subset_rescaledDeltaDomain hρ hφπ hR1'.le
    have hg₁_sq : ∀ z ∈ B, g₁ z ^ 2 = sD z ^ 2 := fun z hz ↦ by
      have hz_norm : ‖z‖ < rho w := by simpa [B, Metric.mem_ball, dist_zero_right] using hz
      have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
      have hvar := varBoundedSeries_onOpenDisc w m (rho w)
      have hnext_z : fNext z = SNext.evalAt z := hballNext hz
      have hev := congrArg (fun p : PowerSeries ℝ ↦ p.evalAt z) hC_eq
      rw [OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hSNext_disc))
          ((hX.pow w.d).mul (hSC_disc.pow 2)) hz_norm,
        OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hSNext_disc) hz_norm,
        OnOpenDisc.evalAt_mul (hX.pow w.c) hSNext_disc hz_norm,
        OnOpenDisc.evalAt_mul (hX.pow w.d) (hSC_disc.pow 2) hz_norm,
        onOpenDisc_evalAt_pow hX w.c hz_norm, onOpenDisc_evalAt_pow hX w.d hz_norm,
        onOpenDisc_evalAt_pow hSC_disc 2 hz_norm, evalAt_X,
        evalAt_varBoundedSeries w m z, ← hnext_z] at hev
      have hev' : SC.evalAt z - z ^ w.d * SC.evalAt z ^ 2 = G z := by
        dsimp only [G]; linear_combination hev
      have hsq_sD : sD z ^ 2 = D z := by
        simpa [sD, sq] using (Complex.cpow_nat_mul (D z) 2 (1 / 2 : ℂ)).symm
      calc g₁ z ^ 2 = 1 - 4 * z ^ w.d * (SC.evalAt z - z ^ w.d * SC.evalAt z ^ 2) := by
              dsimp only [g₁]; ring
        _ = 1 - 4 * z ^ w.d * G z := by rw [hev']
        _ = sD z ^ 2 := by rw [hsq_sD]
    have hg₁_0 : g₁ 0 = sD 0 := by
      have hD0 : D 0 = 1 := by
        rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
        · have ha_pos : 0 < w.a := by have := hw.add_pos; omega
          have hG0 : G 0 = 0 := by
            dsimp only [G]
            rw [zero_pow (Nat.ne_of_gt hw.abs_pos), zero_mul, add_zero]
            exact Finset.sum_eq_zero fun j _ ↦ zero_pow (by omega)
          dsimp only [D]; rw [hG0, mul_zero, sub_zero]
        · dsimp only [D]; rw [zero_pow hdpos.ne', mul_zero, zero_mul, sub_zero]
      have hg0 : g₁ 0 = 1 := by
        rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
        · have ha_pos : 0 < w.a := by have := hw.add_pos; omega
          have hC0 : coeff 0 SC = 0 := by
            have h1 := hC_le 0
            have h2 : coeff 0 (lInfSeries w) = 0 := coeff_zero_lInfSeries_of_a_pos ha_pos
            have h3 := coeff_nonneg SC 0
            linarith
          have hs0 := hSC_disc.hasSum_evalAt (b := (0 : ℂ)) (by simpa using hρ)
          have hev0 : SC.evalAt (0 : ℂ) = 0 := by
            rw [← hs0.tsum_eq, tsum_eq_single 0]
            · simp [hC0]
            · intro k hk; simp [zero_pow hk]
          dsimp only [g₁]; rw [hd0, pow_zero, hev0, mul_zero, sub_zero]
        · dsimp only [g₁]; rw [zero_pow hdpos.ne', mul_zero, zero_mul, sub_zero]
      dsimp only [sD]
      rw [hD0, Complex.one_cpow, hg0]
    have hsD_ne : ∀ z ∈ B, sD z ≠ 0 := fun z hz h0 ↦ by
      have hre := re_cpow_half_pos_of_mem_slitPlane (hD_slit z (hB_sub_Δ hz))
      rw [show (D z) ^ (1 / 2 : ℂ) = sD z from rfl, h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hg₁_cont : ContinuousOn g₁ B :=
      (differentiableOn_const 1 |>.sub ((differentiableOn_const 2 |>.mul
        (differentiableOn_id.pow w.d)).mul
        (differentiableOn_evalAt_ball hρ (rho_le_radius_of_coeff_le_lInf w hC_le)))).continuousOn
    have hsD_cont : ContinuousOn sD B := (hsqrtD_exp.diff.mono hB_sub_Δ).continuousOn
    let S₁ : Set ℂ := {z | g₁ z - sD z = 0}
    let S₂ : Set ℂ := {z | g₁ z + sD z = 0}
    have hB_pre : IsPreconnected B := (convex_ball (0 : ℂ) (rho w)).isPreconnected
    have hB_sub : B ⊆ S₁ ∪ S₂ := fun z hz ↦ by
      have : (g₁ z - sD z) * (g₁ z + sD z) = 0 := by linear_combination hg₁_sq z hz
      exact mul_eq_zero.mp this
    have hS₁_closed : IsClosed (Subtype.val ⁻¹' S₁ : Set B) :=
      isClosed_eq ((hg₁_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).sub
        (hsD_cont.comp_continuous continuous_subtype_val fun x ↦ x.2)) continuous_const
    have hS₂_closed : IsClosed (Subtype.val ⁻¹' S₂ : Set B) :=
      isClosed_eq ((hg₁_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).add
        (hsD_cont.comp_continuous continuous_subtype_val fun x ↦ x.2)) continuous_const
    have hpre_sub : IsPreconnected (Set.univ : Set B) :=
      (Subtype.preconnectedSpace hB_pre).isPreconnected_univ
    have hsub_univ : (Set.univ : Set B) ⊆ (Subtype.val ⁻¹' S₁) ∪ (Subtype.val ⁻¹' S₂) :=
      fun x _ ↦ hB_sub x.2
    have hdisj_pair : (Subtype.val ⁻¹' S₁ : Set B) ∩ (Subtype.val ⁻¹' S₂) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have h1' : g₁ x.1 - sD x.1 = 0 := h1
      have h2' : g₁ x.1 + sD x.1 = 0 := h2
      have hs0 : sD x.1 = 0 := mul_left_cancel₀ two_ne_zero (by linear_combination h2' - h1')
      exact hsD_ne x.1 x.2 hs0
    have hcov_or := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp hpre_sub
      (Subtype.val ⁻¹' S₁) (Subtype.val ⁻¹' S₂) hS₁_closed hS₂_closed hsub_univ
      (Set.disjoint_iff_inter_eq_empty.mpr hdisj_pair)
    have hg₁_eq_sD : ∀ z ∈ B, g₁ z = sD z := by
      rcases hcov_or with h1 | h2
      · intro z hz; exact sub_eq_zero.mp (h1 (Set.mem_univ (⟨z, hz⟩ : B)))
      · exfalso
        have h0_mem : (⟨0, Metric.mem_ball_self hρ⟩ : B) ∈
            (Subtype.val ⁻¹' S₁ : Set B) ∩ (Subtype.val ⁻¹' S₂) :=
          ⟨sub_eq_zero.mpr hg₁_0, h2 (Set.mem_univ _)⟩
        rw [hdisj_pair] at h0_mem
        exact h0_mem
    intro z hz
    have hrel := hf_rel z (hB_sub_Δ hz)
    have h1 : 1 - 2 * z ^ w.d * f z = sD z := hrel.2.symm
    have h2 : 1 - 2 * z ^ w.d * SC.evalAt z = sD z := hg₁_eq_sD z hz
    have hden_ne : 1 + sD z ≠ 0 := fun h0 ↦ by
      have hre := re_cpow_half_pos_of_mem_slitPlane (hD_slit z (hB_sub_Δ hz))
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have hnext_z : fNext z = SNext.evalAt z := hballNext hz
    have hev := congrArg (fun p : PowerSeries ℝ ↦ p.evalAt z) hC_eq
    have hz_norm : ‖z‖ < rho w := by simpa [B, Metric.mem_ball, dist_zero_right] using hz
    have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
    have hvar := varBoundedSeries_onOpenDisc w m (rho w)
    rw [OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hSNext_disc))
        ((hX.pow w.d).mul (hSC_disc.pow 2)) hz_norm,
      OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hSNext_disc) hz_norm,
      OnOpenDisc.evalAt_mul (hX.pow w.c) hSNext_disc hz_norm,
      OnOpenDisc.evalAt_mul (hX.pow w.d) (hSC_disc.pow 2) hz_norm,
      onOpenDisc_evalAt_pow hX w.c hz_norm, onOpenDisc_evalAt_pow hX w.d hz_norm,
      onOpenDisc_evalAt_pow hSC_disc 2 hz_norm, evalAt_X,
      evalAt_varBoundedSeries w m z, ← hnext_z] at hev
    have hmul_f : f z * (1 + sD z) = 2 * G z := by
      dsimp only [f, sD]
      rw [div_mul_cancel₀ _ hden_ne]
    have hmul_SC : SC.evalAt z * (1 + sD z) = 2 * G z := by
      calc SC.evalAt z * (1 + sD z) = SC.evalAt z * (2 - 2 * z ^ w.d * SC.evalAt z) := by
            rw [← h2]; ring
        _ = 2 * (SC.evalAt z - z ^ w.d * SC.evalAt z ^ 2) := by ring
        _ = 2 * G z := by dsimp only [G]; linear_combination 2 * hev
    exact mul_right_cancel₀ hden_ne (hmul_f.trans hmul_SC.symm)
  exact ⟨R, hR1', hR_le, hρR_lt1, f, hf_exp, hball⟩

/-! ### Improved Upper and Lower Asymptotic Bounds -/

private lemma exists_lImpUpperContinuation (w : SizeWeights) [IsAdmissible w] (h M : ℕ) :
    ∀ d : ℕ, d ≤ M →
      ∃ R : ℝ, 1 < R ∧ rho w * R < 1 ∧
        ∃ f : ℂ → ℂ,
          HasHalfExp (rho w) (lInfPhi w) R f
            (cImpUpper w h M (M - d)) (dImpUpper w h M (M - d)) ∧
          Set.EqOn f (fun z : ℂ ↦ (lImpUpperSeries w h M (M - d)).evalAt z)
            (Metric.ball 0 (rho w)) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨min (kBoundedRadius w h) ((1 + rho w) / (2 * rho w)), ?_, ?_,
      fun z ↦ lInfFun w z - kBoundedFun w h M z, ?_, ?_⟩
    · refine lt_min (one_lt_kBoundedRadius w h) ?_
      rw [lt_div_iff₀ (mul_pos zero_lt_two (rho_pos w))]
      linarith [rho_lt_one w]
    · have hle : min (kBoundedRadius w h) ((1 + rho w) / (2 * rho w)) ≤
          (1 + rho w) / (2 * rho w) := min_le_right _ _
      calc rho w * min (kBoundedRadius w h) ((1 + rho w) / (2 * rho w))
          ≤ rho w * ((1 + rho w) / (2 * rho w)) := mul_le_mul_of_nonneg_left hle (rho_pos w).le
        _ = (1 + rho w) / 2 := by field_simp [(rho_pos w).ne']
        _ < 1 := by linarith [rho_lt_one w]
    · rw [Nat.sub_zero, cImpUpper_ge w h (le_refl M), dImpUpper_ge w h (le_refl M)]
      have hR1 : min (kBoundedRadius w h) ((1 + rho w) / (2 * rho w)) ≤ lInfRadius w :=
        (min_le_left _ _).trans (kBoundedRadius_le_lInfRadius w h)
      have hR2 : min (kBoundedRadius w h) ((1 + rho w) / (2 * rho w)) ≤ kBoundedRadius w h :=
        min_le_left _ _
      exact ((lInfFun_hasHalfExp w).mono le_rfl hR1).sub
        ((kBoundedFun_hasHalfExp w h M).mono le_rfl hR2)
    · intro z hz
      dsimp only
      have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [Nat.sub_zero, lImpUpperSeries_eq_of_le w h (le_refl M),
        onOpenDisc_evalAt_sub (lInfSeries_onOpenDisc_rho w)
          (kBoundedSeries_onOpenDisc_rho w h M) hz_norm,
        lInfFun_eqOn_ball w hz, kBoundedFun_eqOn_ball w h M hz]
  | succ d ih =>
    intro hd
    have hlt : M - (d + 1) < M := by omega
    have hsucc : M - (d + 1) + 1 = M - d := by omega
    obtain ⟨R_next, hR1, _, fNext, hfNext, hballNext⟩ := ih (by omega)
    have hc_bd := cImpUpper_nonneg_lt_aInf w h M (by omega : M - d ≤ M)
    obtain ⟨R, hR1', _, hR_cap', f, hf_exp, hball⟩ := exists_imp_step_continuation w
      (m := M - (d + 1)) hR1 hfNext hballNext
      (fun n ↦ coeff_lImpUpperSeries_le_lInf w h M (M - d) n)
      ⟨hc_bd.1, hc_bd.2.le⟩
      (by simpa only [hsucc] using lImpUpperSeries_eq_of_lt w h hlt)
      (fun n ↦ coeff_lImpUpperSeries_le_lInf w h M (M - (d + 1)) n)
    rw [cImpUpper_lt w h hlt, dImpUpper_lt w h hlt, hsucc]
    exact ⟨R, hR1', hR_cap', f, hf_exp, hball⟩

/-- Improved Section 5 asymptotic upper bound (`arxiv_ver.tex:724-759`): for every admissible
weight `w` and all `h, M, m : ℕ` with `m ≤ M`,
`limsup_{n → ∞} [z^n] L_m(z) / (cImpBar w h M m n^{-3/2} ρ^{-n}) ≤ 1`. -/
theorem lCount_limsup_le_cImpBar (w : SizeWeights) [IsAdmissible w] (h M : ℕ) {m : ℕ}
    (hm : m ≤ M) :
    atTop.limsup
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ 1 := by
  obtain ⟨R, hR1, _, f, hf_exp, hball⟩ := exists_lImpUpperContinuation w h M (M - m) (by omega)
  rw [Nat.sub_sub_self hm] at hf_exp hball
  let S : PowerSeries ℝ := lImpUpperSeries w h M m
  have hc_pos : 0 < cImpBar w h M m := cImpBar_pos w h M hm
  have hd_ne : dImpUpper w h M m ≠ 0 := (dImpUpper_neg w h M hm).ne
  have hdisc_S := onOpenDisc_rho_of_coeff_le_lInf w (coeff_lImpUpperSeries_le_lInf w h M m)
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ ((coeff (R := ℝ) n S : ℝ) : ℂ) * z ^ n) (f z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rho_pos w)] with z hz
    have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsum := hdisc_S.hasSum_evalAt hz_norm
    rw [hball hz]
    simpa only [Complex.real_smul] using hsum
  have heqv := hf_exp.isEquivalent_coeff (lInfPhi_pos w) (lInfPhi_lt_pi_div_two w)
    hR1 (rho_pos w) hd_ne hc
  have heqv' : (fun n : ℕ ↦ coeff n S) ~[atTop]
      (fun n : ℕ ↦ cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    refine heqv.congr_right (Eventually.of_forall fun n ↦ ?_)
    rw [cImpBar_eq]
  have hnz : ∀ᶠ n : ℕ in atTop,
      cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_ne_zero
      (mul_ne_zero hc_pos.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')
      (inv_pos.mpr (pow_pos (rho_pos w) _)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦ coeff n S /
        (cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heqv'
  have hle : (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ᶠ[atTop]
      (fun n : ℕ ↦ coeff n S /
        (cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    simpa [S, coeff_lSeries] using coeff_lSeries_le_lImpUpperSeries w h M m n
  have hnn : ∀ᶠ n in atTop, 0 ≤ (lCount w m n : ℝ) /
      (cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    exact div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cImpBar w h M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, hnn⟩
  exact (Filter.limsup_le_limsup hle hcob hratio.isBoundedUnder_le).trans_eq hratio.limsup_eq

theorem cImpLower_nonneg_lt_aInf (w : SizeWeights) [IsAdmissible w] {h H M : ℕ}
    (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M)) :
    ∀ {m : ℕ}, m ≤ M → 0 ≤ cImpLower w h H M m ∧ cImpLower w h H M m < aInf w := by
  suffices hrec : ∀ d : ℕ, d ≤ M →
      0 ≤ cImpLower w h H M (M - d) ∧ cImpLower w h H M (M - d) < aInf w by
    intro m hm
    simpa [Nat.sub_sub_self hm] using hrec (M - m) (by omega)
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, cImpLower_ge w h H (le_refl M)]
    have hc_pos := cUpperLower_pos w h H M
    have hs_kul : Summable (fun n : ℕ ↦ coeff n (kUpperLowerSeries w h H M) * (rho w) ^ n) :=
      summable_rho_of_coeff_le_lInf w fun n ↦ by
        have h1 := coeff_nonneg (lInfSeries w - kUpperLowerSeries w h H M) n
        rw [map_sub] at h1; linarith
    have hc_eval : (kUpperLowerSeries w h H M).evalAt (rho w) = cUpperLower w h H M :=
      (evalAt_rho_eq_of_hasHalfExp (rho_pos w) (lInfPhi_pos w).le (lInfPhi_lt_pi_div_two w)
        (one_lt_kUpperLowerRadius w h H).le (kUpperLowerFun_hasHalfExp w h H M)
        (kUpperLowerFun_eqOn_ball w h H M) hs_kul).symm
    have hle_eval : (kUpperLowerSeries w h H M).evalAt (rho w) ≤ (lInfSeries w).evalAt (rho w) := by
      rw [evalAt_def, evalAt_def]
      exact Summable.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (by
        have h1 := coeff_nonneg (lInfSeries w - kUpperLowerSeries w h H M) n
        rw [map_sub] at h1; linarith) (pow_nonneg (rho_pos w).le n))
        hs_kul (lInfSeries_summable_rho w)
    rw [hc_eval, lInfSeries_evalAt_rho w] at hle_eval
    exact ⟨by linarith, by linarith⟩
  | succ d ih =>
    intro hd
    have hlt : M - (d + 1) < M := by omega
    have hsucc : M - (d + 1) + 1 = M - d := by omega
    obtain ⟨h0, hinf⟩ := ih (by omega)
    rw [cImpLower_lt w h H hlt, hsucc]
    have hb := disc_rho_step_bounds w (M - (d + 1)) h0 hinf.le
    exact ⟨hb.2.2.1, hb.2.2.2⟩

theorem dImpLower_neg (w : SizeWeights) [IsAdmissible w] {h H M : ℕ}
    (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M))
    (hpos : bInf w < dUpperLower w h H M) :
    ∀ {m : ℕ}, m ≤ M → dImpLower w h H M m < 0 := by
  suffices hrec : ∀ d : ℕ, d ≤ M → dImpLower w h H M (M - d) < 0 by
    intro m hm
    simpa [Nat.sub_sub_self hm] using hrec (M - m) (by omega)
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, dImpLower_ge w h H (le_refl M)]
    linarith
  | succ d ih =>
    intro hd
    have hlt : M - (d + 1) < M := by omega
    have hsucc : M - (d + 1) + 1 = M - d := by omega
    have hd_next : dImpLower w h H M (M - d) < 0 := ih (by omega)
    obtain ⟨h0, hinf⟩ := cImpLower_nonneg_lt_aInf w hnn (by omega : M - d ≤ M)
    have hDa_gt := (disc_rho_step_bounds w (M - (d + 1)) h0 hinf.le).1
    have hDa_pos : 0 < 1 - 4 * (rho w) ^ w.d *
        ((∑ j ∈ Finset.range (M - (d + 1)), (rho w) ^ (w.a + w.b * j)) +
          (rho w) ^ w.c * cImpLower w h H M (M - d)) :=
      (pow_pos (rho_pos w) _).trans hDa_gt
    rw [dImpLower_lt w h H hlt, hsucc]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos (rho_pos w) w.c) hd_next)
      (Real.sqrt_pos.mpr hDa_pos)

theorem cImpUnder_pos (w : SizeWeights) [IsAdmissible w] {h H M : ℕ}
    (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M))
    (hpos : bInf w < dUpperLower w h H M) {m : ℕ} (hm : m ≤ M) :
    0 < cImpUnder w h H M m := by
  rw [cImpUnder_eq]
  exact div_pos (neg_pos.mpr (dImpLower_neg w hnn hpos hm)) (by positivity)

private lemma exists_lImpLowerContinuation (w : SizeWeights) [IsAdmissible w]
    {h H M : ℕ} (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M)) :
    ∀ d : ℕ, d ≤ M →
      ∃ R : ℝ, 1 < R ∧ rho w * R < 1 ∧
        ∃ f : ℂ → ℂ,
          HasHalfExp (rho w) (lInfPhi w) R f
            (cImpLower w h H M (M - d)) (dImpLower w h H M (M - d)) ∧
          Set.EqOn f (fun z : ℂ ↦ (lImpLowerSeries w h H M (M - d)).evalAt z)
            (Metric.ball 0 (rho w)) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨min (kUpperLowerRadius w h H) ((1 + rho w) / (2 * rho w)), ?_, ?_,
      fun z ↦ lInfFun w z - kUpperLowerFun w h H M z, ?_, ?_⟩
    · refine lt_min (one_lt_kUpperLowerRadius w h H) ?_
      rw [lt_div_iff₀ (mul_pos zero_lt_two (rho_pos w))]
      linarith [rho_lt_one w]
    · have hle : min (kUpperLowerRadius w h H) ((1 + rho w) / (2 * rho w)) ≤
          (1 + rho w) / (2 * rho w) := min_le_right _ _
      calc rho w * min (kUpperLowerRadius w h H) ((1 + rho w) / (2 * rho w))
          ≤ rho w * ((1 + rho w) / (2 * rho w)) := mul_le_mul_of_nonneg_left hle (rho_pos w).le
        _ = (1 + rho w) / 2 := by field_simp [(rho_pos w).ne']
        _ < 1 := by linarith [rho_lt_one w]
    · rw [Nat.sub_zero, cImpLower_ge w h H (le_refl M), dImpLower_ge w h H (le_refl M)]
      have hR1 : min (kUpperLowerRadius w h H) ((1 + rho w) / (2 * rho w)) ≤ lInfRadius w :=
        (min_le_left _ _).trans (kUpperLowerRadius_le_lInfRadius w h H)
      have hR2 : min (kUpperLowerRadius w h H) ((1 + rho w) / (2 * rho w)) ≤
          kUpperLowerRadius w h H := min_le_left _ _
      exact ((lInfFun_hasHalfExp w).mono le_rfl hR1).sub
        ((kUpperLowerFun_hasHalfExp w h H M).mono le_rfl hR2)
    · intro z hz
      dsimp only
      have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [Nat.sub_zero, lImpLowerSeries_eq_of_le w h H (le_refl M),
        onOpenDisc_evalAt_sub (lInfSeries_onOpenDisc_rho w)
          (kUpperLowerSeries_onOpenDisc_rho w h H M) hz_norm,
        lInfFun_eqOn_ball w hz, kUpperLowerFun_eqOn_ball w h H M hz]
  | succ d ih =>
    intro hd
    have hlt : M - (d + 1) < M := by omega
    have hsucc : M - (d + 1) + 1 = M - d := by omega
    obtain ⟨R_next, hR1, _, fNext, hfNext, hballNext⟩ := ih (by omega)
    have hc_bd := cImpLower_nonneg_lt_aInf w hnn (by omega : M - d ≤ M)
    have inst1 : HasNonnegCoeffs (lImpLowerSeries w h H M (M - d)) := by
      rw [hasNonnegCoeffs_iff]; intro n; exact coeff_lImpLowerSeries_nonneg w hnn _ n (by omega)
    have inst2 : HasNonnegCoeffs (lImpLowerSeries w h H M (M - (d + 1))) := by
      rw [hasNonnegCoeffs_iff]; intro n; exact coeff_lImpLowerSeries_nonneg w hnn _ n (by omega)
    obtain ⟨R, hR1', _, hR_cap', f, hf_exp, hball⟩ := exists_imp_step_continuation w
      (m := M - (d + 1)) hR1 hfNext hballNext
      (fun n ↦ coeff_lImpLowerSeries_le_lInf w hnn (by omega : M - d ≤ M) n)
      ⟨hc_bd.1, hc_bd.2.le⟩
      (by simpa only [hsucc] using lImpLowerSeries_eq_of_lt w h H hlt)
      (fun n ↦ coeff_lImpLowerSeries_le_lInf w hnn (by omega : M - (d + 1) ≤ M) n)
    rw [cImpLower_lt w h H hlt, dImpLower_lt w h H hlt, hsucc]
    exact ⟨R, hR1', hR_cap', f, hf_exp, hball⟩

private lemma lCount_div_ref_isBoundedUnder_le_imp (w : SizeWeights) [IsAdmissible w]
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (lCount w m n : ℝ) / (c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
  let c₀ : ℝ := -bInf w / (2 * √Real.pi)
  have hc₀_pos : 0 < c₀ := div_pos (neg_pos.mpr (bInf_neg w)) (by positivity)
  have hnz : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_ne_zero
      (mul_ne_zero hc₀_pos.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')
      (inv_pos.mpr (pow_pos (rho_pos w) _)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦ (lInfCount w n : ℝ) / (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp (lInfCount_asymp w)
  refine ⟨2 * c₀ / c, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_ge_atTop 1] with n hn2 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfac_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (inv_pos.mpr (pow_pos (rho_pos w) _))
  have hle_inf : (lCount w m n : ℝ) ≤ (lInfCount w n : ℝ) := by
    simpa [coeff_lSeries, coeff_lInfSeries] using coeff_lSeries_le_lInf w m n
  have hinf_bd : (lInfCount w n : ℝ) ≤ 2 * (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    have hden_pos : 0 < c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
      rw [mul_assoc]; exact mul_pos hc₀_pos hfac_pos
    exact (div_le_iff₀ hden_pos).mp (le_of_lt hn2)
  have hc_den_pos : 0 < c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
    rw [mul_assoc]; exact mul_pos hc hfac_pos
  refine (div_le_iff₀ hc_den_pos).mpr ?_
  calc (lCount w m n : ℝ) ≤ 2 * (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) :=
        hle_inf.trans hinf_bd
    _ = 2 * c₀ / c * (c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
        field_simp [hc.ne']

/-- Improved Section 5 asymptotic lower bound (`arxiv_ver.tex:731-759`): assuming
`HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M)` and `bInf w < dUpperLower w h H M`,
for every `m ≤ M`, `1 ≤ liminf_{n → ∞} [z^n] L_m(z) / (cImpUnder w h H M m n^{-3/2} ρ^{-n})`. -/
theorem lCount_liminf_ge_cImpUnder (w : SizeWeights) [IsAdmissible w] {h H M : ℕ}
    (hnn : HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M))
    (hpos : bInf w < dUpperLower w h H M) {m : ℕ} (hm : m ≤ M) :
    1 ≤ atTop.liminf
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cImpUnder w h H M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
  obtain ⟨R, hR1, _, f, hf_exp, hball⟩ := exists_lImpLowerContinuation w hnn (M - m) (by omega)
  rw [Nat.sub_sub_self hm] at hf_exp hball
  let S : PowerSeries ℝ := lImpLowerSeries w h H M m
  have hc_pos : 0 < cImpUnder w h H M m := cImpUnder_pos w hnn hpos hm
  have hd_ne : dImpLower w h H M m ≠ 0 := (dImpLower_neg w hnn hpos hm).ne
  have inst_S : HasNonnegCoeffs S := by
    rw [hasNonnegCoeffs_iff]; intro n; exact coeff_lImpLowerSeries_nonneg w hnn m n hm
  have hdisc_S := onOpenDisc_rho_of_coeff_le_lInf w (coeff_lImpLowerSeries_le_lInf w hnn hm)
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ ((coeff (R := ℝ) n S : ℝ) : ℂ) * z ^ n) (f z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rho_pos w)] with z hz
    have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsum := hdisc_S.hasSum_evalAt hz_norm
    rw [hball hz]
    simpa only [Complex.real_smul] using hsum
  have heqv := hf_exp.isEquivalent_coeff (lInfPhi_pos w) (lInfPhi_lt_pi_div_two w)
    hR1 (rho_pos w) hd_ne hc
  have heqv' : (fun n : ℕ ↦ coeff n S) ~[atTop]
      (fun n : ℕ ↦ cImpUnder w h H M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    refine heqv.congr_right (Eventually.of_forall fun n ↦ ?_)
    rw [cImpUnder_eq]
  have hnz : ∀ᶠ n : ℕ in atTop,
      cImpUnder w h H M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_ne_zero
      (mul_ne_zero hc_pos.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')
      (inv_pos.mpr (pow_pos (rho_pos w) _)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦ coeff n S /
        (cImpUnder w h H M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heqv'
  have hle : (fun n : ℕ ↦ coeff n S /
        (cImpUnder w h H M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ᶠ[atTop]
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cImpUnder w h H M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < cImpUnder w h H M m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    simpa [S, coeff_lSeries] using coeff_lImpLowerSeries_le_lSeries w hnn hm n
  have hcob := (lCount_div_ref_isBoundedUnder_le_imp w m hc_pos).isCoboundedUnder_ge
  exact hratio.liminf_eq.symm.trans_le
    (Filter.liminf_le_liminf hle hratio.isBoundedUnder_ge hcob)

/-! ### Repaired Nested-Radical Identity and Refutation of Inner-Layer Display Typo -/

/-- Corrected nested-radical discriminant recurrence on `ball 0 (rho w)`:
for `m + 1 = M`, `D_{M-1}(z) = 1 - 4 z^{a+d} (1 - z^{mb})/(1 - z^b) - 4 z^{c+d} F_M(z)`;
for `m + 1 < M`, `D_m(z) = 1 - 4 z^{a+d} (1 - z^{mb})/(1 - z^b) - 2 z^c + 2 z^c √D_{m+1}(z)`. -/
theorem impUpper_nested_radical_discriminant (w : SizeWeights) [hw : IsAdmissible w] (h M : ℕ) :
    ∀ m : ℕ, m < M → ∀ {z : ℂ}, ‖z‖ < rho w →
      let F : ℕ → ℂ := fun k ↦ (lImpUpperSeries w h M k).evalAt z
      let D : ℕ → ℂ := fun k ↦
        1 - 4 * z ^ (w.a + w.d) * (1 - z ^ (w.b * k)) / (1 - z ^ w.b) -
          4 * z ^ (w.c + w.d) * F (k + 1)
      (m + 1 = M → D m = 1 - 4 * z ^ (w.a + w.d) * (1 - z ^ (w.b * m)) / (1 - z ^ w.b) -
          4 * z ^ (w.c + w.d) * ((lInfSeries w - kBoundedSeries w h M).evalAt z)) ∧
        (m + 1 < M → ∃ sNext : ℂ, sNext ^ 2 = D (m + 1) ∧
          2 * z ^ w.d * F (m + 1) = 1 - sNext ∧
          D m = 1 - 4 * z ^ (w.a + w.d) * (1 - z ^ (w.b * m)) / (1 - z ^ w.b) -
            2 * z ^ w.c + 2 * z ^ w.c * sNext) := by
  intro m _ z hz_norm F D
  have h1b : 1 - z ^ w.b ≠ 0 := fun h0 ↦ by
    have hz1 : ‖z‖ < 1 := hz_norm.trans (rho_lt_one w)
    have : ‖z‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz1 (Nat.ne_of_gt hw.succ_pos)]
  constructor
  · intro heq
    dsimp only [D, F]
    rw [heq, lImpUpperSeries_eq_of_le w h (le_refl M)]
  · intro hm1
    refine ⟨1 - 2 * z ^ w.d * F (m + 1), ?_, by ring, ?_⟩
    · have hs_F : ∀ k : ℕ, (lImpUpperSeries w h M k).OnOpenDisc (rho w) := fun k ↦
        onOpenDisc_rho_of_coeff_le_lInf w (coeff_lImpUpperSeries_le_lInf w h M k)
      have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
      have hvar := varBoundedSeries_onOpenDisc w (m + 1) (rho w)
      have hev := congrArg (fun p : PowerSeries ℝ ↦ p.evalAt z)
        (lImpUpperSeries_eq_of_lt w h hm1)
      rw [OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul (hs_F (m + 1 + 1))))
          ((hX.pow w.d).mul ((hs_F (m + 1)).pow 2)) hz_norm,
        OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul (hs_F (m + 1 + 1))) hz_norm,
        OnOpenDisc.evalAt_mul (hX.pow w.c) (hs_F (m + 1 + 1)) hz_norm,
        OnOpenDisc.evalAt_mul (hX.pow w.d) ((hs_F (m + 1)).pow 2) hz_norm,
        onOpenDisc_evalAt_pow hX w.c hz_norm, onOpenDisc_evalAt_pow hX w.d hz_norm,
        onOpenDisc_evalAt_pow (hs_F (m + 1)) 2 hz_norm, evalAt_X] at hev
      have hvar_eq : (varBoundedSeries w (m + 1)).evalAt z =
          z ^ w.a * (1 - z ^ (w.b * (m + 1))) / (1 - z ^ w.b) := by
        have hv := congrArg (fun p : PowerSeries ℝ ↦ p.evalAt z)
          (one_sub_X_pow_mul_varBoundedSeries w (m + 1))
        have hsub : ((1 - (X : PowerSeries ℝ) ^ w.b) : PowerSeries ℝ).OnOpenDisc (rho w) :=
          onOpenDisc_one.sub (hX.pow w.b)
        rw [OnOpenDisc.evalAt_mul hsub (varBoundedSeries_onOpenDisc w (m + 1) (rho w)) hz_norm,
          onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow w.b) hz_norm, evalAt_one,
          onOpenDisc_evalAt_pow hX w.b hz_norm,
          OnOpenDisc.evalAt_mul (hX.pow w.a) (onOpenDisc_one.sub (hX.pow (w.b * (m + 1)))) hz_norm,
          onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow (w.b * (m + 1))) hz_norm, evalAt_one,
          onOpenDisc_evalAt_pow hX w.a hz_norm,
          onOpenDisc_evalAt_pow hX (w.b * (m + 1)) hz_norm, evalAt_X] at hv
        rw [eq_div_iff h1b]; linear_combination hv
      have hmul_z : 4 * z ^ (w.a + w.d) * (1 - z ^ (w.b * (m + 1))) / (1 - z ^ w.b) =
          4 * z ^ w.d * (varBoundedSeries w (m + 1)).evalAt z := by
        rw [hvar_eq, pow_add]; ring
      have hev' : (lImpUpperSeries w h M (m + 1)).evalAt z -
            z ^ w.d * (lImpUpperSeries w h M (m + 1)).evalAt z ^ 2 =
          (varBoundedSeries w (m + 1)).evalAt z +
            z ^ w.c * (lImpUpperSeries w h M (m + 1 + 1)).evalAt z := by
        linear_combination hev
      dsimp only [D, F]
      calc (1 - 2 * z ^ w.d * (lImpUpperSeries w h M (m + 1)).evalAt z) ^ 2
          = 1 - 4 * z ^ w.d * ((lImpUpperSeries w h M (m + 1)).evalAt z -
              z ^ w.d * (lImpUpperSeries w h M (m + 1)).evalAt z ^ 2) := by ring
        _ = 1 - 4 * z ^ w.d * ((varBoundedSeries w (m + 1)).evalAt z +
              z ^ w.c * (lImpUpperSeries w h M (m + 1 + 1)).evalAt z) := by
              rw [hev']
        _ = 1 - 4 * z ^ (w.a + w.d) * (1 - z ^ (w.b * (m + 1))) / (1 - z ^ w.b) -
              4 * z ^ (w.c + w.d) * (lImpUpperSeries w h M (m + 1 + 1)).evalAt z := by
              rw [hmul_z, pow_add]; ring
    · dsimp only [D]; rw [pow_add]; ring

/-- Refutation of the innermost-layer nested-radical typo (`arxiv_ver.tex:745,750-751`):
evaluating `(1 - √(1 - 4 z^{a+d} (1-z^0)/(1-z^b) - 2 z^c + 2 z^c √(L_∞(z) - K_1(z)))) / (2 z^d)`
for `natWeights`, `M = 1, m = 0` gives limit `1/2 ≠ 0` along `𝓝[≠] 0`, whereas `L_{0,1}^{(1)}(z)`
tends to `L_{0,1}^{(1)}(0) = 0`, so the two expressions cannot agree near `0`. -/
theorem section5_nested_radical_literal_false :
    Tendsto (fun z : ℂ ↦
        (1 - (1 - 2 * z + 2 * z *
            ((lInfSeries natWeights - kBoundedSeries natWeights 1 1).evalAt z) ^
              (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) / (2 * z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) ∧
    Tendsto (fun z : ℂ ↦ (lImpUpperSeries natWeights 1 1 0).evalAt z)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) ∧
    (lImpUpperSeries natWeights 1 1 0).evalAt (0 : ℂ) = 0 ∧
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        (1 - (1 - 2 * z + 2 * z *
            ((lInfSeries natWeights - kBoundedSeries natWeights 1 1).evalAt z) ^
              (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) / (2 * z) =
          (lImpUpperSeries natWeights 1 1 0).evalAt z := by
  let D := lInfSeries natWeights - kBoundedSeries natWeights 1 1
  have hD_nn : HasNonnegCoeffs D := by
    rw [hasNonnegCoeffs_iff]; intro n; dsimp only [D]; rw [map_sub]
    linarith [coeff_kBoundedSeries_le_lInf natWeights 1 1 n]
  have hD_le : ∀ n : ℕ, coeff n D ≤ coeff n (lInfSeries natWeights) := fun n ↦ by
    dsimp only [D]; rw [map_sub]; linarith [coeff_nonneg (kBoundedSeries natWeights 1 1) n]
  have hD0 : D.evalAt (0 : ℂ) = 0 := by
    have hcoeff0 : coeff 0 D = 0 := by
      have h1 := hD_le 0
      have h2 : coeff 0 (lInfSeries natWeights) = 0 :=
        coeff_zero_lInfSeries_of_a_pos (by simp)
      have h3 := coeff_nonneg D 0
      linarith
    have hdisc : D.OnOpenDisc (rho natWeights) :=
      (lInfSeries_onOpenDisc_rho natWeights).sub (kBoundedSeries_onOpenDisc_rho natWeights 1 1)
    have hs := hdisc.hasSum_evalAt (b := (0 : ℂ)) (by simpa using rho_pos natWeights)
    rw [← hs.tsum_eq, tsum_eq_single 0]
    · simp [hcoeff0]
    · intro n hn; simp [zero_pow hn]
  have hL0 : (lImpUpperSeries natWeights 1 1 0).evalAt (0 : ℂ) = 0 := by
    have hcoeff0 : coeff 0 (lImpUpperSeries natWeights 1 1 0) = 0 := by
      have hev0 := congrArg (coeff 0) (lImpUpperSeries_eq_of_lt natWeights 1 (by omega : 0 < 1))
      simp only [map_add, coeff_X_pow_mul', natWeights_c, natWeights_d,
        varBoundedSeries_eq_sum, Finset.range_zero, Finset.sum_empty, map_zero,
        Nat.not_le_of_lt (by omega : 0 < 1), ↓reduceIte, add_zero] at hev0
      exact hev0
    have hdisc := onOpenDisc_rho_of_coeff_le_lInf natWeights
      (coeff_lImpUpperSeries_le_lInf natWeights 1 1 0)
    have hs := hdisc.hasSum_evalAt (b := (0 : ℂ)) (by simpa using rho_pos natWeights)
    rw [← hs.tsum_eq, tsum_eq_single 0]
    · simp [hcoeff0]
    · intro n hn; simp [zero_pow hn]
  have hL_diff :
      DifferentiableAt ℂ (fun z : ℂ ↦ (lImpUpperSeries natWeights 1 1 0).evalAt z) 0 := by
    have hrad : ENNReal.ofReal (rho natWeights) ≤ (lImpUpperSeries natWeights 1 1 0).radius :=
      rho_le_radius_of_coeff_le_lInf natWeights (coeff_lImpUpperSeries_le_lInf natWeights 1 1 0)
    exact (differentiableOn_evalAt_ball (rho_pos natWeights) hrad).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (rho_pos natWeights)))
  have hL_lim : Tendsto (fun z : ℂ ↦ (lImpUpperSeries natWeights 1 1 0).evalAt z)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hcont : Tendsto (fun z : ℂ ↦ (lImpUpperSeries natWeights 1 1 0).evalAt z)
        (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa [hL0] using hL_diff.continuousAt.tendsto
    exact hcont.mono_left nhdsWithin_le_nhds
  have hD_diff : DifferentiableAt ℂ (fun z : ℂ ↦ D.evalAt z) 0 := by
    have hrad : ENNReal.ofReal (rho natWeights) ≤ D.radius :=
      rho_le_radius_of_coeff_le_lInf natWeights hD_le
    exact (differentiableOn_evalAt_ball (rho_pos natWeights) hrad).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (rho_pos natWeights)))
  have hD_lim : Tendsto (fun z : ℂ ↦ D.evalAt z) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa [hD0] using hD_diff.continuousAt.tendsto
  have hsqrt_lim : Tendsto (fun z : ℂ ↦ (D.evalAt z) ^ (1 / 2 : ℂ)) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hnorm : Tendsto (fun z : ℂ ↦ ‖D.evalAt z‖ ^ (1 / 2 : ℝ)) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have h0 : ‖(0 : ℂ)‖ ^ (1 / 2 : ℝ) = 0 := by simp
      rw [← h0]
      exact (continuous_norm.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto.comp
        hD_lim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hnorm)
    intro z
    by_cases hz0 : D.evalAt z = 0
    · simp [hz0]
    · rw [Complex.norm_cpow_of_ne_zero hz0]; simp
  let W : ℂ → ℂ := fun z ↦ 1 - 2 * z + 2 * z * (D.evalAt z) ^ (1 / 2 : ℂ)
  have hW_lim : Tendsto W (𝓝 (0 : ℂ)) (𝓝 1) := by
    have ht := ((tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := (2 : ℂ))).mul tendsto_id)).add
      (((tendsto_const_nhds (x := (2 : ℂ))).mul tendsto_id).mul hsqrt_lim)
    simpa [W] using ht
  have hden_lim : Tendsto (fun z : ℂ ↦ 1 + (W z) ^ (1 / 2 : ℂ)) (𝓝 (0 : ℂ)) (𝓝 2) := by
    have hcp : ContinuousAt (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) 1 :=
      (differentiableAt_id.cpow_const (Or.inl (by simp))).continuousAt
    have ht := (tendsto_const_nhds (x := (1 : ℂ))).add (hcp.tendsto.comp hW_lim)
    simpa [Complex.one_cpow, one_add_one_eq_two] using ht
  have hnum_lim : Tendsto (fun z : ℂ ↦ 1 - (D.evalAt z) ^ (1 / 2 : ℂ)) (𝓝 (0 : ℂ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hsqrt_lim
  have hlim_q : Tendsto (fun z : ℂ ↦ (1 - (D.evalAt z) ^ (1 / 2 : ℂ)) /
      (1 + (W z) ^ (1 / 2 : ℂ))) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) :=
    (hnum_lim.div hden_lim (by norm_num)).mono_left nhdsWithin_le_nhds
  have h_lit : Tendsto (fun z : ℂ ↦
      (1 - (1 - 2 * z + 2 * z * (D.evalAt z) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) / (2 * z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
    refine hlim_q.congr' ?_
    have hW_slit : ∀ᶠ z in 𝓝[≠] (0 : ℂ), W z ∈ Complex.slitPlane ∧ z ≠ 0 :=
      ((hW_lim.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin
    filter_upwards [hW_slit] with z ⟨hslit, hnz⟩
    have hsq : ((W z) ^ (1 / 2 : ℂ)) ^ 2 = W z := by
      simpa [sq] using (Complex.cpow_nat_mul (W z) 2 (1 / 2 : ℂ)).symm
    have h1p_ne : 1 + (W z) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := re_cpow_half_pos_of_mem_slitPlane hslit
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have h1_sub : 1 - W z = 2 * z * (1 - (D.evalAt z) ^ (1 / 2 : ℂ)) := by dsimp only [W]; ring
    have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hnz
    rw [div_eq_div_iff h1p_ne h2z]
    calc (1 - (D.evalAt z) ^ (1 / 2 : ℂ)) * (2 * z)
        = 2 * z * (1 - (D.evalAt z) ^ (1 / 2 : ℂ)) := by ring
      _ = 1 - W z := h1_sub.symm
      _ = 1 - ((W z) ^ (1 / 2 : ℂ)) ^ 2 := by rw [hsq]
      _ = (1 - (W z) ^ (1 / 2 : ℂ)) * (1 + (W z) ^ (1 / 2 : ℂ)) := by ring
  refine ⟨h_lit, hL_lim, hL0, fun h_ev ↦ ?_⟩
  have h_eq : (1 / 2 : ℂ) = 0 := tendsto_nhds_unique (h_lit.congr' h_ev) hL_lim
  norm_num at h_eq

end Papers.arxiv_1509_06139
