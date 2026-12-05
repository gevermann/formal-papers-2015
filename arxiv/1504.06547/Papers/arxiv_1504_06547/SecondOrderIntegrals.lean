module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1504_06547.HarmonicSums
public import Papers.arxiv_1504_06547.IterationAlgebra
public import Papers.arxiv_1504_06547.PotentialRegularity
public import Papers.arxiv_1504_06547.PerturbationIntegrals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Partial-Fraction Double Sums `S₁`–`S₄` and Second-Order `a₂` Asymptotics

This module establishes the vanishing and `o(K⁻²)` asymptotic estimates for the second-order
perturbation series `a₂(K)` in Alp Arslan Kıraç, *Some inverse problems associated with Hill
operator* (`arXiv:1504.06547v1`, public domain), proved under standard Lean axioms:

1. **Cubic primitive vanishing ((2.40))**: `integral_hillPrimQCentered_sq_mul_eq_zero`,
   proving `∫₀¹ (Q(x) - Q₀)² q(x) dx = 0` when `c₀ = 0`.
2. **Individual partial-fraction double sums (`S₁`–`S₄`)**: `tendsto_tsum_S1_atTop`,
   `tendsto_tsum_S2_atTop`, `tendsto_tsum_S3_atTop`, and `tendsto_tsum_S4_atTop`, establishing
   `Sⱼ(K) → 0` as `K → ∞` for `j = 1, 2, 3, 4`.
3. **Second-order `a₂` asymptotics**: `isLittleO_tsum_S_sum_of_ac` and
   `isLittleO_tsum_a2_of_ac`, combining the partial-fraction decomposition with `S₁ + ⋯ + S₄ → 0`
   to deduce `a₂((2π K)²) = o(K⁻²)` as `K → ∞`.

## Main declarations

* `Papers.arxiv_1504_06547.integral_hillPrimQCentered_sq_mul_eq_zero`.
* `Papers.arxiv_1504_06547.tendsto_tsum_S1_atTop`,
  `Papers.arxiv_1504_06547.tendsto_tsum_S2_atTop`,
  `Papers.arxiv_1504_06547.tendsto_tsum_S3_atTop`,
  `Papers.arxiv_1504_06547.tendsto_tsum_S4_atTop`.
* `Papers.arxiv_1504_06547.isLittleO_tsum_S_sum_of_ac`,
  `Papers.arxiv_1504_06547.isLittleO_tsum_a2_of_ac`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1504.06547v1`, Lemma 2.2, Eqs.
(2.38), (2.39), and (2.40)).
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped FourierTransform Interval Real Topology

namespace Papers.arxiv_1504_06547

private lemma intervalIntegrable_ofReal {q : ℝ → ℝ} {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) : IntervalIntegrable (fun x ↦ (q x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩

private lemma hasSum_fourierCoeffOn_mul {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 1)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) (n : ℤ) :
    HasSum (fun m : ℤ ↦ fourierCoeffOn zero_lt_one f m * fourierCoeffOn zero_lt_one g (n - m))
      (fourierCoeffOn zero_lt_one (fun x ↦ f x * g x) n) := by
  have h1 : MemLp f 2 (volume.restrict (Ioc 0 (0 + 1))) := by rwa [zero_add]
  have h2 : MemLp g 2 (volume.restrict (Ioc 0 (0 + 1))) := by rwa [zero_add]
  have hconv := h1.memLp_liftIoc.haarAddCircle.hasSum_fourierCoeff_mul
    h2.memLp_liftIoc.haarAddCircle n
  have hfc (h : ℝ → ℂ) (k : ℤ) :
      fourierCoeff (AddCircle.liftIoc 1 0 h) k = fourierCoeffOn zero_lt_one h k := by
    simpa [zero_add] using fourierCoeff_liftIoc_eq (T := 1) (a := 0) h k
  have hmul_eq : AddCircle.liftIoc 1 0 f * AddCircle.liftIoc 1 0 g =
      AddCircle.liftIoc 1 0 (fun x ↦ f x * g x) := rfl
  rw [hmul_eq, hfc] at hconv; exact hconv.congr_fun fun m ↦ by rw [hfc, hfc]

private lemma memLp_two_of_ac {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    MemLp f 2 (volume.restrict (Ioc 0 1)) :=
  (hf.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioc
    (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).mono_exponent le_top

/-- Exact vanishing identity `∫₀¹ (Q(x) - Q₀)² q(x) dx = 0` when `c₀ = 0` ((2.40)). -/
theorem integral_hillPrimQCentered_sq_mul_eq_zero {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (hc0 : hillFourierCoeff q 0 = 0) :
    ∫ x in (0 : ℝ)..1, (hillPrimQCentered q x) ^ 2 * q x = 0 := by
  obtain ⟨hac, hder⟩ := ac_and_deriv_hillPrimQ hq
  have hac_c : AbsolutelyContinuousOnInterval (hillPrimQCentered q) 0 1 :=
    hac.sub (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hder_c : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (hillPrimQCentered q) (q t) t := by
    filter_upwards [hder] with t ht hmem using (ht hmem).sub_const _
  let φ : ℝ → ℝ := fun y ↦ y ^ 3 / 3
  have hφ : ContDiff ℝ 1 φ := by dsimp [φ]; fun_prop
  have hcube := hac_c.comp_of_contDiffAt (φ := φ) fun _ _ ↦ hφ.contDiffAt
  have hcube_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ φ (hillPrimQCentered q x)) ((hillPrimQCentered q t) ^ 2 * q t) t := by
    filter_upwards [hder_c] with t ht hmem
    have hφd : HasDerivAt φ ((hillPrimQCentered q t) ^ 2) (hillPrimQCentered q t) := by
      dsimp [φ]; convert (hasDerivAt_pow 3 (hillPrimQCentered q t)).div_const 3 using 1; ring
    exact hφd.comp t (ht hmem)
  have hftc := hcube.integral_eq_sub_of_ae_hasDerivAt hcube_der
  have h01 : hillPrimQCentered q 1 = hillPrimQCentered q 0 := by
    simp [hillPrimQCentered_def, hillPrimQ_one_of_zero hc0]
  change (∫ x in (0 : ℝ)..1, (hillPrimQCentered q x) ^ 2 * q x) =
    φ (hillPrimQCentered q 1) - φ (hillPrimQCentered q 0) at hftc
  rw [hftc, h01, sub_self]

private noncomputable def primCoeffBound (q : ℝ → ℝ) : ℝ :=
  (∑' k : ℤ, ‖hillFourierCoeff q k‖ ^ 2) +
    ∑' m : ℤ, if m = 0 then (0 : ℝ) else ((m : ℝ) ^ 2)⁻¹

private lemma summable_norm_fourierCoeffOn_of_shift {q : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval q 0 1) (s : ℤ) (f : ℝ → ℂ)
    (hf : ∀ m : ℤ, fourierCoeffOn zero_lt_one f m =
      if m = 0 then 0 else hillFourierCoeff q (m + s) / (2 * π * I * m)) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffOn zero_lt_one f m‖) ∧
      (∑' m : ℤ, ‖fourierCoeffOn zero_lt_one f m‖) ≤ primCoeffBound q := by
  have hc_sq := (hasSum_sq_fourierCoeffOn zero_lt_one (memLp_two_of_ac
    (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac))).summable
  let inv2 : ℤ → ℝ := fun m ↦ if m = 0 then 0 else ((m : ℝ) ^ 2)⁻¹
  have hinv_z : Summable inv2 := by
    let S : Set ℤ := {m : ℤ | m ≠ 0}
    have hsub : Summable (inv2 ∘ Subtype.val : S → ℝ) :=
      summable_inv_sq_nonzero_int.congr fun m ↦ by simp [inv2, m.2, S]
    have hsupp : Function.support inv2 ⊆ S := fun m hm h0 ↦
      hm (by simp [inv2, show m = 0 by simpa [S] using h0])
    have hind := summable_subtype_iff_indicator.mp hsub
    rwa [indicator_eq_self.mpr hsupp] at hind
  have hc_shift := (Equiv.addRight s).summable_iff.mpr hc_sq
  have hmaj := hc_shift.add hinv_z
  have hle : ∀ m : ℤ, ‖fourierCoeffOn zero_lt_one f m‖ ≤
      ‖hillFourierCoeff q (m + s)‖ ^ 2 + inv2 m := fun m ↦ by
    rw [hf m]; rcases eq_or_ne m 0 with rfl | hm
    · simp only [↓reduceIte, norm_zero, inv2]; positivity
    · simp only [hm, ↓reduceIte, inv2, norm_div, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        Complex.norm_intCast]
      have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      have hd1 : ‖hillFourierCoeff q (m + s)‖ / (2 * π * |(m : ℝ)|) ≤
          ‖hillFourierCoeff q (m + s)‖ / |(m : ℝ)| :=
        div_le_div_of_nonneg_left (norm_nonneg _) hm_pos (by nlinarith)
      have hsq : (|(m : ℝ)|⁻¹) ^ 2 = ((m : ℝ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      have hd2 : ‖hillFourierCoeff q (m + s)‖ / |(m : ℝ)| ≤
          ‖hillFourierCoeff q (m + s)‖ ^ 2 + ((m : ℝ) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]; nlinarith [sq_nonneg (‖hillFourierCoeff q (m + s)‖ - |(m : ℝ)|⁻¹)]
      exact hd1.trans hd2
  have hfs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj
  refine ⟨hfs, (hfs.tsum_le_tsum hle hmaj).trans_eq ?_⟩
  have heq := (hc_shift.hasSum.add hinv_z.hasSum).tsum_eq
  have heq2 : (∑' k : ℤ, ‖hillFourierCoeff q (k + s)‖ ^ 2) =
      ∑' k : ℤ, ‖hillFourierCoeff q k‖ ^ 2 :=
    (Equiv.addRight s).tsum_eq (fun k ↦ ‖hillFourierCoeff q k‖ ^ 2)
  have heq' : (∑' i : ℤ, (‖hillFourierCoeff q (i + s)‖ ^ 2 + inv2 i)) =
      (∑' k : ℤ, ‖hillFourierCoeff q (k + s)‖ ^ 2) + ∑' m : ℤ, inv2 m := heq
  rw [heq', heq2]; rfl

private lemma summable_norm_fourierCoeffOn_primQ {q : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval q 0 1) (hc0 : hillFourierCoeff q 0 = 0) :
    Summable (fun m : ℤ ↦
      ‖fourierCoeffOn zero_lt_one (fun x ↦ (hillPrimQCentered q x : ℂ)) m‖) ∧
    (∑' m : ℤ, ‖fourierCoeffOn zero_lt_one (fun x ↦ (hillPrimQCentered q x : ℂ)) m‖) ≤
      primCoeffBound q :=
  summable_norm_fourierCoeffOn_of_shift hac 0 _ fun m ↦ by
    simpa using fourierCoeffOn_hillPrimQCentered hac.continuousOn.intervalIntegrable hc0 m

private lemma summable_norm_fourierCoeffOn_primGPos {q : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval q 0 1) (K : ℤ) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffOn zero_lt_one (hillPrimGPosCentered q K) m‖) ∧
    (∑' m : ℤ, ‖fourierCoeffOn zero_lt_one (hillPrimGPosCentered q K) m‖) ≤ primCoeffBound q :=
  summable_norm_fourierCoeffOn_of_shift hac K _
    (fourierCoeffOn_hillPrimGPosCentered hac.continuousOn.intervalIntegrable K)

private lemma summable_norm_fourierCoeffOn_primGNeg {q : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval q 0 1) (K : ℤ) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffOn zero_lt_one (hillPrimGNegCentered q K) m‖) ∧
    (∑' m : ℤ, ‖fourierCoeffOn zero_lt_one (hillPrimGNegCentered q K) m‖) ≤ primCoeffBound q :=
  summable_norm_fourierCoeffOn_of_shift hac (-K) _ fun m ↦ by
    simpa [sub_eq_add_neg] using
      fourierCoeffOn_hillPrimGNegCentered hac.continuousOn.intervalIntegrable K m

private lemma tsum_double_fourierCoeffOn_eq {q : ℝ → ℝ} {f g : ℝ → ℂ}
    (hac : AbsolutelyContinuousOnInterval q 0 1)
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : AbsolutelyContinuousOnInterval g 0 1)
    (hfs : Summable (fun m : ℤ ↦ ‖fourierCoeffOn zero_lt_one f m‖))
    (hgs : Summable (fun m : ℤ ↦ ‖fourierCoeffOn zero_lt_one g m‖)) (s : ℤ) :
    (∑' p : ℤ × ℤ,
      fourierCoeffOn zero_lt_one f p.1 * fourierCoeffOn zero_lt_one g (-p.2) *
        hillFourierCoeff q (p.2 - p.1 + s)) =
      ∫ x in (0 : ℝ)..1, f x * g x * (q x : ℂ) * Complex.exp (-2 * π * I * s * x) := by
  have hq_mem := memLp_two_of_ac
    (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac)
  let M : ℝ := ∫ x in (0 : ℝ)..1, |q x|
  let F : ℤ × ℤ → ℂ := fun p ↦
    fourierCoeffOn zero_lt_one f p.1 * fourierCoeffOn zero_lt_one g (-p.2) *
      hillFourierCoeff q (p.2 - p.1 + s)
  have hprod_sum : Summable (fun p : ℤ × ℤ ↦
      M * (‖fourierCoeffOn zero_lt_one f p.1‖ * ‖fourierCoeffOn zero_lt_one g (-p.2)‖)) :=
    (summable_mul_of_summable_norm
      (hfs.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (((Equiv.neg ℤ).summable_iff.mpr hgs).congr fun _ ↦
        (Real.norm_of_nonneg (norm_nonneg _)).symm)).mul_left M
  have hF_sum : Summable F := Summable.of_norm_bounded hprod_sum fun p ↦ by
    dsimp [F]; rw [norm_mul, norm_mul, mul_comm M _]
    exact mul_le_mul_of_nonneg_left (norm_hillFourierCoeff_le q _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun r ↦ (r.2, r.2 + r.1), invFun := fun p ↦ (p.2 - p.1, p.1)
      left_inv := fun r ↦ Prod.ext (by ring) rfl, right_inv := fun p ↦ Prod.ext rfl (by ring) }
  have he_sum : Summable (F ∘ e) := e.summable_iff.mpr hF_sum
  have htsum_e : (∑' p : ℤ × ℤ, F p) = ∑' (r₁ : ℤ) (r₂ : ℤ), F (e (r₁, r₂)) := by
    rw [← e.tsum_eq F]
    exact he_sum.tsum_prod' fun r₁ ↦ he_sum.comp_injective (Prod.mk_right_injective r₁)
  have hfg_ac : AbsolutelyContinuousOnInterval (fun x ↦ f x * g x) 0 1 :=
    (hf.prodMk hg).comp_of_contDiffAt (φ := fun p : ℂ × ℂ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have hinner (r₁ : ℤ) : (∑' r₂ : ℤ, F (e (r₁, r₂))) =
      fourierCoeffOn zero_lt_one (fun x ↦ f x * g x) (-r₁) * hillFourierCoeff q (r₁ + s) := by
    have hconv := (hasSum_fourierCoeffOn_mul (memLp_two_of_ac hf) (memLp_two_of_ac hg)
      (-r₁)).mul_right (hillFourierCoeff q (r₁ + s))
    refine (hconv.congr_fun fun r₂ ↦ ?_).tsum_eq
    dsimp [F, e]; rw [show -r₁ - r₂ = -(r₂ + r₁) by ring, show r₂ + r₁ - r₂ + s = r₁ + s by ring]
  have houter : (∑' r₁ : ℤ,
      fourierCoeffOn zero_lt_one (fun x ↦ f x * g x) (-r₁) * hillFourierCoeff q (r₁ + s)) =
      fourierCoeffOn zero_lt_one (fun x ↦ (f x * g x) * (q x : ℂ)) s := by
    have hconv := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_fourierCoeffOn_mul (memLp_two_of_ac hfg_ac)
      hq_mem s)
    refine (hconv.congr_fun fun r₁ ↦ ?_).tsum_eq
    dsimp only [Function.comp_apply, Equiv.neg_apply]
    change _ = fourierCoeffOn zero_lt_one (fun x ↦ f x * g x) (-r₁) *
      fourierCoeffOn zero_lt_one (⇑Complex.ofRealCLM ∘ q) (s - -r₁)
    rw [show fourierCoeffOn zero_lt_one (⇑Complex.ofRealCLM ∘ q) (s - -r₁) =
      hillFourierCoeff q (r₁ + s) from by rw [hillFourierCoeff_def]; congr 1; ring]
  rw [htsum_e, tsum_congr hinner, houter, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_comm (Complex.exp _) _]; congr 1; push_cast; ring_nf

private lemma tendsto_omitted_slices_atTop {c : ℤ → ℂ} (hc : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2))
    {α β : ℕ → ℤ → ℂ} {K₁ K₂ s : ℕ → ℤ}
    (hα0 : ∀ K, α K 0 = 0) (hβ0 : ∀ K, β K 0 = 0)
    (hα_sum : ∃ B : ℝ, ∀ K, Summable (fun m : ℤ ↦ ‖α K m‖) ∧ (∑' m : ℤ, ‖α K m‖) ≤ B)
    (hβ_sum : ∃ B : ℝ, ∀ K, Summable (fun m : ℤ ↦ ‖β K m‖) ∧ (∑' m : ℤ, ‖β K m‖) ≤ B)
    (hαK : Tendsto (fun K : ℕ ↦ ‖α K (K₁ K)‖) atTop (𝓝 0))
    (hβK : Tendsto (fun K : ℕ ↦ ‖β K (K₂ K)‖) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦
      (∑' p : ℤ × ℤ, α K p.1 * β K p.2 * c (p.2 - p.1 + s K)) -
        ∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K₁ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K₂ K},
          α K q.1.1 * β K q.2.1 * c (q.2.1 - q.1.1 + s K)) atTop (𝓝 0) := by
  obtain ⟨M, _, hcM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, ‖c k‖ ≤ M := by
    refine ⟨1 + ∑' k : ℤ, ‖c k‖ ^ 2,
      add_nonneg zero_le_one ((sq_nonneg _).trans (hc.le_tsum 0 fun _ _ ↦ sq_nonneg _)), fun k ↦ ?_⟩
    have hle := hc.le_tsum k fun _ _ ↦ sq_nonneg _; nlinarith [sq_nonneg (‖c k‖ - 1)]
  obtain ⟨Bα, hBα⟩ := hα_sum; obtain ⟨Bβ, hBβ⟩ := hβ_sum
  have hBα0 : 0 ≤ Bα := (norm_nonneg (α 0 0)).trans
    (((hBα 0).1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans (hBα 0).2)
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg (β 0 0)).trans
    (((hBβ 0).1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans (hBβ 0).2)
  have hmaj_bound : Tendsto (fun K : ℕ ↦
      M * (‖α K (K₁ K)‖ * Bβ + Bα * ‖β K (K₂ K)‖)) atTop (𝓝 0) := by
    have h1 := hαK.mul_const Bβ; have h2 := hβK.const_mul Bα
    simp only [zero_mul, mul_zero] at h1 h2; simpa using (h1.add h2).const_mul M
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hmaj_bound ε hε] with K hKb
  rw [dist_zero_right] at hKb ⊢; rw [Real.norm_of_nonneg (by positivity)] at hKb
  classical
  let A : Set (ℤ × ℤ) := {p | p.1 ≠ 0 ∧ p.1 ≠ K₁ K ∧ p.2 ≠ 0 ∧ p.2 ≠ K₂ K}
  let g : ℤ × ℤ → ℂ := fun p ↦ α K p.1 * β K p.2 * c (p.2 - p.1 + s K)
  have hg_maj : Summable (fun p : ℤ × ℤ ↦ M * (‖α K p.1‖ * ‖β K p.2‖)) :=
    (summable_mul_of_summable_norm
      ((hBα K).1.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      ((hBβ K).1.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).mul_left M
  have hg_dom : ∀ p : ℤ × ℤ, ‖g p‖ ≤ M * (‖α K p.1‖ * ‖β K p.2‖) := fun p ↦ by
    dsimp [g]; rw [norm_mul, norm_mul, mul_comm M _]
    exact mul_le_mul_of_nonneg_left (hcM _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hg_sum : Summable g := Summable.of_norm_bounded hg_maj hg_dom
  let eA : A ≃ {k : ℤ // k ≠ 0 ∧ k ≠ K₁ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K₂ K} :=
    { toFun := fun p ↦ (⟨p.1.1, p.2.1, p.2.2.1⟩, ⟨p.1.2, p.2.2.2.1, p.2.2.2.2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hA_eq : (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K₁ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K₂ K},
      α K q.1.1 * β K q.2.1 * c (q.2.1 - q.1.1 + s K)) = ∑' p : ℤ × ℤ, A.indicator g p := by
    rw [← tsum_subtype A g, ← eA.tsum_eq]; rfl
  have hdiff_eq : (∑' p : ℤ × ℤ, g p) - (∑' p : ℤ × ℤ, A.indicator g p) =
      ∑' p : ℤ × ℤ, Aᶜ.indicator g p := by
    have hadd : (fun p ↦ A.indicator g p + Aᶜ.indicator g p) = g := by
      ext p; by_cases hp : p ∈ A <;> simp [hp]
    have hts := ((hg_sum.indicator A).hasSum.add (hg_sum.indicator Aᶜ).hasSum).tsum_eq
    have hts' : (∑' p : ℤ × ℤ, g p) =
        (∑' p : ℤ × ℤ, A.indicator g p) + ∑' p : ℤ × ℤ, Aᶜ.indicator g p := by
      rw [← hts]; exact tsum_congr fun p ↦ (congrFun hadd p).symm
    exact sub_eq_iff_eq_add'.mpr hts'
  rw [hA_eq, hdiff_eq]
  let r₁ : ℤ × ℤ → ℝ := fun p ↦ if p.1 = K₁ K then M * (‖α K (K₁ K)‖ * ‖β K p.2‖) else 0
  let r₂ : ℤ × ℤ → ℝ := fun p ↦ if p.2 = K₂ K then M * (‖α K p.1‖ * ‖β K (K₂ K)‖) else 0
  have hr1_sum : HasSum r₁ (M * (‖α K (K₁ K)‖ * ∑' m : ℤ, ‖β K m‖)) := by
    have hs := (((hBβ K).1.hasSum.mul_left ‖α K (K₁ K)‖).mul_left M)
    refine (Prod.mk_right_injective (K₁ K)).hasSum_iff (fun p hp ↦ ?_) |>.mp
      (hs.congr_fun fun m ↦ by simp [r₁])
    have hp1 : p.1 ≠ K₁ K := fun h ↦ hp ⟨p.2, Prod.ext h.symm rfl⟩; simp [r₁, hp1]
  have hr2_sum : HasSum r₂ (M * ((∑' m : ℤ, ‖α K m‖) * ‖β K (K₂ K)‖)) := by
    have hs := (((hBα K).1.hasSum.mul_right ‖β K (K₂ K)‖).mul_left M)
    refine (Prod.mk_left_injective (K₂ K)).hasSum_iff (fun p hp ↦ ?_) |>.mp
      (hs.congr_fun fun m ↦ by simp [r₂])
    have hp2 : p.2 ≠ K₂ K := fun h ↦ hp ⟨p.1, Prod.ext rfl h.symm⟩; simp [r₂, hp2]
  have hpt_le : ∀ p : ℤ × ℤ, ‖Aᶜ.indicator g p‖ ≤ r₁ p + r₂ p := fun p ↦ by
    have hr10 : 0 ≤ r₁ p := by dsimp [r₁]; split_ifs <;> positivity
    have hr20 : 0 ≤ r₂ p := by dsimp [r₂]; split_ifs <;> positivity
    by_cases hp : p ∈ A
    · rw [indicator_of_notMem (by simp [hp]), norm_zero]; exact add_nonneg hr10 hr20
    · rw [indicator_of_mem (mem_compl hp)]
      by_cases h1 : p.1 = 0
      · simp only [g, h1, hα0, zero_mul, norm_zero]; exact add_nonneg hr10 hr20
      · by_cases h3 : p.2 = 0
        · simp only [g, h3, hβ0, mul_zero, zero_mul, norm_zero]; exact add_nonneg hr10 hr20
        · by_cases h2 : p.1 = K₁ K
          · have : M * (‖α K p.1‖ * ‖β K p.2‖) = r₁ p := by simp [r₁, h2]
            linarith [hg_dom p]
          · have h4 : p.2 = K₂ K := by by_contra h4; exact hp ⟨h1, h2, h3, h4⟩
            have : M * (‖α K p.1‖ * ‖β K p.2‖) = r₂ p := by simp [r₂, h4]
            linarith [hg_dom p]
  have hnorm_ind : Summable (fun p : ℤ × ℤ ↦ ‖Aᶜ.indicator g p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_le (hr1_sum.summable.add hr2_sum.summable)
  have hle1 := norm_tsum_le_tsum_norm hnorm_ind
  have hle2 := hnorm_ind.tsum_le_tsum hpt_le (hr1_sum.summable.add hr2_sum.summable)
  rw [(hr1_sum.add hr2_sum).tsum_eq] at hle2
  have hle3 : M * (‖α K (K₁ K)‖ * ∑' m : ℤ, ‖β K m‖) +
      M * ((∑' m : ℤ, ‖α K m‖) * ‖β K (K₂ K)‖) ≤
      M * (‖α K (K₁ K)‖ * Bβ + Bα * ‖β K (K₂ K)‖) := by
    have ha := mul_le_mul_of_nonneg_left (hBβ K).2 (norm_nonneg (α K (K₁ K)))
    have hb := mul_le_mul_of_nonneg_right (hBα K).2 (norm_nonneg (β K (K₂ K)))
    nlinarith
  exact (hle1.trans (hle2.trans hle3)).trans_lt hKb

private lemma tendsto_tsum_forbid_of_full_tendsto {q : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval q 0 1) {α β : ℕ → ℤ → ℂ} {K₁ K₂ s : ℕ → ℤ}
    (hα0 : ∀ K, α K 0 = 0) (hβ0 : ∀ K, β K 0 = 0)
    (hα_sum : ∃ B : ℝ, ∀ K, Summable (fun m : ℤ ↦ ‖α K m‖) ∧ (∑' m : ℤ, ‖α K m‖) ≤ B)
    (hβ_sum : ∃ B : ℝ, ∀ K, Summable (fun m : ℤ ↦ ‖β K m‖) ∧ (∑' m : ℤ, ‖β K m‖) ≤ B)
    (hαK : Tendsto (fun K : ℕ ↦ ‖α K (K₁ K)‖) atTop (𝓝 0))
    (hβK : Tendsto (fun K : ℕ ↦ ‖β K (K₂ K)‖) atTop (𝓝 0))
    (hfull : Tendsto (fun K : ℕ ↦
      ∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff q (p.2 - p.1 + s K)) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦
      ∑' q' : {k : ℤ // k ≠ 0 ∧ k ≠ K₁ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K₂ K},
        α K q'.1.1 * β K q'.2.1 * hillFourierCoeff q (q'.2.1 - q'.1.1 + s K)) atTop (𝓝 0) := by
  have hc_sq := (hasSum_sq_fourierCoeffOn zero_lt_one (memLp_two_of_ac
    (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac))).summable
  have homit := tendsto_omitted_slices_atTop hc_sq (s := s) hα0 hβ0 hα_sum hβ_sum hαK hβK
  have hsub := hfull.sub homit; rw [sub_zero] at hsub
  exact hsub.congr fun K ↦ by
    change (∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff q (p.2 - p.1 + s K)) -
      ((∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff q (p.2 - p.1 + s K)) -
        ∑' q' : {k : ℤ // k ≠ 0 ∧ k ≠ K₁ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K₂ K},
          α K q'.1.1 * β K q'.2.1 * hillFourierCoeff q (q'.2.1 - q'.1.1 + s K)) = _
    exact sub_sub_cancel _ _

private def shiftForbidEquiv (K : ℤ) :
    {k : ℤ // k ≠ 0 ∧ k ≠ K} ≃ {k : ℤ // k ≠ 0 ∧ k ≠ -K} where
  toFun k := ⟨k.1 - K, sub_ne_zero.mpr k.2.2, fun h ↦ k.2.1 (by omega)⟩
  invFun k := ⟨k.1 + K, fun h ↦ k.2.2 (by omega), fun h ↦ k.2.1 (by omega)⟩
  left_inv k := Subtype.ext (by ring)
  right_inv k := Subtype.ext (by ring)

private lemma primQCentered_setup {qReg : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    AbsolutelyContinuousOnInterval (fun x ↦ (hillPrimQCentered qReg x : ℂ)) 0 1 ∧
      Summable (fun m : ℤ ↦
        ‖fourierCoeffOn zero_lt_one (fun x ↦ (hillPrimQCentered qReg x : ℂ)) m‖) ∧
      (∑' m : ℤ,
        ‖fourierCoeffOn zero_lt_one (fun x ↦ (hillPrimQCentered qReg x : ℂ)) m‖) ≤
        primCoeffBound qReg := by
  have hQB := summable_norm_fourierCoeffOn_primQ hac hc0
  exact ⟨(ac_and_deriv_hillPrimQCentered hac.continuousOn.intervalIntegrable).1, hQB.1, hQB.2⟩

private lemma summable_neg_fourierCoeffOn {f : ℝ → ℂ} {B : ℝ}
    (hf : Summable (fun m : ℤ ↦ ‖fourierCoeffOn zero_lt_one f m‖) ∧
      (∑' m : ℤ, ‖fourierCoeffOn zero_lt_one f m‖) ≤ B) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffOn zero_lt_one f (-m)‖) ∧
      (∑' m : ℤ, ‖fourierCoeffOn zero_lt_one f (-m)‖) ≤ B :=
  ⟨(Equiv.neg ℤ).summable_iff.mpr hf.1,
    ((Equiv.neg ℤ).tsum_eq (fun m ↦ ‖fourierCoeffOn zero_lt_one f m‖)).trans_le hf.2⟩

/-- Convergence `S₁(K) → 0` as `K → ∞` ((2.40)). -/
theorem tendsto_tsum_S1_atTop {qReg : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    Tendsto (fun K : ℕ ↦
      ∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
          hillFourierCoeff qReg (-q.2.1) / ((q.1.1 : ℂ) * (q.2.1 : ℂ))) atTop (𝓝 0) := by
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  let Qc : ℝ → ℂ := fun x ↦ (hillPrimQCentered qReg x : ℂ)
  obtain ⟨hQ_ac, hQ_sum, hQ_bd⟩ := primQCentered_setup hac hc0
  have hfull_zero : (∑' p : ℤ × ℤ,
      fourierCoeffOn zero_lt_one Qc p.1 * fourierCoeffOn zero_lt_one Qc (-p.2) *
        hillFourierCoeff qReg (p.2 - p.1 + 0)) = 0 := by
    rw [tsum_double_fourierCoeffOn_eq hac hQ_ac hQ_ac hQ_sum hQ_sum 0]
    have hzero := congrArg (Complex.ofReal : ℝ → ℂ)
      (integral_hillPrimQCentered_sq_mul_eq_zero hq_int hc0)
    rw [Complex.ofReal_zero] at hzero
    calc (∫ x in (0 : ℝ)..1, Qc x * Qc x * (qReg x : ℂ) * Complex.exp (-2 * π * I * (0 : ℤ) * x)) =
        ∫ x in (0 : ℝ)..1, ((hillPrimQCentered qReg x ^ 2 * qReg x : ℝ) : ℂ) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp [Qc]; push_cast; simp [sq, mul_assoc]
      _ = ((∫ x in (0 : ℝ)..1, hillPrimQCentered qReg x ^ 2 * qReg x : ℝ) : ℂ) :=
          intervalIntegral.integral_ofReal
      _ = 0 := hzero
  let α : ℕ → ℤ → ℂ := fun _ m ↦ fourierCoeffOn zero_lt_one Qc m
  let β : ℕ → ℤ → ℂ := fun _ m ↦ fourierCoeffOn zero_lt_one Qc (-m)
  have hα0 : ∀ K, α K 0 = 0 := fun _ ↦ by
    dsimp [α, Qc]; simp [fourierCoeffOn_hillPrimQCentered hq_int hc0]
  have hβ0 : ∀ K, β K 0 = 0 := fun _ ↦ by
    dsimp [β, Qc]; simp [fourierCoeffOn_hillPrimQCentered hq_int hc0]
  have hαK : Tendsto (fun K : ℕ ↦ ‖α K (K : ℤ)‖) atTop (𝓝 0) :=
    (hQ_sum.comp_injective Int.ofNat_injective).tendsto_atTop_zero
  have hβK : Tendsto (fun K : ℕ ↦ ‖β K (K : ℤ)‖) atTop (𝓝 0) :=
    (hQ_sum.comp_injective (neg_injective.comp Nat.cast_injective)).tendsto_atTop_zero
  have hsub := tendsto_tsum_forbid_of_full_tendsto hac (α := α) (β := β) (K₁ := fun K ↦ (K : ℤ))
    (K₂ := fun K ↦ (K : ℤ)) (s := fun _ ↦ 0) hα0 hβ0
    ⟨primCoeffBound qReg, fun _ ↦ ⟨hQ_sum, hQ_bd⟩⟩
    ⟨primCoeffBound qReg, fun _ ↦ summable_neg_fourierCoeffOn ⟨hQ_sum, hQ_bd⟩⟩ hαK hβK
    (tendsto_const_nhds.congr fun _ ↦ hfull_zero.symm)
  have hscaled := hsub.const_mul (4 * (π : ℂ) ^ 2); rw [mul_zero] at hscaled
  refine hscaled.congr fun K ↦ ?_
  rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
  change 4 * (π : ℂ) ^ 2 *
      (fourierCoeffOn zero_lt_one Qc q.1.1 * fourierCoeffOn zero_lt_one Qc (-q.2.1) *
        hillFourierCoeff qReg (q.2.1 - q.1.1 + 0)) = _
  rw [fourierCoeffOn_hillPrimQCentered hq_int hc0 q.1.1,
    fourierCoeffOn_hillPrimQCentered hq_int hc0 (-q.2.1)]
  simp only [q.1.2.1, neg_ne_zero.mpr q.2.2.1, ↓reduceIte, add_zero]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq1 : (q.1.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr q.1.2.1
  have hq2 : (q.2.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr q.2.2.1
  push_cast; field_simp; ring_nf; rw [I_sq]; ring

/-- Convergence `S₂(K) → 0` as `K → ∞` ((2.39)). -/
theorem tendsto_tsum_S2_atTop {qReg : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    Tendsto (fun K : ℕ ↦
      ∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
          hillFourierCoeff qReg (-q.2.1) / ((q.2.1 : ℂ) * ((K : ℂ) - q.1.1))) atTop (𝓝 0) := by
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  let Qc : ℝ → ℂ := fun x ↦ (hillPrimQCentered qReg x : ℂ)
  obtain ⟨hQ_ac, hQ_sum, hQ_bd⟩ := primQCentered_setup hac hc0
  have hGpB := fun K : ℤ ↦ summable_norm_fourierCoeffOn_primGPos hac K
  let α : ℕ → ℤ → ℂ := fun K m ↦ fourierCoeffOn zero_lt_one (hillPrimGPosCentered qReg (K : ℤ)) m
  let β : ℕ → ℤ → ℂ := fun _ m ↦ fourierCoeffOn zero_lt_one Qc (-m)
  have hα0 : ∀ K, α K 0 = 0 := fun K ↦ by
    simp [α, fourierCoeffOn_hillPrimGPosCentered hq_int (K : ℤ)]
  have hβ0 : ∀ K, β K 0 = 0 := fun _ ↦ by
    dsimp [β, Qc]; simp [fourierCoeffOn_hillPrimQCentered hq_int hc0]
  have hαK : Tendsto (fun K : ℕ ↦ ‖α K (-(K : ℤ))‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : -(K : ℤ) ≠ 0 := by omega
    dsimp only [α]; rw [fourierCoeffOn_hillPrimGPosCentered hq_int (K : ℤ) (-(K : ℤ))]
    simp only [hK0, ↓reduceIte, neg_add_cancel, hc0, zero_div, norm_zero]
  have hβK : Tendsto (fun K : ℕ ↦ ‖β K (K : ℤ)‖) atTop (𝓝 0) :=
    (hQ_sum.comp_injective (neg_injective.comp Nat.cast_injective)).tendsto_atTop_zero
  have hfull_lim : Tendsto (fun K : ℕ ↦
      ∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff qReg (p.2 - p.1 + -(K : ℤ)))
      atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦
        ∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff qReg (p.2 - p.1 + -(K : ℤ))) =
        fun K : ℕ ↦ ∫ x in (0 : ℝ)..1,
          hillPrimGPosCentered qReg (K : ℤ) x * (Qc x * (qReg x : ℂ)) *
            Complex.exp (2 * π * I * (1 : ℤ) * (K : ℂ) * x) := by
      ext K
      rw [tsum_double_fourierCoeffOn_eq hac (ac_and_deriv_hillPrimGPosCentered hq_int (K : ℤ)).1
        hQ_ac (hGpB (K : ℤ)).1 hQ_sum (-(K : ℤ))]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hexp : Complex.exp (-2 * π * I * ((-(K : ℤ) : ℤ) : ℂ) * x) =
          Complex.exp (2 * π * I * (1 : ℤ) * (K : ℂ) * x) := by congr 1; push_cast; ring
      rw [hexp]; ring
    rw [heq]
    exact tendsto_integral_hillPrimGPosCentered_mul_atTop hq_int
      (hQ_ac.continuousOn.intervalIntegrable.mul_continuousOn
        (Complex.continuous_ofReal.comp_continuousOn hac.continuousOn)) 1
  have hsub := tendsto_tsum_forbid_of_full_tendsto hac hα0 hβ0
    ⟨primCoeffBound qReg, fun K ↦ hGpB (K : ℤ)⟩
    ⟨primCoeffBound qReg, fun _ ↦ summable_neg_fourierCoeffOn ⟨hQ_sum, hQ_bd⟩⟩ hαK hβK hfull_lim
  have hscaled := hsub.const_mul (-4 * (π : ℂ) ^ 2); rw [mul_zero] at hscaled
  refine hscaled.congr fun K ↦ ?_
  rw [← tsum_mul_left, ← ((shiftForbidEquiv (K : ℤ)).prodCongr (Equiv.refl _)).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  change -4 * (π : ℂ) ^ 2 *
      (fourierCoeffOn zero_lt_one (hillPrimGPosCentered qReg (K : ℤ)) (q.1.1 - K) *
        fourierCoeffOn zero_lt_one Qc (-q.2.1) *
        hillFourierCoeff qReg (q.2.1 - (q.1.1 - K) + -(K : ℤ))) = _
  rw [fourierCoeffOn_hillPrimGPosCentered hq_int (K : ℤ) (q.1.1 - K),
    fourierCoeffOn_hillPrimQCentered hq_int hc0 (-q.2.1)]
  simp only [sub_ne_zero.mpr q.1.2.2, neg_ne_zero.mpr q.2.2.1, ↓reduceIte]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq2 : (q.2.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr q.2.2.1
  have hq1K : (q.1.1 : ℂ) - K ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast q.1.2.2)
  rw [show (K : ℂ) - q.1.1 = -((q.1.1 : ℂ) - K) by ring,
    show (q.1.1 - K : ℤ) + K = q.1.1 by ring,
    show q.2.1 - (q.1.1 - K) + -(K : ℤ) = q.2.1 - q.1.1 by ring]
  push_cast; field_simp; ring_nf; rw [I_sq]; ring

/-- Convergence `S₃(K) → 0` as `K → ∞` ((2.39)). -/
theorem tendsto_tsum_S3_atTop {qReg : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    Tendsto (fun K : ℕ ↦
      ∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
          hillFourierCoeff qReg (-q.2.1) / ((q.1.1 : ℂ) * ((K : ℂ) - q.2.1))) atTop (𝓝 0) := by
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  let Qc : ℝ → ℂ := fun x ↦ (hillPrimQCentered qReg x : ℂ)
  obtain ⟨hQ_ac, hQ_sum, hQ_bd⟩ := primQCentered_setup hac hc0
  have hGnB := fun K : ℤ ↦ summable_norm_fourierCoeffOn_primGNeg hac K
  let α : ℕ → ℤ → ℂ := fun _ m ↦ fourierCoeffOn zero_lt_one Qc m
  let β : ℕ → ℤ → ℂ := fun K m ↦ fourierCoeffOn zero_lt_one (hillPrimGNegCentered qReg (K : ℤ)) (-m)
  have hα0 : ∀ K, α K 0 = 0 := fun _ ↦ by
    dsimp [α, Qc]; simp [fourierCoeffOn_hillPrimQCentered hq_int hc0]
  have hβ0 : ∀ K, β K 0 = 0 := fun K ↦ by
    simp [β, fourierCoeffOn_hillPrimGNegCentered hq_int (K : ℤ)]
  have hβ_sum : ∀ K, Summable (fun m : ℤ ↦ ‖β K m‖) ∧ (∑' m : ℤ, ‖β K m‖) ≤ primCoeffBound qReg :=
    fun K ↦ summable_neg_fourierCoeffOn (hGnB (K : ℤ))
  have hαK : Tendsto (fun K : ℕ ↦ ‖α K (K : ℤ)‖) atTop (𝓝 0) :=
    (hQ_sum.comp_injective Int.ofNat_injective).tendsto_atTop_zero
  have hβK : Tendsto (fun K : ℕ ↦ ‖β K (-(K : ℤ))‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℤ) ≠ 0 := by omega
    dsimp only [β]; rw [neg_neg, fourierCoeffOn_hillPrimGNegCentered hq_int (K : ℤ) (K : ℤ)]
    simp only [hK0, ↓reduceIte, sub_self, hc0, zero_div, norm_zero]
  have hfull_lim : Tendsto (fun K : ℕ ↦
      ∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff qReg (p.2 - p.1 + (K : ℤ)))
      atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦
        ∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff qReg (p.2 - p.1 + (K : ℤ))) =
        fun K : ℕ ↦ ∫ x in (0 : ℝ)..1,
          hillPrimGNegCentered qReg (K : ℤ) x * (Qc x * (qReg x : ℂ)) *
            Complex.exp (2 * π * I * (-1 : ℤ) * (K : ℂ) * x) := by
      ext K
      rw [tsum_double_fourierCoeffOn_eq hac hQ_ac
        (ac_and_deriv_hillPrimGNegCentered hq_int (K : ℤ)).1 hQ_sum (hGnB (K : ℤ)).1 (K : ℤ)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [Qc]
      rw [show -2 * π * I * ((K : ℤ) : ℂ) * x =
          2 * π * I * (-1 : ℤ) * (K : ℂ) * x by push_cast; ring]
      ring
    rw [heq]
    exact tendsto_integral_hillPrimGNegCentered_mul_atTop hq_int
      (hQ_ac.continuousOn.intervalIntegrable.mul_continuousOn
        (Complex.continuous_ofReal.comp_continuousOn hac.continuousOn)) (-1)
  have hsub := tendsto_tsum_forbid_of_full_tendsto hac hα0 hβ0
    ⟨primCoeffBound qReg, fun _ ↦ ⟨hQ_sum, hQ_bd⟩⟩ ⟨primCoeffBound qReg, hβ_sum⟩ hαK hβK
    hfull_lim
  have hscaled := hsub.const_mul (-4 * (π : ℂ) ^ 2); rw [mul_zero] at hscaled
  refine hscaled.congr fun K ↦ ?_
  rw [← tsum_mul_left, ← ((Equiv.refl _).prodCongr (shiftForbidEquiv (K : ℤ))).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  change -4 * (π : ℂ) ^ 2 *
      (fourierCoeffOn zero_lt_one Qc q.1.1 *
        fourierCoeffOn zero_lt_one (hillPrimGNegCentered qReg (K : ℤ)) (-(q.2.1 - K)) *
        hillFourierCoeff qReg (q.2.1 - K - q.1.1 + (K : ℤ))) = _
  rw [fourierCoeffOn_hillPrimQCentered hq_int hc0 q.1.1,
    fourierCoeffOn_hillPrimGNegCentered hq_int (K : ℤ) (-(q.2.1 - K))]
  simp only [q.1.2.1, neg_ne_zero.mpr (sub_ne_zero.mpr q.2.2.2), ↓reduceIte]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq1 : (q.1.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr q.1.2.1
  have hq2K : -((q.2.1 : ℂ) - K) ≠ 0 :=
    neg_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast q.2.2.2))
  rw [show (K : ℂ) - q.2.1 = -((q.2.1 : ℂ) - K) by ring,
    show -(q.2.1 - K) - K = -q.2.1 by ring, show q.2.1 - K - q.1.1 + K = q.2.1 - q.1.1 by ring]
  push_cast; field_simp; ring_nf; rw [I_sq]; ring

/-- Convergence `S₄(K) → 0` as `K → ∞` ((2.39)). -/
theorem tendsto_tsum_S4_atTop {qReg : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) :
    Tendsto (fun K : ℕ ↦
      ∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
          hillFourierCoeff qReg (-q.2.1) /
            (((K : ℂ) - q.1.1) * ((K : ℂ) - q.2.1))) atTop (𝓝 0) := by
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  have hGpB := fun K : ℤ ↦ summable_norm_fourierCoeffOn_primGPos hac K
  have hGnB := fun K : ℤ ↦ summable_norm_fourierCoeffOn_primGNeg hac K
  let α : ℕ → ℤ → ℂ := fun K m ↦ fourierCoeffOn zero_lt_one (hillPrimGPosCentered qReg (K : ℤ)) m
  let β : ℕ → ℤ → ℂ := fun K m ↦ fourierCoeffOn zero_lt_one (hillPrimGNegCentered qReg (K : ℤ)) (-m)
  have hα0 : ∀ K, α K 0 = 0 := fun K ↦ by
    simp [α, fourierCoeffOn_hillPrimGPosCentered hq_int (K : ℤ)]
  have hβ0 : ∀ K, β K 0 = 0 := fun K ↦ by
    simp [β, fourierCoeffOn_hillPrimGNegCentered hq_int (K : ℤ)]
  have hβ_sum : ∀ K, Summable (fun m : ℤ ↦ ‖β K m‖) ∧ (∑' m : ℤ, ‖β K m‖) ≤ primCoeffBound qReg :=
    fun K ↦ ⟨(Equiv.neg ℤ).summable_iff.mpr (hGnB (K : ℤ)).1,
      ((Equiv.neg ℤ).tsum_eq
        (fun m ↦ ‖fourierCoeffOn zero_lt_one (hillPrimGNegCentered qReg (K : ℤ)) m‖)).trans_le
        (hGnB (K : ℤ)).2⟩
  have hnorm0 : Tendsto (fun K : ℕ ↦ ‖hillFourierCoeff qReg 0‖ / (2 * π * (K : ℝ)))
      atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := ‖hillFourierCoeff qReg 0‖ / (2 * π))).div_atTop
      tendsto_natCast_atTop_atTop).congr fun K ↦ by rw [div_div, mul_assoc]
  have hαK : Tendsto (fun K : ℕ ↦ ‖α K (-(K : ℤ))‖) atTop (𝓝 0) := by
    refine hnorm0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : -(K : ℤ) ≠ 0 := by omega
    have heq : α K (-(K : ℤ)) = hillFourierCoeff qReg 0 / (2 * π * I * (-(K : ℤ) : ℤ)) := by
      simp [α, fourierCoeffOn_hillPrimGPosCentered hq_int (K : ℤ) (-(K : ℤ)), hK0]
    rw [heq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Int.cast_neg, Int.cast_natCast, norm_neg, Complex.norm_natCast]
  have hβK : Tendsto (fun K : ℕ ↦ ‖β K (-(K : ℤ))‖) atTop (𝓝 0) := by
    refine hnorm0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℤ) ≠ 0 := by omega
    have heq : β K (-(K : ℤ)) = hillFourierCoeff qReg 0 / (2 * π * I * (K : ℤ)) := by
      dsimp only [β]; rw [neg_neg, fourierCoeffOn_hillPrimGNegCentered hq_int (K : ℤ) (K : ℤ)]
      simp only [hK0, ↓reduceIte, sub_self]
    rw [heq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Int.cast_natCast, Complex.norm_natCast]
  have hfull_lim : Tendsto (fun K : ℕ ↦
      ∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff qReg (p.2 - p.1 + 0))
      atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦
        ∑' p : ℤ × ℤ, α K p.1 * β K p.2 * hillFourierCoeff qReg (p.2 - p.1 + 0)) =
        fun K : ℕ ↦ ∫ x in (0 : ℝ)..1,
          hillPrimGPosCentered qReg (K : ℤ) x *
            (hillPrimGNegCentered qReg (K : ℤ) x * (qReg x : ℂ)) * 1 := by
      ext K
      rw [tsum_double_fourierCoeffOn_eq hac (ac_and_deriv_hillPrimGPosCentered hq_int (K : ℤ)).1
        (ac_and_deriv_hillPrimGNegCentered hq_int (K : ℤ)).1 (hGpB (K : ℤ)).1 (hGnB (K : ℤ)).1 0]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; simp [mul_assoc]
    rw [heq]
    have hGp_unif := Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_hillPrimGPosCentered_cocompact hq_int)
    have hGn_unif := Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_hillPrimGNegCentered_cocompact hq_int)
    let L1 : ℝ := ∫ x in (0 : ℝ)..1, |qReg x|
    have hL1_nn : 0 ≤ L1 := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := Real.sqrt (ε / (L1 + 1))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop (cocompact ℤ) :=
      (tendsto_natCast_atTop_atTop : Tendsto Nat.cast atTop (atTop : Filter ℤ)).mono_right
        atTop_le_cocompact
    filter_upwards [hnat.eventually (hGp_unif δ hδ), hnat.eventually (hGn_unif δ hδ)]
      with K hKp hKn
    rw [dist_zero_right]
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun x ↦ hillPrimGPosCentered qReg (K : ℤ) x *
        (hillPrimGNegCentered qReg (K : ℤ) x * (qReg x : ℂ)) * 1) zero_le_one
    have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
        ‖hillPrimGPosCentered qReg (K : ℤ) x *
          (hillPrimGNegCentered qReg (K : ℤ) x * (qReg x : ℂ)) * 1‖ ≤
          (ε / (L1 + 1)) * |qReg x| := fun x hx ↦ by
      have hp := hKp x hx; have hn' := hKn x hx; rw [Pi.zero_apply, dist_zero_left] at hp hn'
      rw [mul_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      have hmul_le : ‖hillPrimGPosCentered qReg (K : ℤ) x‖ *
          ‖hillPrimGNegCentered qReg (K : ℤ) x‖ ≤ ε / (L1 + 1) :=
        (mul_le_mul hp.le hn'.le (norm_nonneg _) hδ.le).trans_eq
          (Real.mul_self_sqrt (by positivity))
      exact mul_le_mul_of_nonneg_right hmul_le (abs_nonneg _)
    have hint_f : IntervalIntegrable
        (fun x ↦ ‖hillPrimGPosCentered qReg (K : ℤ) x *
          (hillPrimGNegCentered qReg (K : ℤ) x * (qReg x : ℂ)) * 1‖) volume 0 1 :=
      ((((intervalIntegrable_ofReal hq_int).continuousOn_mul
        (ac_and_deriv_hillPrimGNegCentered hq_int (K : ℤ)).1.continuousOn).continuousOn_mul
        (ac_and_deriv_hillPrimGPosCentered hq_int (K : ℤ)).1.continuousOn).mul_const 1).norm
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_f (hq_int.abs.const_mul _)
      hbound
    rw [intervalIntegral.integral_const_mul] at hmono
    calc ‖∫ x in (0 : ℝ)..1, hillPrimGPosCentered qReg (K : ℤ) x *
          (hillPrimGNegCentered qReg (K : ℤ) x * (qReg x : ℂ)) * 1‖
        ≤ (ε / (L1 + 1)) * L1 := hn.trans hmono
      _ < (ε / (L1 + 1)) * (L1 + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hsub := tendsto_tsum_forbid_of_full_tendsto hac hα0 hβ0
    ⟨primCoeffBound qReg, fun K ↦ hGpB (K : ℤ)⟩ ⟨primCoeffBound qReg, hβ_sum⟩ hαK hβK hfull_lim
  have hscaled := hsub.const_mul (4 * (π : ℂ) ^ 2); rw [mul_zero] at hscaled
  refine hscaled.congr fun K ↦ ?_
  rw [← tsum_mul_left, ← ((shiftForbidEquiv (K : ℤ)).prodCongr (shiftForbidEquiv (K : ℤ))).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  change 4 * (π : ℂ) ^ 2 *
      (fourierCoeffOn zero_lt_one (hillPrimGPosCentered qReg (K : ℤ)) (q.1.1 - K) *
        fourierCoeffOn zero_lt_one (hillPrimGNegCentered qReg (K : ℤ)) (-(q.2.1 - K)) *
        hillFourierCoeff qReg (q.2.1 - K - (q.1.1 - K) + 0)) = _
  rw [fourierCoeffOn_hillPrimGPosCentered hq_int (K : ℤ) (q.1.1 - K),
    fourierCoeffOn_hillPrimGNegCentered hq_int (K : ℤ) (-(q.2.1 - K))]
  simp only [sub_ne_zero.mpr q.1.2.2, neg_ne_zero.mpr (sub_ne_zero.mpr q.2.2.2), ↓reduceIte]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq1K : (q.1.1 : ℂ) - K ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast q.1.2.2)
  have hq2K : -((q.2.1 : ℂ) - K) ≠ 0 :=
    neg_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast q.2.2.2))
  rw [show (K : ℂ) - q.1.1 = -((q.1.1 : ℂ) - K) by ring,
    show (K : ℂ) - q.2.1 = -((q.2.1 : ℂ) - K) by ring,
    show (q.1.1 - K : ℤ) + K = q.1.1 by ring, show -(q.2.1 - K) - K = -q.2.1 by ring,
    show q.2.1 - K - (q.1.1 - K) + 0 = q.2.1 - q.1.1 by ring]
  push_cast; field_simp; ring_nf; rw [I_sq]; ring

/-- Asymptotics `(2π)⁻⁴ K⁻² (S₁(K) + S₂(K) + S₃(K) + S₄(K)) = o(K⁻²)` as `K → ∞`. -/
theorem isLittleO_tsum_S_sum_of_ac {qReg : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    (fun K : ℕ ↦
      (2 * (π : ℂ)) ^ (-4 : ℤ) * ((K : ℂ) ^ 2)⁻¹ *
        ((∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
            hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
              hillFourierCoeff qReg (-q.2.1) / ((q.1.1 : ℂ) * (q.2.1 : ℂ))) +
         (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
            hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
              hillFourierCoeff qReg (-q.2.1) / ((q.2.1 : ℂ) * ((K : ℂ) - q.1.1))) +
         (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
            hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
              hillFourierCoeff qReg (-q.2.1) / ((q.1.1 : ℂ) * ((K : ℂ) - q.2.1))) +
         (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
            hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
              hillFourierCoeff qReg (-q.2.1) /
                (((K : ℂ) - q.1.1) * ((K : ℂ) - q.2.1))))) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hsum : Tendsto (fun K : ℕ ↦ (2 * (π : ℂ)) ^ (-4 : ℤ) *
      ((∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
          hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
            hillFourierCoeff qReg (-q.2.1) / ((q.1.1 : ℂ) * (q.2.1 : ℂ))) +
       (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
          hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
            hillFourierCoeff qReg (-q.2.1) / ((q.2.1 : ℂ) * ((K : ℂ) - q.1.1))) +
       (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
          hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
            hillFourierCoeff qReg (-q.2.1) / ((q.1.1 : ℂ) * ((K : ℂ) - q.2.1))) +
       (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} × {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
          hillFourierCoeff qReg q.1.1 * hillFourierCoeff qReg (q.2.1 - q.1.1) *
            hillFourierCoeff qReg (-q.2.1) /
              (((K : ℂ) - q.1.1) * ((K : ℂ) - q.2.1))))) atTop (𝓝 0) := by
    have h := (((tendsto_tsum_S1_atTop hac hc0).add (tendsto_tsum_S2_atTop hac hc0)).add
      (tendsto_tsum_S3_atTop hac hc0)).add (tendsto_tsum_S4_atTop hac) |>.const_mul
      ((2 * (π : ℂ)) ^ (-4 : ℤ))
    simpa using h
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hsum ε hε] with K hK
  rw [dist_zero_right] at hK
  rw [mul_comm ((2 * (π : ℂ)) ^ (-4 : ℤ)) _, mul_assoc, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hK.le (by positivity)

/-- Asymptotics for the `a₂` double sum ((2.38), (2.39)). -/
theorem isLittleO_tsum_a2_of_ac {qReg : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    (fun K : ℕ ↦
      (2 * (π : ℂ)) ^ (-4 : ℤ) *
        ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
          hillFourierCoeff qReg p.1.1 * hillFourierCoeff qReg p.1.2 *
            hillFourierCoeff qReg (-p.1.1 - p.1.2) /
              (((p.1.1 : ℂ) * ((K : ℂ) - p.1.1)) *
                (((p.1.1 + p.1.2 : ℤ) : ℂ) * ((K : ℂ) - ((p.1.1 + p.1.2 : ℤ) : ℂ))))) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hc_sq := (hasSum_sq_fourierCoeffOn zero_lt_one (memLp_two_of_ac
    (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac))).summable
  refine (isLittleO_tsum_S_sum_of_ac hac hc0).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with K hK
  obtain ⟨hS1, hS2, hS3, hS4⟩ := summable_a2_pieces_of_summable_sq (K : ℤ) (hillFourierCoeff qReg)
    hc_sq
  have h1 := tsum_a2_reindexed (K : ℤ) (hillFourierCoeff qReg)
  have h2 := tsum_a2_partial_fraction_split (K : ℤ) (by omega) (hillFourierCoeff qReg)
    hS1 hS2 hS3 hS4
  simp only [Int.cast_natCast] at h1 h2
  rw [h1, h2]
  simp only [mul_assoc]

end Papers.arxiv_1504_06547
