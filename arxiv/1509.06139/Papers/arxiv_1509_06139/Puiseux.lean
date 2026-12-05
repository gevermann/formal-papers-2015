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

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import PaperLib.Combinatorics.Analytic.DeltaTransfer

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Square-Root Puiseux Expansion Algebra on Rescaled `Δ`-Domains

This module packages square-root Puiseux expansions
`f(z) = a + b (1 - z/ρ)^{1/2} + O(|1 - z/ρ|)` on rescaled `Δ`-domains
(`Combinatorics.Analytic.rescaledDeltaDomain`) and establishes their closure under sums,
differences, scalar multiples, products, reciprocals away from poles, and square roots on
`Complex.slitPlane`, together with Flajolet–Odlyzko `Δ`-domain coefficient transfer.

## Main declarations

- `Papers.arxiv_1509_06139.HasHalfExp`: square-root Puiseux expansion predicate on a rescaled
  `Δ`-domain.
- `Papers.arxiv_1509_06139.HasHalfExp.add`, `.sub`, `.const_mul`, `.mul`, `.inv_sub`, `.sqrt`,
  `Papers.arxiv_1509_06139.hasHalfExp_of_differentiableOn_ball`.
- `Papers.arxiv_1509_06139.HasHalfExp.isEquivalent_coeff`, `.isBigO_coeff`: Flajolet–Odlyzko
  coefficient extraction for `HasHalfExp`.

## Source correspondence

- Used throughout Sections 2–5 (Proposition 1, Lemma 4,
  Lemma 5, and Section 5) of `arXiv:1509.06139v1`.
-/

public section

open Filter Asymptotics Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-- A complex function `f` has a square-root Puiseux expansion
`a + b (1 - z/ρ)^{1/2} + O(|1 - z/ρ|)` on `rescaledDeltaDomain ρ φ R`. -/
structure HasHalfExp (ρ φ R : ℝ) (f : ℂ → ℂ) (a b : ℝ) : Prop where
  /-- `f` is holomorphic on the rescaled `Δ`-domain. -/
  diff : DifferentiableOn ℂ f (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R)
  /-- `f z - a - b (1 - z/ρ)^{1/2} = O(|1 - z/ρ|)` as `z → ρ` within the `Δ`-domain. -/
  exp : (fun z : ℂ ↦ f z - (a : ℂ) - (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
    =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)

/-- On `Complex.slitPlane`, the principal square root has strictly positive real part. -/
theorem re_cpow_half_pos_of_mem_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have harg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have harg_lt : w.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.mp hw).1
  have hcp : w ^ (1 / 2 : ℂ) = Complex.exp (Complex.log w * (1 / 2 : ℂ)) :=
    Complex.cpow_def_of_ne_zero hne (1 / 2 : ℂ)
  have hre : (Complex.log w * (1 / 2 : ℂ)).re = Real.log ‖w‖ / 2 := by
    simp [Complex.log_re]; ring
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [hcp, Complex.exp_re, hre, him]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma norm_one_sub_div_half_eq {ρ φ R : ℝ}
    (hφ0 : 0 ≤ φ) {z : ℂ} (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R) :
    ‖(1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)‖ = ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
  have hslit := Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0 hz
  have hne : (1 - z / (ρ : ℂ)) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hre : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by simp
  have him : (1 / 2 : ℂ).im = 0 := by simp
  rw [Complex.norm_cpow_of_ne_zero hne, hre, him, mul_zero, Real.exp_zero, div_one]

private lemma isBigO_one_sub_div_half {ρ φ R : ℝ} (hφ0 : 0 ≤ φ) :
    (fun z : ℂ ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
      =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [one_mul, norm_one_sub_div_half_eq hφ0 hz,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

private lemma isBigO_norm_le_half {ρ φ R : ℝ} (hρ : 0 < ρ) :
    (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)
      =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  have hlim : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖) (𝓝 (ρ : ℂ)) (𝓝 0) := by
    have h0 : ‖(1 : ℂ) - (ρ : ℂ) / (ρ : ℂ)‖ = 0 := by
      simp [div_self (ofReal_ne_zero.mpr hρ.ne')]
    rw [← h0]
    exact ((continuous_const.sub (continuous_id.div_const (ρ : ℂ))).norm).continuousAt.tendsto
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hlt : ∀ᶠ z in 𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ),
      ‖1 - z / (ρ : ℂ)‖ ≤ 1 :=
    nhdsWithin_le_nhds ((hlim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
  filter_upwards [hlt] with z hz
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖1 - z / (ρ : ℂ)‖ = ‖1 - z / (ρ : ℂ)‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le (norm_nonneg (1 - z / (ρ : ℂ))) with hn | hn
      · simp [← hn]
      · exact Real.rpow_le_rpow_of_exponent_ge hn hz (by norm_num)

private lemma isLittleO_norm_lt_half {ρ φ R : ℝ} (hρ : 0 < ρ) :
    (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  have hlim : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) (𝓝 (ρ : ℂ)) (𝓝 0) := by
    have h0 : ‖(1 : ℂ) - (ρ : ℂ) / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) = 0 := by
      simp [div_self (ofReal_ne_zero.mpr hρ.ne')]
    rw [← h0]
    exact (((continuous_const.sub (continuous_id.div_const (ρ : ℂ))).norm).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually (Iio_mem_nhds hc))] with z hz
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hz_le : ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) < c := by simpa only [Set.mem_Iio] using hz
  have hsq : ‖1 - z / (ρ : ℂ)‖ =
      ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) * ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  conv_lhs => rw [hsq]
  exact mul_le_mul_of_nonneg_right hz_le.le
    (Real.rpow_nonneg (norm_nonneg (1 - z / (ρ : ℂ))) _)

/-- Shrink a `HasHalfExp` expansion to a wider angle `φ' ≥ φ` and smaller radius `R' ≤ R`. -/
theorem HasHalfExp.mono {ρ φ φ' R R' : ℝ} {f : ℂ → ℂ} {a b : ℝ}
    (hφ : φ ≤ φ') (hR : R' ≤ R) (hf : HasHalfExp ρ φ R f a b) :
    HasHalfExp ρ φ' R' f a b := by
  have hsub := Combinatorics.Analytic.rescaledDeltaDomain_mono (ρ := (ρ : ℂ)) hφ hR
  exact ⟨hf.diff.mono hsub, hf.exp.mono (nhdsWithin_mono (ρ : ℂ) hsub)⟩

/-- A constant real function has Puiseux expansion `(c, 0)`. -/
theorem hasHalfExp_const (ρ φ R c : ℝ) : HasHalfExp ρ φ R (fun _ ↦ (c : ℂ)) c 0 := by
  refine ⟨differentiableOn_const _, Asymptotics.IsBigO.of_bound 0 ?_⟩
  filter_upwards with z
  simp

/-- A function differentiable on a ball `ball 0 r` (`ρ * R ≤ r`, `1 < R`) with real value `a` at
`ρ` has Puiseux expansion `(a, 0)` on `rescaledDeltaDomain ρ φ R`. -/
theorem hasHalfExp_of_differentiableOn_ball {ρ φ R r : ℝ} (hρ : 0 < ρ) (hR : 1 < R)
    (hr : ρ * R ≤ r) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    {a : ℝ} (hga : g (ρ : ℂ) = (a : ℂ)) :
    HasHalfExp ρ φ R g a 0 := by
  have hsub : Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R ⊆ Metric.ball 0 r := by
    intro z hz
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
      Combinatorics.Analytic.mem_deltaDomain_iff] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have hz_norm : ‖z‖ = ‖z / (ρ : ℂ)‖ * ρ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_mul_cancel₀ _ hρ.ne']
    nlinarith [hz.1]
  have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    nlinarith
  have hg_at : DifferentiableAt ℂ g (ρ : ℂ) :=
    hg.differentiableAt (Metric.isOpen_ball.mem_nhds hρ_mem)
  have hbig : (fun z : ℂ ↦ g z - g (ρ : ℂ)) =O[𝓝 (ρ : ℂ)] (fun z ↦ z - (ρ : ℂ)) :=
    hg_at.isBigO_sub
  refine ⟨hg.mono hsub, ?_⟩
  have hrewrite :
      (fun z : ℂ ↦ g z - (a : ℂ) - ((0 : ℝ) : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) =
        (fun z ↦ g z - g (ρ : ℂ)) := by
    ext z; simp [hga]
  rw [hrewrite]
  have hnorm : (fun z : ℂ ↦ z - (ρ : ℂ)) =O[𝓝 (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    refine Asymptotics.IsBigO.of_bound ρ ?_
    filter_upwards with z
    have hmul : z - (ρ : ℂ) = -((ρ : ℂ) * (1 - z / (ρ : ℂ))) := by
      have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      field_simp; ring
    rw [hmul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg (norm_nonneg _)]
  exact (hbig.trans hnorm).mono nhdsWithin_le_nhds

/-- Sum of two `HasHalfExp` functions. -/
theorem HasHalfExp.add {ρ φ R : ℝ} {f g : ℂ → ℂ} {af bf ag bg : ℝ}
    (hf : HasHalfExp ρ φ R f af bf) (hg : HasHalfExp ρ φ R g ag bg) :
    HasHalfExp ρ φ R (fun z ↦ f z + g z) (af + ag) (bf + bg) := by
  refine ⟨hf.diff.add hg.diff, ?_⟩
  have hEq : (fun z : ℂ ↦ (f z + g z) - ((af + ag : ℝ) : ℂ) -
        ((bf + bg : ℝ) : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) =
      (fun z ↦ (f z - (af : ℂ) - (bf : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) +
        (g z - (ag : ℂ) - (bg : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))) := by
    ext z; push_cast; ring
  rw [hEq]
  exact hf.exp.add hg.exp

/-- Difference of two `HasHalfExp` functions. -/
theorem HasHalfExp.sub {ρ φ R : ℝ} {f g : ℂ → ℂ} {af bf ag bg : ℝ}
    (hf : HasHalfExp ρ φ R f af bf) (hg : HasHalfExp ρ φ R g ag bg) :
    HasHalfExp ρ φ R (fun z ↦ f z - g z) (af - ag) (bf - bg) := by
  refine ⟨hf.diff.sub hg.diff, ?_⟩
  have hEq : (fun z : ℂ ↦ (f z - g z) - ((af - ag : ℝ) : ℂ) -
        ((bf - bg : ℝ) : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) =
      (fun z ↦ (f z - (af : ℂ) - (bf : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) -
        (g z - (ag : ℂ) - (bg : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))) := by
    ext z; push_cast; ring
  rw [hEq]
  exact hf.exp.sub hg.exp

/-- Real scalar multiple of a `HasHalfExp` function. -/
theorem HasHalfExp.const_mul {ρ φ R : ℝ} (c : ℝ) {f : ℂ → ℂ} {a b : ℝ}
    (hf : HasHalfExp ρ φ R f a b) :
    HasHalfExp ρ φ R (fun z ↦ (c : ℂ) * f z) (c * a) (c * b) := by
  refine ⟨hf.diff.const_mul (c : ℂ), ?_⟩
  have hEq : (fun z : ℂ ↦ (c : ℂ) * f z - ((c * a : ℝ) : ℂ) -
        ((c * b : ℝ) : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) =
      (fun z ↦ (c : ℂ) * (f z - (a : ℂ) - (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))) := by
    ext z; push_cast; ring
  rw [hEq]
  exact hf.exp.const_mul_left (c : ℂ)

private lemma HasHalfExp.sub_const_isBigO_half {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ0 : 0 ≤ φ)
    {f : ℂ → ℂ} {a b : ℝ} (hf : HasHalfExp ρ φ R f a b) :
    (fun z : ℂ ↦ f z - (a : ℂ))
      =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  have hEq : (fun z : ℂ ↦ f z - (a : ℂ)) =
      (fun z ↦ (f z - (a : ℂ) - (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) +
        (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)) := by
    ext z; ring
  rw [hEq]
  exact (hf.exp.trans (isBigO_norm_le_half hρ)).add
    ((isBigO_one_sub_div_half hφ0).const_mul_left (b : ℂ))

private lemma HasHalfExp.tendsto_at_rho {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ0 : 0 ≤ φ)
    {f : ℂ → ℂ} {a b : ℝ} (hf : HasHalfExp ρ φ R f a b) :
    Tendsto f (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 (a : ℂ)) := by
  have hlim : Tendsto (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) := by
    have h0 : ‖(1 : ℂ) - (ρ : ℂ) / (ρ : ℂ)‖ ^ (1 / 2 : ℝ) = 0 := by
      simp [div_self (ofReal_ne_zero.mpr hρ.ne')]
    rw [← h0]
    exact (((continuous_const.sub (continuous_id.div_const (ρ : ℂ))).norm).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub0 : Tendsto (fun z ↦ f z - (a : ℂ))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) :=
    (hf.sub_const_isBigO_half hρ hφ0).trans_tendsto hlim
  simpa using hsub0.add_const (a : ℂ)

/-- Product of two `HasHalfExp` functions. -/
theorem HasHalfExp.mul {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ0 : 0 ≤ φ)
    {f g : ℂ → ℂ} {af bf ag bg : ℝ}
    (hf : HasHalfExp ρ φ R f af bf) (hg : HasHalfExp ρ φ R g ag bg) :
    HasHalfExp ρ φ R (fun z ↦ f z * g z) (af * ag) (af * bg + bf * ag) := by
  refine ⟨hf.diff.mul hg.diff, ?_⟩
  let Δ := Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R
  let s : ℂ → ℂ := fun z ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)
  let ef : ℂ → ℂ := fun z ↦ f z - (af : ℂ) - (bf : ℂ) * s z
  let eg : ℂ → ℂ := fun z ↦ g z - (ag : ℂ) - (bg : ℂ) * s z
  have hEq : (fun z ↦ f z * g z - ((af * ag : ℝ) : ℂ) - ((af * bg + bf * ag : ℝ) : ℂ) * s z) =
      (fun z ↦ (af : ℂ) * eg z + (ag : ℂ) * ef z +
        (f z - (af : ℂ)) * (g z - (ag : ℂ))) := by
    ext z; simp only [ef, eg, s]; push_cast; ring
  rw [hEq]
  have hprod : (fun z ↦ (f z - (af : ℂ)) * (g z - (ag : ℂ))) =O[𝓝[Δ] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    have hmul := (hf.sub_const_isBigO_half hρ hφ0).mul (hg.sub_const_isBigO_half hρ hφ0)
    refine hmul.congr_right fun z ↦ ?_
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  exact ((hg.exp.const_mul_left (af : ℂ)).add (hf.exp.const_mul_left (ag : ℂ))).add hprod

/-- Reciprocal `1 / (c₀ - f z)` for a `HasHalfExp` function avoiding `c₀`. -/
theorem HasHalfExp.inv_sub {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ0 : 0 ≤ φ) (c₀ : ℝ)
    {f : ℂ → ℂ} {a b : ℝ} (hf : HasHalfExp ρ φ R f a b) (hac : a ≠ c₀)
    (hne : ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R, (c₀ : ℂ) - f z ≠ 0) :
    HasHalfExp ρ φ R (fun z ↦ ((c₀ : ℂ) - f z)⁻¹) (c₀ - a)⁻¹ (b / (c₀ - a) ^ 2) := by
  refine ⟨(differentiableOn_const _ |>.sub hf.diff).inv hne, ?_⟩
  let Δ := Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R
  let s : ℂ → ℂ := fun z ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)
  let denom : ℂ := ((c₀ - a : ℝ) : ℂ)
  have hca_ne : denom ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hac.symm)
  have hca_pos : 0 < ‖denom‖ := norm_pos_iff.mpr hca_ne
  have htend : Tendsto (fun z ↦ (c₀ : ℂ) - f z) (𝓝[Δ] (ρ : ℂ)) (𝓝 denom) := by
    simpa [denom] using (tendsto_const_nhds.sub (hf.tendsto_at_rho hρ hφ0))
  have hbd_inv : (fun z ↦ ((c₀ : ℂ) - f z)⁻¹) =O[𝓝[Δ] (ρ : ℂ)] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (2 / ‖denom‖) ?_
    have hball : ∀ᶠ z in 𝓝[Δ] (ρ : ℂ), dist ((c₀ : ℂ) - f z) denom < ‖denom‖ / 2 :=
      htend.eventually (Metric.ball_mem_nhds denom (half_pos hca_pos))
    filter_upwards [hball] with z hz
    rw [dist_eq_norm, norm_sub_rev] at hz
    have hlow : ‖denom‖ / 2 ≤ ‖(c₀ : ℂ) - f z‖ := by
      have htri := norm_sub_norm_le denom ((c₀ : ℂ) - f z)
      linarith
    rw [norm_one, mul_one, norm_inv]
    calc ‖(c₀ : ℂ) - f z‖⁻¹ ≤ (‖denom‖ / 2)⁻¹ := inv_anti₀ (half_pos hca_pos) hlow
      _ = 2 / ‖denom‖ := by rw [inv_div]
  have hEq : ∀ z ∈ Δ, ((c₀ : ℂ) - f z)⁻¹ - ((c₀ - a)⁻¹ : ℝ) -
        ((b / (c₀ - a) ^ 2 : ℝ) : ℂ) * s z =
      denom⁻¹ * (((c₀ : ℂ) - f z)⁻¹ * (f z - (a : ℂ) - (b : ℂ) * s z)) +
        ((b : ℂ) * denom⁻¹ ^ 2) * (((c₀ : ℂ) - f z)⁻¹ * (s z * (f z - (a : ℂ)))) := by
    intro z hz
    have h0 := hne z hz
    have hdenom : (c₀ : ℂ) - a ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hac.symm)
    simp only [s]; push_cast [denom]
    field_simp [h0, hdenom]
    ring
  have ht1 : (fun z ↦ denom⁻¹ * (((c₀ : ℂ) - f z)⁻¹ * (f z - (a : ℂ) - (b : ℂ) * s z)))
      =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    have h1 : (fun z ↦ ((c₀ : ℂ) - f z)⁻¹ * (f z - (a : ℂ) - (b : ℂ) * s z))
        =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
      simpa only [one_mul] using hbd_inv.mul hf.exp
    exact h1.const_mul_left denom⁻¹
  have hsf : (fun z ↦ s z * (f z - (a : ℂ))) =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    have h1 := (isBigO_one_sub_div_half hφ0).mul (hf.sub_const_isBigO_half hρ hφ0)
    refine h1.congr_right fun z ↦ ?_
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have ht2 : (fun z ↦ ((b : ℂ) * denom⁻¹ ^ 2) * (((c₀ : ℂ) - f z)⁻¹ * (s z * (f z - (a : ℂ)))))
      =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    have h1 : (fun z ↦ ((c₀ : ℂ) - f z)⁻¹ * (s z * (f z - (a : ℂ))))
        =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
      simpa only [one_mul] using hbd_inv.mul hsf
    exact h1.const_mul_left ((b : ℂ) * denom⁻¹ ^ 2)
  exact (ht1.add ht2).congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ (hEq z hz).symm)
    EventuallyEq.rfl

/-- Principal square root `(f z)^{1/2}` of a `HasHalfExp` function taking values in `slitPlane`
with positive limit `a > 0`. -/
theorem HasHalfExp.sqrt {ρ φ R : ℝ} (hρ : 0 < ρ) (hφ0 : 0 ≤ φ)
    {f : ℂ → ℂ} {a b : ℝ} (hf : HasHalfExp ρ φ R f a b) (ha : 0 < a)
    (hslit : ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R,
      f z ∈ Complex.slitPlane) :
    HasHalfExp ρ φ R (fun z ↦ (f z) ^ (1 / 2 : ℂ)) (Real.sqrt a) (b / (2 * Real.sqrt a)) := by
  refine ⟨hf.diff.cpow_const fun z hz ↦ hslit z hz, ?_⟩
  let Δ := Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R
  let s : ℂ → ℂ := fun z ↦ (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)
  let g : ℂ → ℂ := fun z ↦ (f z) ^ (1 / 2 : ℂ)
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hdenom_re : ∀ z ∈ Δ, Real.sqrt a < (g z + (Real.sqrt a : ℂ)).re := fun z hz ↦ by
    have hre := re_cpow_half_pos_of_mem_slitPlane (hslit z hz)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hbd_inv : (fun z ↦ (g z + (Real.sqrt a : ℂ))⁻¹) =O[𝓝[Δ] (ρ : ℂ)] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (Real.sqrt a)⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hle : Real.sqrt a ≤ ‖g z + (Real.sqrt a : ℂ)‖ :=
      (hdenom_re z hz).le.trans (Complex.re_le_norm _)
    rw [norm_one, mul_one, norm_inv]
    exact inv_anti₀ hsa_pos hle
  have hsub_half : (fun z ↦ g z - (Real.sqrt a : ℂ)) =O[𝓝[Δ] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
    have h1 := hbd_inv.mul (hf.sub_const_isBigO_half hρ hφ0)
    refine h1.congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ ?_) (by simp)
    have hsq : g z ^ 2 = f z := by
      have hcp := Complex.cpow_nat_mul (f z) 2 (1 / 2 : ℂ)
      simpa [g, mul_comm, sq] using hcp.symm
    have hsa_sq : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by
      exact_mod_cast Real.sq_sqrt ha.le
    have hden_ne : g z + (Real.sqrt a : ℂ) ≠ 0 := fun h0 ↦ by
      have := hdenom_re z hz; rw [h0, Complex.zero_re] at this; linarith
    dsimp only
    rw [← hsq, ← hsa_sq]
    field_simp [hden_ne]
    ring
  have hEq : ∀ z ∈ Δ, g z - (Real.sqrt a : ℂ) -
        ((b / (2 * Real.sqrt a) : ℝ) : ℂ) * s z =
      (g z + (Real.sqrt a : ℂ))⁻¹ * (f z - (a : ℂ) - (b : ℂ) * s z) -
        ((b / (2 * Real.sqrt a) : ℝ) : ℂ) *
          ((g z + (Real.sqrt a : ℂ))⁻¹ * (s z * (g z - (Real.sqrt a : ℂ)))) := by
    intro z hz
    have hsq : g z ^ 2 = f z := by
      have hcp := Complex.cpow_nat_mul (f z) 2 (1 / 2 : ℂ)
      simpa [g, mul_comm, sq] using hcp.symm
    have hsa_sq : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast Real.sq_sqrt ha.le
    have hden_ne : g z + (Real.sqrt a : ℂ) ≠ 0 := fun h0 ↦ by
      have := hdenom_re z hz; rw [h0, Complex.zero_re] at this; linarith
    push_cast
    field_simp [hden_ne, hsa_pos.ne']
    rw [← hsq, ← hsa_sq]
    ring
  have ht1 : (fun z ↦ (g z + (Real.sqrt a : ℂ))⁻¹ * (f z - (a : ℂ) - (b : ℂ) * s z))
      =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    simpa only [one_mul] using hbd_inv.mul hf.exp
  have hsg : (fun z ↦ s z * (g z - (Real.sqrt a : ℂ))) =O[𝓝[Δ] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    have h1 := (isBigO_one_sub_div_half hφ0).mul hsub_half
    refine h1.congr_right fun z ↦ ?_
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have ht2 : (fun z ↦ ((b / (2 * Real.sqrt a) : ℝ) : ℂ) *
        ((g z + (Real.sqrt a : ℂ))⁻¹ * (s z * (g z - (Real.sqrt a : ℂ)))))
      =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
    have h1 : (fun z ↦ (g z + (Real.sqrt a : ℂ))⁻¹ * (s z * (g z - (Real.sqrt a : ℂ))))
        =O[𝓝[Δ] (ρ : ℂ)] (fun z ↦ ‖1 - z / (ρ : ℂ)‖) := by
      simpa only [one_mul] using hbd_inv.mul hsg
    exact h1.const_mul_left _
  exact (ht1.sub ht2).congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ (hEq z hz).symm)
    EventuallyEq.rfl

/-- `Real.Gamma (-1/2) = -2 * √Real.pi`. -/
theorem gamma_neg_one_half : Real.Gamma (-(1 / 2 : ℝ)) = -(2 * √Real.pi) := by
  have hrec := Real.Gamma_add_one (show -(1 / 2 : ℝ) ≠ 0 by norm_num)
  have h12 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h12, Real.Gamma_one_half_eq] at hrec
  linarith

/-- Flajolet–Odlyzko `Δ`-domain asymptotic transfer for `HasHalfExp` with `b ≠ 0`. -/
theorem HasHalfExp.isEquivalent_coeff {φ R ρ a₀ b : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2)
    (hR : 1 < R) (hρ : 0 < ρ) (hb : b ≠ 0) {f : ℂ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (f z))
    (hf : HasHalfExp ρ φ R f a₀ b) :
    c ~[atTop] (fun n : ℕ ↦ (-b / (2 * √Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := by
  have hα : ∀ k : ℕ, (-(1 / 2 : ℝ)) ≠ -(k : ℝ) := fun k hk ↦ by
    rcases k with _ | k
    · norm_num at hk
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
  have ho : (fun z : ℂ ↦ f z - (a₀ : ℂ) -
        (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (-((-(1 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-(-(1 / 2 : ℝ)))) := by
    have hnorm : (fun z : ℂ ↦ f z - (a₀ : ℂ) - (b : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
        =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
        (fun z ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) :=
      hf.exp.trans_isLittleO (isLittleO_norm_lt_half hρ)
    simpa [Complex.ofReal_neg, neg_neg] using hnorm
  have heq := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real hφ0 hφπ hR hb hρ hα
    hc hf.diff ho
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  rw [gamma_neg_one_half]
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

/-- Big-O transfer for `HasHalfExp` (gives `O(n^{-3/2} ρ^{-n})` even when `b = 0`). -/
theorem HasHalfExp.isBigO_coeff {φ R ρ a₀ b : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2)
    (hR : 1 < R) (hρ : 0 < ρ) {f : ℂ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (f z))
    (hf : HasHalfExp ρ φ R f a₀ b) :
    c =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := by
  let E : ℂ → ℂ := fun z ↦ f z - (a₀ : ℂ)
  have hE_diff : DifferentiableOn ℂ E (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R) :=
    hf.diff.sub (differentiableOn_const _)
  have hE_O : E =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-(-(1 / 2 : ℝ)))) := by
    simpa [E, neg_neg] using hf.sub_const_isBigO_half hρ hφ0.le
  have hbig := Combinatorics.Analytic.isBigO_iteratedDeriv_div_factorial_of_deltaDomain hφ0 hφπ hR
    (Complex.ofReal_ne_zero.mpr hρ.ne') hE_diff (-(1 / 2 : ℝ)) hE_O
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
        rw [norm_mul, norm_pow]
        simp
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
      have hf_an : AnalyticAt ℂ f 0 := hfps.analyticAt
      have hc_an : AnalyticAt ℂ (fun _ : ℂ ↦ (a₀ : ℂ)) 0 := analyticAt_const
      rw [hcon, iteratedDeriv_sub (hf_an.contDiffAt) (hc_an.contDiffAt),
        iteratedDeriv_const]
      simp [Nat.ne_of_gt hn]
    rw [hE_deriv, ← h1, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  have hbig' : (fun n : ℕ ↦ (c n : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := by
    refine hbig.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hE_eq n hn).symm)
      (Eventually.of_forall fun n ↦ ?_)
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  rw [Asymptotics.isBigO_iff] at hbig' ⊢
  obtain ⟨K, hK⟩ := hbig'
  refine ⟨K, ?_⟩
  filter_upwards [hK] with n hn
  simpa only [Complex.norm_real] using hn

end Papers.arxiv_1509_06139
