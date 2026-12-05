module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Quasihyperbolic Metric Properties, Solid Curves, and Short Curves

Fundamental metric, topological, and variational properties of the quasihyperbolic metric $k_G$,
coarse quasihyperbolic length $\ell_{k_G}(\gamma, h)$, $(\nu, h)$-solid curves, and
$\varepsilon$-short curves in proper domains of quasiconvex metric spaces, formalizing Section 2.1
(`main.tex:486-604`) of Y. Li, M. Huang, X. Wang, and Q. Zhou, *On the subinvariance of uniform
domains in metric spaces* (`arXiv:1501.07375`).

## Main declarations

- **Quasiconvexity & frontier geometry**: `ball_subset_of_isQuasiconvexSpace`,
  `frontierDist_le_mul_of_subset`, `exists_mem_domain_dist_eq`.
- **Quasihyperbolic lower bounds & finiteness**: `qhLength_ne_top`,
  `log_one_add_length_div_le_qhLength`, `log_one_add_dist_div_le_qhEDist`,
  `log_one_add_dist_div_le_qhDist`, `dist_le_exp_qhDist_sub_one_mul_min`,
  `dist_le_exp_qhDist_sub_one_mul`, `abs_log_frontierDist_sub_le_qhDist`,
  `qhEDist_ne_top_of_isQuasiconvexSpace`.
- **Metric axioms, Lemma `\label{ll-11}` & continuity**: `qhDist_triangle`, `qhDist_pos_of_ne`,
  `qhDist_eq_zero_iff`, `qhDist_le_of_dist_le`, `ll_11_le`, `ll_11_lt`, `continuous_qhDist_subtype`,
  `continuousOn_qhDist_right`, `continuousOn_qhDist_left`.
- **Short curves, coarse length & quasiconvexity of $(G, k_G)$**: `qhLength_affineSubcurve_add`,
  `qhDist_le_qhLength_subcurve`, `IsShortCurve.subcurve`, `coarseQhLength_zero_le_qhLength`,
  `coarseQhLength_le_qhLength`, `coarseQhLength_symm`, `IsSolidCurve.symm`,
  `IsSolidCurve.subcurve`, `exists_qhLength_lt`.
- **Quantitative diameter & arc-length bounds**: `mon_4`, `ll_14`.

## Source correspondence

Read against `main.tex`:

- Logarithmic lower bounds & metric axioms (`main.tex:506-514`):
  `log_one_add_length_div_le_qhLength`, `log_one_add_dist_div_le_qhEDist`,
  `log_one_add_dist_div_le_qhDist`, `dist_le_exp_qhDist_sub_one_mul_min`,
  `dist_le_exp_qhDist_sub_one_mul`, `abs_log_frontierDist_sub_le_qhDist`,
  `qhEDist_ne_top_of_isQuasiconvexSpace`, `qhDist_triangle`, `qhDist_pos_of_ne`,
  `qhDist_eq_zero_iff`.
- `\label{ll-11}`, `\label{vvm-2}` (`main.tex:527-529`): `qhDist_le_of_dist_le`, `ll_11_le`,
  `ll_11_lt`, `continuous_qhDist_subtype`, `continuousOn_qhDist_right`, `continuousOn_qhDist_left`.
- `\label{def1.4}`, `\label{def1.5}` (`main.tex:533-556`, `1479`): `qhLength_affineSubcurve_add`,
  `qhDist_le_qhLength_subcurve`, `IsShortCurve.subcurve`, `coarseQhLength_zero_le_qhLength`,
  `coarseQhLength_le_qhLength`, `coarseQhLength_symm`, `IsSolidCurve.symm`,
  `IsSolidCurve.subcurve`, `exists_qhLength_lt`.
- `\label{ll-14}`, `\label{dw-1}` (`main.tex:569-589`): `ll_14`.
- `\label{mon-4}` (`main.tex:591-603`): `mon_4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### Elementary Real Inequalities -/

section RealHelpers
private lemma div_one_add_le_log {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
  rw [Real.log_inv] at hlog
  have hsub : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
  linarith
private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 6 : ℝ)) ≠ 0)]
  have h6 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 6 ≠ 0)
  rw [← Real.exp_nat_mul, show (6 : ℕ) * -(1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h6
  exact ((lt_inv_comm₀ (by positivity) (Real.exp_pos 1)).mp h6).trans (by norm_num)
private lemma exp_sub_one_lt_two_mul {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Real.exp s - 1 < 2 * s := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hs1) hs0.le (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  linarith [mul_lt_mul_of_pos_right (by linarith [exp_one_lt_three] : Real.exp 1 - 1 < 2) hs0]
private lemma exp_mul_sub_one_le (ν : ℝ) {c s : ℝ} (hc : 1 ≤ c) (hs0 : 0 ≤ s)
    (hs1 : 3 * c * s ≤ 1) :
    Real.exp (6 * c * ν * s) - 1 ≤ 3 * c * (Real.exp (2 * ν) - 1) * s := by
  set α := 3 * c * s
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (2 * ν))
    (sub_nonneg.mpr hs1) (by positivity : 0 ≤ α) (sub_add_cancel 1 α)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hconv
  have harg : α * (2 * ν) = 6 * c * ν * s := by dsimp [α]; ring
  have hrhs : 1 - α + α * Real.exp (2 * ν) - 1 = 3 * c * (Real.exp (2 * ν) - 1) * s := by
    dsimp [α]; ring
  rw [harg] at hconv; linarith
private lemma lintegral_ofReal_inv_add_Icc {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫⁻ s in Icc 0 L, ENNReal.ofReal (a + s)⁻¹ = ENNReal.ofReal (Real.log (1 + L / a)) := by
  let f : ℝ → ℝ := fun s ↦ (a + s)⁻¹
  have hf_cont : ContinuousOn f (Icc 0 L) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by change a + s ≠ 0; linarith [hs.1]
  have hf_nn : 0 ≤ᵐ[volume.restrict (Icc 0 L)] f :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ inv_nonneg.mpr (by linarith [hs.1])
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_cont.integrableOn_compact isCompact_Icc) hf_nn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  have hderiv : ∀ s ∈ uIcc 0 L, HasDerivAt (fun t ↦ Real.log (a + t)) (f s) s := by
    rw [uIcc_of_le hL]; intro s hs
    simpa only [f, one_div] using
      ((hasDerivAt_id' s).const_add a).log (by linarith [hs.1] : 0 < a + s).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (uIcc_of_le hL ▸ hf_cont).intervalIntegrable, add_zero, ← Real.log_div (by linarith) ha.ne']
  congr 2; field_simp
end RealHelpers

/-! ### 1. Quasiconvexity and Frontier Geometry -/

section QuasiconvexFrontierGeometry
variable {X : Type*} [PseudoMetricSpace X]
private lemma dist_start_le_toReal_eVariationOn {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveIn Set.univ γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) ≤ (eVariationOn γ (Icc 0 1)).toReal := by
  have hed : edist (γ 0) (γ t) ≤ eVariationOn γ (Icc 0 1) :=
    (hγ.subcurve ⟨le_rfl, zero_le_one⟩ ht).isCurveJoining.edist_le.trans <| by
      rw [eVariationOn_affineSubcurve_eq]
      exact eVariationOn.mono γ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)
  rw [hγ.isCurveJoining.source, edist_dist] at hed
  exact (ENNReal.ofReal_le_iff_le_toReal hγ.boundedVariationOn).mp hed
private lemma exists_mem_frontier_of_notMem_open {U : Set X} (hU : IsOpen U) {γ : ℝ → X} {x y : X}
    (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = x) (h1 : γ 1 = y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ b ∈ Icc (0 : ℝ) 1, γ b ∈ frontier U := by
  obtain ⟨_, _, b, hb, hsub⟩ := curveFamilyMinorized_connectingCurves_exit hU
    (singleton_subset_iff.mpr hx) (disjoint_singleton_left.mpr hy) γ
    (mem_connectingCurves_iff.mpr ⟨hγ, h0, h1, fun _ _ ↦ mem_univ _⟩)
  rw [mem_connectingCurves_iff] at hsub
  exact ⟨b, hb, by simpa only [affineSubcurve_apply, AffineMap.lineMap_apply_one] using hsub.2.2.1⟩
/-- In a `c`-quasiconvex space, for any proper domain `G` and `x ∈ G`, the open ball
`ball x (frontierDist G x / c)` is contained in `G`. -/
theorem ball_subset_of_isQuasiconvexSpace {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {x : X} (hx : x ∈ G) : ball x (frontierDist G x / c) ⊆ G := by
  rw [isQuasiconvexSpace_iff, isQuasiconvexSet_iff] at hq
  have hc_pos : 0 < c := zero_lt_one.trans_le hq.1
  intro y hy; rw [mem_ball, dist_comm] at hy
  have hcd : c * dist x y < frontierDist G x := by rwa [lt_div_iff₀ hc_pos, mul_comm] at hy
  obtain ⟨γ, hγ, hlen⟩ := hq.2 x trivial y trivial
  by_contra hyG
  obtain ⟨b, hb, hfr⟩ := exists_mem_frontier_of_notMem_open hG.isOpen
    hγ.isCurveJoining.continuousOn hγ.isCurveJoining.source hγ.isCurveJoining.target hx hyG
  have h1 : frontierDist G x ≤ dist x (γ b) := frontierDist_le_dist_of_mem_frontier hfr
  linarith [(dist_start_le_toReal_eVariationOn hγ hb).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hlen)]
/-- In a `c`-quasiconvex space, if `D ⊆ G` is a subdomain of a proper domain `G` and `x ∈ D`,
then `frontierDist D x ≤ c * frontierDist G x`. -/
theorem frontierDist_le_mul_of_subset {c : ℝ} (hq : IsQuasiconvexSpace X c) {G D : Set X}
    (hG : IsProperDomain G) (hD : IsDomain D) (hDG : D ⊆ G) {x : X} (hx : x ∈ D) :
    frontierDist D x ≤ c * frontierDist G x := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  rw [isQuasiconvexSpace_iff, isQuasiconvexSet_iff] at hq
  have hc_pos : 0 < c := zero_lt_one.trans_le hq.1
  rw [mul_comm, ← div_le_iff₀ hc_pos, frontierDist_def G, le_infDist hG.frontier_nonempty]
  intro p hp
  have hpD : p ∉ D := fun h ↦ by rw [frontier, hG.isOpen.interior_eq] at hp; exact hp.2 (hDG h)
  obtain ⟨γ, hγ, hlen⟩ := hq.2 x trivial p trivial
  obtain ⟨b, hb, hfr⟩ := exists_mem_frontier_of_notMem_open hD.isOpen
    hγ.isCurveJoining.continuousOn hγ.isCurveJoining.source hγ.isCurveJoining.target hx hpD
  have hle : frontierDist D x ≤ c * dist x p := (frontierDist_le_dist_of_mem_frontier hfr).trans <|
    (dist_start_le_toReal_eVariationOn hγ hb).trans <|
      ENNReal.toReal_le_of_le_ofReal (by positivity) hlen
  rwa [div_le_iff₀ hc_pos, mul_comm]
/-- In a `c`-quasiconvex space, for any proper domain `D`, `x ∈ D`, and `0 < α < 1`, there exists
`z ∈ D` at distance `dist x z = α * frontierDist D x`. -/
theorem exists_mem_domain_dist_eq {c α : ℝ} (hq : IsQuasiconvexSpace X c) {D : Set X}
    (hD : IsProperDomain D) {x : X} (hx : x ∈ D) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ z ∈ D, dist x z = α * frontierDist D x := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hδ : 0 < frontierDist D x := frontierDist_pos_of_isProperDomain hD hx
  obtain ⟨p, hp⟩ := hD.frontier_nonempty
  have hpD : p ∉ D := by rw [frontier, hD.isOpen.interior_eq] at hp; exact hp.2
  rw [isQuasiconvexSpace_iff, isQuasiconvexSet_iff] at hq
  obtain ⟨γ, hγ, -⟩ := hq.2 x trivial p trivial
  obtain ⟨a, _, b, _, hsub⟩ := curveFamilyMinorized_connectingCurves_exit hD.isOpen
    (singleton_subset_iff.mpr hx) (disjoint_singleton_left.mpr hpD) γ
    (mem_connectingCurves_iff.mpr
      ⟨hγ.isCurveJoining.continuousOn, hγ.isCurveJoining.source, hγ.isCurveJoining.target,
        fun _ _ ↦ mem_univ _⟩)
  set η := affineSubcurve γ a b
  obtain ⟨hη_cont, hη0, hη1, hη_int⟩ := mem_connectingCurves_iff.mp hsub
  rw [mem_singleton_iff] at hη0
  have hdist1 : frontierDist D x ≤ dist x (η 1) := frontierDist_le_dist_of_mem_frontier hη1
  let g : ℝ → ℝ := fun t ↦ dist x (η t)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hη_cont
  have htarget : α * frontierDist D x ∈ Icc (g 0) (g 1) := by
    simp only [g, hη0, dist_self]
    exact ⟨by positivity, (mul_lt_of_lt_one_left hδ hα1).le.trans hdist1⟩
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont htarget
  have ht0 : t ≠ 0 := by rintro rfl; simp only [g, hη0, dist_self] at hgt; linarith [mul_pos hα0 hδ]
  have ht1 : t ≠ 1 := by rintro rfl; simp only [g] at hgt; linarith [mul_lt_of_lt_one_left hδ hα1]
  exact ⟨η t, (hη_int t ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩).1, hgt⟩
end QuasiconvexFrontierGeometry

/-! ### 2. Quasihyperbolic Lower Bounds and Metric Properties -/

section QuasihyperbolicLowerBounds
variable {X : Type*} [MetricSpace X]
private lemma naturalParameterization_mem_of_mapsTo {G : Set X} {γ : ℝ → X}
    (hrect : IsRectifiableCurve γ) (hmaps : MapsTo γ (Icc 0 1) G) {s : ℝ}
    (hs : s ∈ Icc 0 (eVariationOn γ (Icc 0 1)).toReal) :
    naturalParameterization γ (Icc 0 1) 0 s ∈ G := by
  obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 := by
    rwa [hrect.image_variationOnFromTo_Icc]
  exact hrect.naturalParameterization_variationOnFromTo ht ▸ hmaps ht
private lemma dist_naturalParameterization_start_le {γ : ℝ → X} (hrect : IsRectifiableCurve γ)
    {s : ℝ} (hs : s ∈ Icc 0 (eVariationOn γ (Icc 0 1)).toReal) :
    dist (naturalParameterization γ (Icc 0 1) 0 s) (γ 0) ≤ s := by
  have h0 : naturalParameterization γ (Icc 0 1) 0 0 = γ 0 := by
    have hv := hrect.naturalParameterization_variationOnFromTo (t := 0) ⟨le_rfl, zero_le_one⟩
    rwa [variationOnFromTo.self] at hv
  have hlip := hrect.lipschitzOnWith_naturalParameterization.dist_le_mul s hs 0
    ⟨le_rfl, ENNReal.toReal_nonneg⟩
  simpa only [h0, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] using hlip
/-- Every rectifiable curve inside a proper domain `G` of a connected metric space has finite
quasihyperbolic length `qhLength G γ ≠ ⊤`. -/
theorem qhLength_ne_top [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G) {γ : ℝ → X}
    {x y : X} (hγ : IsRectifiableCurveIn G γ x y) : qhLength G γ ≠ ⊤ := by
  have hrect := hγ.toIsRectifiableCurve
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hz₀_min⟩ :=
    (isCompact_Icc.image_of_continuousOn hrect.1).exists_isMinOn
      ⟨γ 0, mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩⟩ (continuous_frontierDist G).continuousOn
  have hδ₀ : 0 < frontierDist G (γ t₀) := frontierDist_pos_of_isProperDomain hG (hγ.mapsTo ht₀)
  refine ne_top_of_le_ne_top (by simp [Real.volume_Icc, ENNReal.mul_eq_top]) (b := ∫⁻ _ in
    Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal, ENNReal.ofReal (frontierDist G (γ t₀))⁻¹) ?_
  rw [qhLength_def, hrect.curveELIntegral_eq]
  refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
  obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 := by
    rwa [hrect.image_variationOnFromTo_Icc]
  rw [hrect.naturalParameterization_variationOnFromTo ht, qhDensity_def]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ₀ (hz₀_min (mem_image_of_mem γ ht)))
private lemma log_one_add_length_div_left_le_qhLength [ConnectedSpace X] {G : Set X}
    (hG : IsProperDomain G) {γ : ℝ → X} {x y : X} (hγ : IsRectifiableCurveIn G γ x y) :
    ENNReal.ofReal (Real.log (1 + (eVariationOn γ (Icc 0 1)).toReal / frontierDist G x)) ≤
      qhLength G γ := by
  have hrect := hγ.toIsRectifiableCurve
  have hx : x ∈ G := hγ.isCurveJoining.source ▸ hγ.mapsTo ⟨le_rfl, zero_le_one⟩
  have hδx : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  rw [← lintegral_ofReal_inv_add_Icc hδx ENNReal.toReal_nonneg, qhLength_def,
    hrect.curveELIntegral_eq]
  refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
  have hδs := frontierDist_pos_of_isProperDomain hG
    (naturalParameterization_mem_of_mapsTo hrect hγ.mapsTo hs)
  have hdist : dist (naturalParameterization γ (Icc 0 1) 0 s) x ≤ s := by
    simpa only [hγ.isCurveJoining.source] using dist_naturalParameterization_start_le hrect hs
  have hsub := (le_abs_self _).trans
    (abs_frontierDist_sub_le G (naturalParameterization γ (Icc 0 1) 0 s) x)
  rw [qhDensity_def]; exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδs (by linarith))
/-- Logarithmic arc-length lower bound on quasihyperbolic length: along any rectifiable curve `γ`
joining `x` to `y` in a proper domain `G`,
`log (1 + ℓ(γ) / min (δ_G(x), δ_G(y))) ≤ ℓ_{k_G}(γ)`. -/
theorem log_one_add_length_div_le_qhLength [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {γ : ℝ → X} {x y : X} (hγ : IsRectifiableCurveIn G γ x y) :
    ENNReal.ofReal (Real.log (1 + (eVariationOn γ (Icc 0 1)).toReal /
        min (frontierDist G x) (frontierDist G y))) ≤ qhLength G γ := by
  rcases le_total (frontierDist G x) (frontierDist G y) with hxy | hyx
  · rw [min_eq_left hxy]; exact log_one_add_length_div_left_le_qhLength hG hγ
  · rw [min_eq_right hyx, ← qhLength_symm G γ]
    have hvar : eVariationOn (affineSubcurve γ 1 0) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
      rw [eVariationOn_affineSubcurve_eq, uIcc_comm, uIcc_of_le zero_le_one]
    exact hvar ▸ log_one_add_length_div_left_le_qhLength hG hγ.symm
/-- Distance-ratio lower bound on extended quasihyperbolic distance `qhEDist`. -/
theorem log_one_add_dist_div_le_qhEDist [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    (x y : X) :
    ENNReal.ofReal (Real.log (1 + dist x y / min (frontierDist G x) (frontierDist G y))) ≤
      qhEDist G x y := by
  rw [qhEDist_def]; refine le_iInf₂ fun γ hγ ↦ ?_
  have hx : x ∈ G := hγ.isCurveJoining.source ▸ hγ.mapsTo ⟨le_rfl, zero_le_one⟩
  have hy : y ∈ G := hγ.isCurveJoining.target ▸ hγ.mapsTo ⟨zero_le_one, le_rfl⟩
  have hmin : 0 < min (frontierDist G x) (frontierDist G y) :=
    lt_min (frontierDist_pos_of_isProperDomain hG hx) (frontierDist_pos_of_isProperDomain hG hy)
  have hdist : dist x y ≤ (eVariationOn γ (Icc 0 1)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hγ.boundedVariationOn).mp
      (edist_dist x y ▸ hγ.isCurveJoining.edist_le)
  exact (ENNReal.ofReal_le_ofReal (Real.log_le_log
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg hmin.le))
    (add_le_add_right (div_le_div_of_nonneg_right hdist hmin.le) 1))).trans
    (log_one_add_length_div_le_qhLength hG hγ)
private lemma mem_of_qhEDist_ne_top {G : Set X} {x y : X} (hfin : qhEDist G x y ≠ ⊤) :
    x ∈ G ∧ y ∈ G := by
  rw [qhEDist_def] at hfin
  have hex : ∃ γ, IsRectifiableCurveIn G γ x y := by
    by_contra! hnot
    exact hfin (iInf_eq_top.mpr fun γ ↦ iInf_eq_top.mpr fun hγ ↦ (hnot γ hγ).elim)
  obtain ⟨γ, hγ⟩ := hex
  exact ⟨hγ.isCurveJoining.source ▸ hγ.mapsTo ⟨le_rfl, zero_le_one⟩,
    hγ.isCurveJoining.target ▸ hγ.mapsTo ⟨zero_le_one, le_rfl⟩⟩
/-- Distance-ratio lower bound on real quasihyperbolic distance `qhDist` whenever
`qhEDist G x y ≠ ⊤`. -/
theorem log_one_add_dist_div_le_qhDist [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hfin : qhEDist G x y ≠ ⊤) :
    Real.log (1 + dist x y / min (frontierDist G x) (frontierDist G y)) ≤ qhDist G x y := by
  rw [qhDist_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (log_one_add_dist_div_le_qhEDist hG x y)
/-- Exponential upper bound on `dist x y` in terms of `qhDist G x y` and
`min (frontierDist G x) (frontierDist G y)` whenever `qhEDist G x y ≠ ⊤`. -/
theorem dist_le_exp_qhDist_sub_one_mul_min [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hfin : qhEDist G x y ≠ ⊤) :
    dist x y ≤ (Real.exp (qhDist G x y) - 1) * min (frontierDist G x) (frontierDist G y) := by
  obtain ⟨hx, hy⟩ := mem_of_qhEDist_ne_top hfin
  have hmin : 0 < min (frontierDist G x) (frontierDist G y) :=
    lt_min (frontierDist_pos_of_isProperDomain hG hx) (frontierDist_pos_of_isProperDomain hG hy)
  have hexp := (Real.log_le_iff_le_exp
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg hmin.le))).mp
    (log_one_add_dist_div_le_qhDist hG hfin)
  exact (div_le_iff₀ hmin).mp (by linarith)
/-- Exponential upper bound `dist x y ≤ (exp (qhDist G x y) - 1) * frontierDist G x` whenever
`qhEDist G x y ≠ ⊤`. -/
theorem dist_le_exp_qhDist_sub_one_mul [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hfin : qhEDist G x y ≠ ⊤) :
    dist x y ≤ (Real.exp (qhDist G x y) - 1) * frontierDist G x :=
  (dist_le_exp_qhDist_sub_one_mul_min hG hfin).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (sub_nonneg.mpr (Real.one_le_exp (qhDist_nonneg G x y))))
/-- Logarithmic frontier-distance oscillation bound
`|log (frontierDist G x) - log (frontierDist G y)| ≤ qhDist G x y` whenever
`qhEDist G x y ≠ ⊤`. -/
theorem abs_log_frontierDist_sub_le_qhDist [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hfin : qhEDist G x y ≠ ⊤) :
    |Real.log (frontierDist G x) - Real.log (frontierDist G y)| ≤ qhDist G x y := by
  obtain ⟨hx, hy⟩ := mem_of_qhEDist_ne_top hfin
  exact (abs_log_sub_le_weightDistRatio (frontierDist_pos_of_isProperDomain hG hx)
    (frontierDist_pos_of_isProperDomain hG hy) (abs_frontierDist_sub_le G x y)).trans
    (log_one_add_dist_div_le_qhDist hG hfin)
end QuasihyperbolicLowerBounds

/-! ### 3. Local Upper Bound, Finiteness, Metric Axioms, Lemma A (`ll-11`), and Continuity -/

section QuasihyperbolicMetricProperties
variable {X : Type*} [MetricSpace X]
private lemma qhEDist_le_of_dist_le {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {x y : X} (hx : x ∈ G)
    (hdist : dist x y ≤ frontierDist G x / (3 * c)) :
    qhEDist G x y ≤ ENNReal.ofReal ((3 * c / 2) * (dist x y / frontierDist G x)) := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hδ : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  rw [isQuasiconvexSpace_iff, isQuasiconvexSet_iff] at hq
  have hc_pos : 0 < c := zero_lt_one.trans_le hq.1
  have hcd_le : c * dist x y ≤ frontierDist G x / 3 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 3 * c)).mp hdist]
  obtain ⟨γ, hγ, hlen⟩ := hq.2 x trivial y trivial
  set L := (eVariationOn γ (Icc 0 1)).toReal
  have hL_le : L ≤ c * dist x y := ENNReal.toReal_le_of_le_ofReal (by positivity) hlen
  have hmaps : MapsTo γ (Icc 0 1) G := fun t ht ↦ by
    by_contra htG
    have hsub := hγ.subcurve ⟨le_rfl, zero_le_one⟩ ht
    obtain ⟨b, hb, hfr⟩ := exists_mem_frontier_of_notMem_open hG.isOpen
      hsub.isCurveJoining.continuousOn (hsub.isCurveJoining.source.trans hγ.isCurveJoining.source)
      hsub.isCurveJoining.target hx htG
    have hb01 := (convex_Icc (0 : ℝ) 1).lineMap_mem ⟨le_rfl, zero_le_one⟩ ht hb
    have h1 : frontierDist G x ≤ dist x (γ (AffineMap.lineMap 0 t b)) :=
      frontierDist_le_dist_of_mem_frontier hfr
    linarith [dist_start_le_toReal_eVariationOn hγ hb01]
  have hγG : IsRectifiableCurveIn G γ x y := ⟨hγ.isCurveJoining, hγ.boundedVariationOn, hmaps⟩
  have hrect := hγG.toIsRectifiableCurve
  refine (qhEDist_le_qhLength hγG).trans ?_
  rw [qhLength_def, hrect.curveELIntegral_eq]
  refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal ((2 / 3) * frontierDist G x)⁻¹)
    measurableSet_Icc fun s hs ↦ ?_).trans ?_
  · have h0 : dist (naturalParameterization γ (Icc 0 1) 0 s) x ≤ s := by
      simpa only [hγ.isCurveJoining.source] using dist_naturalParameterization_start_le hrect hs
    have hsub := (le_abs_self _).trans
      (abs_frontierDist_sub_le G x (naturalParameterization γ (Icc 0 1) 0 s))
    rw [dist_comm] at hsub; rw [qhDensity_def]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity : 0 < (2 / 3) * frontierDist G x)
      (by linarith [hs.2]))
  · rw [setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hL_le (inv_nonneg.mpr (by positivity))).trans_eq (by field_simp))
/-- Local upper bound on `qhDist`: in a `c`-quasiconvex space, if `x ∈ G` and
`dist x y ≤ frontierDist G x / (3 * c)`, then
`qhDist G x y ≤ (3 * c / 2) * (dist x y / frontierDist G x)`. -/
theorem qhDist_le_of_dist_le {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {x y : X} (hx : x ∈ G)
    (hdist : dist x y ≤ frontierDist G x / (3 * c)) :
    qhDist G x y ≤ (3 * c / 2) * (dist x y / frontierDist G x) := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hδ : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1; rw [qhDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (qhEDist_le_of_dist_le hq hG hx hdist)
/-- In a `c`-quasiconvex metric space, every pair of points `x, y` in a proper domain `G` lies at
finite quasihyperbolic distance `qhEDist G x y ≠ ⊤`. -/
theorem qhEDist_ne_top_of_isQuasiconvexSpace {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {x y : X} (hx : x ∈ G) (hy : y ∈ G) : qhEDist G x y ≠ ⊤ := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  have : ConnectedSpace G := isConnected_iff_connectedSpace.mp hG.isConnected
  have hloc : ∀ z : G, ∃ r > 0, ∀ w : G, dist w.1 z.1 < r → qhEDist G z.1 w.1 ≠ ⊤ := fun z ↦ by
    have hδz : 0 < frontierDist G z.1 := frontierDist_pos_of_isProperDomain hG z.2
    refine ⟨frontierDist G z.1 / (3 * c), by positivity, fun w hw ↦ ?_⟩
    rw [dist_comm] at hw
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (qhEDist_le_of_dist_le hq hG z.2 hw.le)
  let V : Set G := {z : G | qhEDist G x z.1 ≠ ⊤}
  have hopen : IsOpen V := Metric.isOpen_iff.mpr fun z hz ↦ by
    obtain ⟨r, hr, hball⟩ := hloc z
    exact ⟨r, hr, fun w hw ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hz, hball w hw⟩)
      (qhEDist_triangle G x z.1 w.1)⟩
  have hopen_compl : IsOpen Vᶜ := Metric.isOpen_iff.mpr fun z hz ↦ by
    obtain ⟨r, hr, hball⟩ := hloc z
    exact ⟨r, hr, fun w hw hwV ↦ hz <| ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hwV, qhEDist_comm G z.1 w.1 ▸ hball w hw⟩)
      (qhEDist_triangle G x w.1 z.1)⟩
  have hclopen : IsClopen V := ⟨isOpen_compl_iff.mp hopen_compl, hopen⟩
  have hV : V = Set.univ := IsClopen.eq_univ hclopen ⟨⟨x, hx⟩, by simp [V, qhEDist_self hx]⟩
  have hyV : (⟨y, hy⟩ : G) ∈ V := by rw [hV]; trivial
  exact hyV
/-- Triangle inequality for `qhDist` on a proper domain `G` in a `c`-quasiconvex space. -/
theorem qhDist_triangle {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    {x y z : X} (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G) :
    qhDist G x z ≤ qhDist G x y + qhDist G y z := by
  have hxy := qhEDist_ne_top_of_isQuasiconvexSpace hq hG hx hy
  have hyz := qhEDist_ne_top_of_isQuasiconvexSpace hq hG hy hz
  rw [qhDist_def, qhDist_def, qhDist_def, ← ENNReal.toReal_add hxy hyz]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) (qhEDist_triangle G x y z)
/-- Strict positivity `0 < qhDist G x y` for distinct points `x ≠ y` in a proper domain `G` of a
`c`-quasiconvex space. -/
theorem qhDist_pos_of_ne {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y) : 0 < qhDist G x y := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hmin : 0 < min (frontierDist G x) (frontierDist G y) :=
    lt_min (frontierDist_pos_of_isProperDomain hG hx) (frontierDist_pos_of_isProperDomain hG hy)
  exact (Real.log_pos (lt_add_of_pos_right 1 (div_pos (dist_pos.mpr hne) hmin))).trans_le
    (log_one_add_dist_div_le_qhDist hG (qhEDist_ne_top_of_isQuasiconvexSpace hq hG hx hy))
/-- On a proper domain `G` of a `c`-quasiconvex space, `qhDist G x y = 0 ↔ x = y` for `x, y ∈ G`. -/
theorem qhDist_eq_zero_iff {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {x y : X} (hx : x ∈ G) (hy : y ∈ G) :
    qhDist G x y = 0 ↔ x = y :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (qhDist_pos_of_ne hq hG hx hy hne).ne' h0,
    fun h ↦ h ▸ qhDist_self hx⟩
/-- Strict two-sided local comparison between `qhDist` and `dist / frontierDist` for distinct points
`x ≠ y` in a proper domain `G` of a `c`-quasiconvex space when either
`dist x y ≤ frontierDist G x / (3 * c)` or `qhDist G x y ≤ 1`. -/
theorem ll_11_lt {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y)
    (hcond : dist x y ≤ frontierDist G x / (3 * c) ∨ qhDist G x y ≤ 1) :
    (1 / 2) * (dist x y / frontierDist G x) < qhDist G x y ∧
      qhDist G x y < 3 * c * (dist x y / frontierDist G x) := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  have hδ : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hfin := qhEDist_ne_top_of_isQuasiconvexSpace hq hG hx hy
  have hk_pos := qhDist_pos_of_ne hq hG hx hy hne
  have hk_le_one : qhDist G x y ≤ 1 := hcond.elim (fun hdist ↦ by
    refine (qhDist_le_of_dist_le hq hG hx hdist).trans ?_
    have hdiv : dist x y / frontierDist G x ≤ 1 / (3 * c) := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 3 * c)).mp hdist]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 3 * c / 2)
    have heq : (3 * c / 2) * (1 / (3 * c)) = (1 / 2 : ℝ) := by field_simp
    linarith) id
  refine ⟨by linarith [(div_le_iff₀ hδ).mpr (dist_le_exp_qhDist_sub_one_mul hG hfin),
    exp_sub_one_lt_two_mul hk_pos hk_le_one], ?_⟩
  rcases le_or_gt (dist x y) (frontierDist G x / (3 * c)) with hdist | hgt
  · exact (qhDist_le_of_dist_le hq hG hx hdist).trans_lt (by nlinarith [div_pos hd hδ])
  · refine hk_le_one.trans_lt ?_
    rw [← mul_div_assoc, one_lt_div hδ]
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * c)).mp hgt]
/-- Non-strict two-sided local comparison between `qhDist` and `dist / frontierDist` for all
`x, y ∈ G` in a proper domain `G` of a `c`-quasiconvex space when either
`dist x y ≤ frontierDist G x / (3 * c)` or `qhDist G x y ≤ 1`. -/
theorem ll_11_le {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hx : x ∈ G) (hy : y ∈ G)
    (hcond : dist x y ≤ frontierDist G x / (3 * c) ∨ qhDist G x y ≤ 1) :
    (1 / 2) * (dist x y / frontierDist G x) ≤ qhDist G x y ∧
      qhDist G x y ≤ 3 * c * (dist x y / frontierDist G x) := by
  rcases eq_or_ne x y with rfl | hne
  · simp [qhDist_self hx]
  · exact ⟨(ll_11_lt hq hG hx hy hne hcond).1.le, (ll_11_lt hq hG hx hy hne hcond).2.le⟩
/-- Joint continuity of `qhDist G` on `G × G` for a proper domain `G` in a `c`-quasiconvex space. -/
theorem continuous_qhDist_subtype {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) : Continuous (fun p : G × G ↦ qhDist G p.1.1 p.2.1) := by
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  rw [Metric.continuous_iff]; rintro ⟨x₀, y₀⟩ ε hε
  have : Nonempty X := ⟨x₀.1⟩; have : ConnectedSpace X := hq.connectedSpace
  have hnear : ∀ z₀ : G, ∃ rz > 0, ∀ z : G, dist z.1 z₀.1 < rz → qhDist G z₀.1 z.1 < ε / 2 :=
    fun z₀ ↦ by
      have hδ : 0 < frontierDist G z₀.1 := frontierDist_pos_of_isProperDomain hG z₀.2
      refine ⟨min (frontierDist G z₀.1 / (3 * c)) (ε * frontierDist G z₀.1 / (6 * c)),
        by positivity, fun z hz ↦ ?_⟩
      rw [dist_comm] at hz
      have h1 := (ll_11_le hq hG z₀.2 z.2 (Or.inl (hz.le.trans (min_le_left _ _)))).2
      have h2 := mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right (hz.trans_le (min_le_right _ _)) hδ)
        (by positivity : (0 : ℝ) < 3 * c)
      have heq : 3 * c * ((ε * frontierDist G z₀.1 / (6 * c)) / frontierDist G z₀.1) = ε / 2 := by
        field_simp; ring
      linarith
  obtain ⟨rx, hrx, hx_lt⟩ := hnear x₀; obtain ⟨ry, hry, hy_lt⟩ := hnear y₀
  refine ⟨min rx ry, lt_min hrx hry, fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq] at hxy
  have hkx := hx_lt x ((le_max_left _ _).trans_lt (hxy.trans_le (min_le_left _ _)))
  have hky := hy_lt y ((le_max_right _ _).trans_lt (hxy.trans_le (min_le_right _ _)))
  have ha1 := qhDist_comm G x.1 x₀.1 ▸ qhDist_triangle hq hG x.2 x₀.2 y.2
  have hb1 := qhDist_triangle hq hG x₀.2 y₀.2 y.2
  have ha2 := qhDist_triangle hq hG x₀.2 x.2 y₀.2
  have hb2 := qhDist_comm G y.1 y₀.1 ▸ qhDist_triangle hq hG x.2 y.2 y₀.2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
/-- Continuity of `y ↦ qhDist G x y` on `G` for `x ∈ G` in a `c`-quasiconvex space. -/
theorem continuousOn_qhDist_right {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {x : X} (hx : x ∈ G) : ContinuousOn (qhDist G x) G := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_qhDist_subtype hq hG).comp
    ((continuous_const (y := (⟨x, hx⟩ : G))).prodMk continuous_id')
/-- Continuity of `x ↦ qhDist G x y` on `G` for `y ∈ G` in a `c`-quasiconvex space. -/
theorem continuousOn_qhDist_left {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {y : X} (hy : y ∈ G) : ContinuousOn (fun x ↦ qhDist G x y) G := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_qhDist_subtype hq hG).comp
    (continuous_id'.prodMk (continuous_const (y := (⟨y, hy⟩ : G))))
end QuasihyperbolicMetricProperties

/-! ### 4. Subcurve Additivity, Short Curves, Coarse Length, and Solid Curves -/

section SubcurvesCoarseAndShort
variable {X : Type*} [MetricSpace X]
/-- Additivity of `qhLength` along adjacent intervals `[a, b]` and `[b, c]` in `[0, 1]`. -/
theorem qhLength_affineSubcurve_add (G : Set X) {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hbc : b ≤ c) :
    qhLength G (affineSubcurve γ a c) =
      qhLength G (affineSubcurve γ a b) + qhLength G (affineSubcurve γ b c) := by
  rw [qhLength_affineSubcurve_eq hγ ha hc, qhLength_affineSubcurve_eq hγ ha hb,
    qhLength_affineSubcurve_eq hγ hb hc]
  simp only [min_eq_left hab, max_eq_right hab, min_eq_left hbc, max_eq_right hbc,
    min_eq_left (hab.trans hbc), max_eq_right (hab.trans hbc)]
  set v := variationOnFromTo γ (Icc 0 1) 0
  have hdisj : Disjoint (Icc (v a) (v b)) (Ioc (v b) (v c)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
  rw [← Icc_union_Ioc_eq_Icc (hγ.monotoneOn_variationOnFromTo ha hb hab)
    (hγ.monotoneOn_variationOnFromTo hb hc hbc),
    lintegral_union measurableSet_Ioc hdisj, restrict_Ioc_eq_restrict_Icc]
/-- Along any rectifiable curve `γ` in a proper domain `G`, `qhDist G (γ s) (γ t)` is bounded by
the real quasihyperbolic length `(qhLength G (affineSubcurve γ s t)).toReal` for `s, t ∈ [0, 1]`. -/
theorem qhDist_le_qhLength_subcurve [ConnectedSpace X] {G : Set X} (hG : IsProperDomain G)
    {γ : ℝ → X} {x y : X} (hγ : IsRectifiableCurveIn G γ x y) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    qhDist G (γ s) (γ t) ≤ (qhLength G (affineSubcurve γ s t)).toReal := by
  rw [qhDist_def]
  exact ENNReal.toReal_mono (qhLength_ne_top hG (hγ.subcurve hs ht))
    (qhEDist_le_qhLength (hγ.subcurve hs ht))
/-- Every ordered affine subcurve `affineSubcurve γ a b` (`a ≤ b`) of an `ε`-short curve `γ` in a
proper domain `G` of a `c`-quasiconvex space is itself `ε`-short. -/
theorem IsShortCurve.subcurve {c ε : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {γ : ℝ → X} {x y : X} (h : IsShortCurve G ε γ x y)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    IsShortCurve G ε (affineSubcurve γ a b) (γ a) (γ b) := by
  obtain ⟨hε, hγ, hlen⟩ := isShortCurve_iff.mp h
  have hx : x ∈ G := hγ.isCurveJoining.source ▸ hγ.mapsTo ⟨le_rfl, zero_le_one⟩
  have hy : y ∈ G := hγ.isCurveJoining.target ▸ hγ.mapsTo ⟨zero_le_one, le_rfl⟩
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hrect := hγ.toIsRectifiableCurve
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine isShortCurve_iff.mpr ⟨hε, hγ.subcurve ha hb, ?_⟩
  have hsplit : qhLength G γ = qhLength G (affineSubcurve γ 0 a) +
      qhLength G (affineSubcurve γ a b) + qhLength G (affineSubcurve γ b 1) := by
    rw [← qhLength_affineSubcurve_add G hrect h0 ha hb ha.1 hab,
      ← qhLength_affineSubcurve_add G hrect h0 hb h1 hb.1 hb.2, affineSubcurve_zero_one]
  have hf_0a := qhLength_ne_top hG (hγ.subcurve h0 ha)
  have hf_ab := qhLength_ne_top hG (hγ.subcurve ha hb)
  have hf_b1 := qhLength_ne_top hG (hγ.subcurve hb h1)
  have htoReal := ENNReal.toReal_le_of_le_ofReal (add_nonneg (qhDist_nonneg G x y) hε) hlen
  rw [hsplit, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf_0a, hf_ab⟩) hf_b1,
    ENNReal.toReal_add hf_0a hf_ab] at htoReal
  have hk_0a : qhDist G x (γ a) ≤ (qhLength G (affineSubcurve γ 0 a)).toReal := by
    simpa only [hγ.isCurveJoining.source] using qhDist_le_qhLength_subcurve hG hγ h0 ha
  have hk_b1 : qhDist G (γ b) y ≤ (qhLength G (affineSubcurve γ b 1)).toReal := by
    simpa only [hγ.isCurveJoining.target] using qhDist_le_qhLength_subcurve hG hγ hb h1
  have ht1 := qhDist_triangle hq hG hx (hγ.mapsTo ha) hy
  have ht2 := qhDist_triangle hq hG (hγ.mapsTo ha) (hγ.mapsTo hb) hy
  rw [← ENNReal.ofReal_toReal hf_ab]; exact ENNReal.ofReal_le_ofReal (by linarith)
private lemma sum_qhLength_affineSubcurve_eq (G : Set X) {γ : ℝ → X} (hγ : IsRectifiableCurve γ) :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) → Monotone t →
      ∑ j : Fin n, qhLength G (affineSubcurve γ (t j.castSucc) (t j.succ)) =
        qhLength G (affineSubcurve γ (t 0) (t (Fin.last n)))
  | 0, t, _, _ => by simp [Fin.last, affineSubcurve_same, qhLength_const]
  | n + 1, t, hmem, hmono => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_qhLength_affineSubcurve_eq G hγ n (t ∘ Fin.castSucc)
      (fun i ↦ hmem i.castSucc) (fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    have heq : ∑ i : Fin n, qhLength G (affineSubcurve γ (t i.castSucc.castSucc)
        (t i.castSucc.succ)) = qhLength G (affineSubcurve γ (t 0) (t (Fin.last n).castSucc)) :=
      (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]).trans ih
    rw [heq, Fin.succ_last]
    exact (qhLength_affineSubcurve_add G hγ (hmem 0) (hmem (Fin.last n).castSucc)
      (hmem (Fin.last (n + 1))) (hmono (Fin.zero_le _)) (hmono (Fin.castSucc_le_succ _))).symm
/-- The `0`-coarse quasihyperbolic length of any rectifiable curve `γ` in `G` is at most its
quasihyperbolic length `qhLength G γ`. -/
theorem coarseQhLength_zero_le_qhLength {G : Set X} {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveIn G γ x y) : coarseQhLength G γ 0 ≤ qhLength G γ := by
  have hrect := hγ.toIsRectifiableCurve; rw [coarseQhLength_def]
  refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  obtain ⟨_, hmem, hmono, _⟩ := isCoarseSeq_iff.mp ht
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans <|
    (sum_qhLength_affineSubcurve_eq G hrect n t hmem hmono).trans_le <|
      qhLength_affineSubcurve_le hrect (hmem 0) (hmem (Fin.last n))
  rw [qhDist_def]
  exact ENNReal.ofReal_toReal_le.trans
    (qhEDist_le_qhLength (hγ.subcurve (hmem j.castSucc) (hmem j.succ)))
/-- For any `0 ≤ h`, `coarseQhLength G γ h ≤ qhLength G γ` along any rectifiable curve in `G`. -/
theorem coarseQhLength_le_qhLength {G : Set X} {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveIn G γ x y) {h : ℝ} (hh : 0 ≤ h) :
    coarseQhLength G γ h ≤ qhLength G γ :=
  (coarseQhLength_anti hh).trans (coarseQhLength_zero_le_qhLength hγ)
private lemma coarseQhLength_symm_le (G : Set X) (γ : ℝ → X) (h : ℝ) :
    coarseQhLength G (affineSubcurve γ 1 0) h ≤ coarseQhLength G γ h := by
  rw [coarseQhLength_def]; refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  obtain ⟨hn, hmem, hmono, hstep⟩ := isCoarseSeq_iff.mp ht
  let t' : Fin (n + 1) → ℝ := fun i ↦ 1 - t i.rev
  have hmem' : ∀ i, t' i ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨by dsimp [t']; linarith [(hmem i.rev).2], by dsimp [t']; linarith [(hmem i.rev).1]⟩
  have hmono' : Monotone t' := fun i j hij ↦ by dsimp [t']; linarith [hmono (Fin.rev_anti hij)]
  have hterm_eq : ∀ j : Fin n, qhDist G (γ (t' j.castSucc)) (γ (t' j.succ)) =
      qhDist G (affineSubcurve γ 1 0 (t j.rev.castSucc))
        (affineSubcurve γ 1 0 (t j.rev.succ)) := fun j ↦ by
    change qhDist G (γ (1 - t j.castSucc.rev)) (γ (1 - t j.succ.rev)) = _
    rw [affineSubcurve_one_zero, affineSubcurve_one_zero, Fin.rev_castSucc, Fin.rev_succ,
      qhDist_comm]
  have hcs' : IsCoarseSeq G γ h n t' := isCoarseSeq_iff.mpr
    ⟨hn, hmem', hmono', fun j ↦ (hstep j.rev).trans_eq (hterm_eq j).symm⟩
  have hsum := (Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦ ENNReal.ofReal
      (qhDist G (affineSubcurve γ 1 0 (t k.castSucc))
        (affineSubcurve γ 1 0 (t k.succ))))).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ congrArg ENNReal.ofReal (hterm_eq j).symm)
  rw [hsum, coarseQhLength_def]
  exact le_iSup_of_le n (le_iSup_of_le t' (le_iSup_of_le hcs' le_rfl))
/-- Orientation reversal via `affineSubcurve γ 1 0` preserves `coarseQhLength`. -/
theorem coarseQhLength_symm (G : Set X) (γ : ℝ → X) (h : ℝ) :
    coarseQhLength G (affineSubcurve γ 1 0) h = coarseQhLength G γ h := by
  refine le_antisymm (coarseQhLength_symm_le G γ h) ?_
  have hrev : affineSubcurve (affineSubcurve γ 1 0) 1 0 = γ := by
    rw [affineSubcurve_affineSubcurve]; simp [affineSubcurve_zero_one]
  simpa only [hrev] using coarseQhLength_symm_le G (affineSubcurve γ 1 0) h
/-- Orientation reversal via `affineSubcurve γ 1 0` preserves `(ν, h)`-solidity. -/
theorem IsSolidCurve.symm {G : Set X} {ν h : ℝ} {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ) :
    IsSolidCurve G ν h (affineSubcurve γ 1 0) := by
  obtain ⟨hν, hh, hcont, hmaps, hsol⟩ := isSolidCurve_iff.mp hγ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine isSolidCurve_iff.mpr ⟨hν, hh,
    hcont.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap h1 h0),
    hmaps.comp ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap h1 h0), fun a ha b hb hab ↦ ?_⟩
  have heq : affineSubcurve (affineSubcurve γ 1 0) a b =
      affineSubcurve (affineSubcurve γ (1 - b) (1 - a)) 1 0 := by
    rw [affineSubcurve_affineSubcurve, affineSubcurve_affineSubcurve]
    congr 1 <;> simp [AffineMap.lineMap_apply_ring'] <;> ring
  rw [heq, coarseQhLength_symm, affineSubcurve_one_zero, affineSubcurve_one_zero,
    qhDist_comm G (γ (1 - a)) (γ (1 - b))]
  exact hsol (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
    (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
/-- Every ordered affine subcurve `affineSubcurve γ a b` (`a ≤ b` in `[0, 1]`) of a `(ν, h)`-solid
curve `γ` is `(ν, h)`-solid. -/
theorem IsSolidCurve.subcurve {G : Set X} {ν h : ℝ} {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    IsSolidCurve G ν h (affineSubcurve γ a b) := by
  obtain ⟨hν, hh, hcont, hmaps, hsol⟩ := isSolidCurve_iff.mp hγ
  refine isSolidCurve_iff.mpr ⟨hν, hh,
    hcont.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ha hb),
    hmaps.comp ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ha hb), fun u hu v hv huv ↦ ?_⟩
  rw [affineSubcurve_affineSubcurve, affineSubcurve_apply, affineSubcurve_apply]
  exact hsol _ ((convex_Icc (0 : ℝ) 1).lineMap_mem ha hb hu)
    _ ((convex_Icc (0 : ℝ) 1).lineMap_mem ha hb hv)
    (by simp only [AffineMap.lineMap_apply_ring']; nlinarith)
/-- `τ`-quasiconvexity of `(G, k_G)` for every `τ > 1`: for any `x ≠ y` in a proper domain `G` of a
`c`-quasiconvex space, there exists a rectifiable curve `γ` in `G` joining `x` to `y` with
`qhLength G γ ≤ ENNReal.ofReal (τ * qhDist G x y)` and
`qhDist G (γ s) (γ t) ≤ (qhLength G (affineSubcurve γ s t)).toReal` for all `s, t ∈ [0, 1]` with
`s ≤ t`. -/
theorem exists_qhLength_lt {c τ : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {x y : X} (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y) (hτ : 1 < τ) :
    ∃ γ : ℝ → X, IsRectifiableCurveIn G γ x y ∧
      qhLength G γ ≤ ENNReal.ofReal (τ * qhDist G x y) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
        qhDist G (γ s) (γ t) ≤ (qhLength G (affineSubcurve γ s t)).toReal := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  obtain ⟨γ, hshort⟩ := exists_isShortCurve (qhEDist_ne_top_of_isQuasiconvexSpace hq hG hx hy)
    (mul_pos (sub_pos.mpr hτ) (qhDist_pos_of_ne hq hG hx hy hne))
  obtain ⟨_, hγ, hlen⟩ := isShortCurve_iff.mp hshort
  exact ⟨γ, hγ, hlen.trans_eq (congrArg ENNReal.ofReal (by ring)),
    fun s hs t ht _ ↦ qhDist_le_qhLength_subcurve hG hγ hs ht⟩
end SubcurvesCoarseAndShort

/-! ### 5. Lemma `\label{mon-4}` (Euclidean Length Bound for Short Curves) -/

section LemmaMon4
variable {X : Type*} [MetricSpace X]
/-- Euclidean arc-length bound for `ε`-short curves between nearby points: in a `c`-quasiconvex
space, if `γ` is an `ε`-short curve in a proper domain `G` joining `x ∈ G` to `y ∈ G` with
`ε ≤ (1 / 2) * qhDist G x y` and
`dist x y ≤ (1 / (3 * c)) * min (frontierDist G x) (frontierDist G y)`, then
`(eVariationOn γ (Icc 0 1)).toReal ≤ (9 / 2) * c * Real.exp (3 / 2) * dist x y`. -/
theorem mon_4 {c ε : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    {x y : X} (hx : x ∈ G) (hy : y ∈ G) {γ : ℝ → X} (hγ : IsShortCurve G ε γ x y)
    (hε : ε ≤ (1 / 2) * qhDist G x y)
    (hdist : dist x y ≤ (1 / (3 * c)) * min (frontierDist G x) (frontierDist G y)) :
    (eVariationOn γ (Icc 0 1)).toReal ≤ (9 / 2) * c * Real.exp (3 / 2) * dist x y := by
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  obtain ⟨hε0, hrect_in, hlen⟩ := isShortCurve_iff.mp hγ
  set δmin := min (frontierDist G x) (frontierDist G y)
  have hδmin : 0 < δmin :=
    lt_min (frontierDist_pos_of_isProperDomain hG hx) (frontierDist_pos_of_isProperDomain hG hy)
  set L := (eVariationOn γ (Icc 0 1)).toReal; have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hlog_le_k : Real.log (1 + L / δmin) ≤ qhDist G x y + ε :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (qhDist_nonneg G x y) hε0)).mp
      ((log_one_add_length_div_le_qhLength hG hrect_in).trans hlen)
  have hk_le : qhDist G x y ≤ 3 * c * (dist x y / δmin) := by
    rcases le_total (frontierDist G x) (frontierDist G y) with hxy | hyx
    · have hdx : dist x y ≤ frontierDist G x / (3 * c) := by
        simpa only [δmin, min_eq_left hxy, one_div_mul_eq_div] using hdist
      simpa only [δmin, min_eq_left hxy] using (ll_11_le hq hG hx hy (Or.inl hdx)).2
    · have hdy : dist y x ≤ frontierDist G y / (3 * c) := by
        rw [dist_comm]; simpa only [δmin, min_eq_right hyx, one_div_mul_eq_div] using hdist
      rw [qhDist_comm G x y, dist_comm x y]
      simpa only [δmin, min_eq_right hyx] using (ll_11_le hq hG hy hx (Or.inl hdy)).2
  have hlog_bound : Real.log (1 + L / δmin) ≤ (9 / 2) * c * (dist x y / δmin) := by linarith
  have h32 : (9 / 2) * c * (dist x y / δmin) ≤ 3 / 2 := by
    have hdiv : dist x y / δmin ≤ 1 / (3 * c) := (div_le_iff₀ hδmin).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (9 / 2) * c)
    have heq : (9 / 2) * c * (1 / (3 * c)) = (3 / 2 : ℝ) := by field_simp; ring
    linarith
  have h1u_le : 1 + L / δmin ≤ Real.exp (3 / 2) :=
    (Real.log_le_iff_le_exp (by positivity)).mp (hlog_bound.trans h32)
  have hu_le_log : L / δmin ≤ Real.exp (3 / 2) * Real.log (1 + L / δmin) := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 1 + L / δmin)).mp
      (div_one_add_le_log (div_nonneg hL hδmin.le))
    nlinarith [mul_le_mul_of_nonneg_right h1u_le
      (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hL hδmin.le)))]
  exact (div_le_div_iff_of_pos_right hδmin).mp <| hu_le_log.trans <|
    (mul_le_mul_of_nonneg_left hlog_bound (Real.exp_pos _).le).trans_eq (by ring)
end LemmaMon4

/-! ### 6. Lemma `\label{ll-14}` (Diameter Bound for Solid Curves) -/

section LemmaLl14
variable {X : Type*} [MetricSpace X]
private lemma coarse_step_induction {c h : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {γ : ℝ → X} (hcont : ContinuousOn γ (Icc 0 1))
    (hmaps : MapsTo γ (Icc 0 1) G) (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hgt : h < qhDist G (γ 0) (γ τ)) :
    ∀ k : ℕ, 1 ≤ k →
      (∃ (m : ℕ) (t : Fin (m + 1) → ℝ), 1 ≤ m ∧ m ≤ k ∧
          IsCoarseSeq G γ h m t ∧ qhDist G (γ 0) (γ (t (Fin.last m))) ≤ m * h ∧
          qhDist G (γ (t (Fin.last m))) (γ τ) ≤ h) ∨
        (∃ t : Fin (k + 1) → ℝ, t 0 = 0 ∧ t (Fin.last k) ≤ τ ∧
          IsCoarseSeq G γ h k t ∧ qhDist G (γ 0) (γ (t (Fin.last k))) ≤ k * h ∧
          h < qhDist G (γ (t (Fin.last k))) (γ τ))
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hf_cont : ContinuousOn (fun s ↦ qhDist G (γ 0) (γ s)) (Icc 0 τ) :=
      (continuousOn_qhDist_right hq hG (hmaps h0)).comp (hcont.mono (Icc_subset_Icc_right hτ.2))
        fun s hs ↦ hmaps ⟨hs.1, hs.2.trans hτ.2⟩
    obtain ⟨s₁, hs₁, hfs₁⟩ := intermediate_value_Icc hτ.1 hf_cont
      (by rw [qhDist_self (hmaps h0)]; exact ⟨hh.le, hgt.le⟩)
    let t : Fin 2 → ℝ := ![0, s₁]
    have ht_cs : IsCoarseSeq G γ h 1 t := isCoarseSeq_iff.mpr
      ⟨le_rfl, fun i ↦ by fin_cases i; exacts [h0, ⟨hs₁.1, hs₁.2.trans hτ.2⟩],
        fun i j hij ↦ by fin_cases i <;> fin_cases j; exacts [le_rfl, hs₁.1, absurd hij (by decide),
          le_rfl], fun j ↦ by fin_cases j; exact hfs₁.ge⟩
    rcases le_or_gt (qhDist G (γ s₁) (γ τ)) h with hle | hgt₁
    · exact Or.inl ⟨1, t, le_rfl, le_rfl, ht_cs, by simp [t, hfs₁.le], by simpa [t] using hle⟩
    · exact Or.inr ⟨t, rfl, by simpa [t] using hs₁.2, ht_cs, by simp [t, hfs₁.le],
        by simpa [t] using hgt₁⟩
  | k + 2, _ => by
    rcases coarse_step_induction hq hG hcont hmaps hh hτ hgt (k + 1) (Nat.le_add_left 1 k) with
      ⟨m, t, hm1, hmk, hcs, hdist_m, hrem⟩ | ⟨t, ht0, htk, hcs, hdist_k, hrem_gt⟩
    · exact Or.inl ⟨m, t, hm1, hmk.trans (Nat.le_succ (k + 1)), hcs, hdist_m, hrem⟩
    · obtain ⟨_, ht_mem, ht_mono, ht_step⟩ := isCoarseSeq_iff.mp hcs
      set a := t (Fin.last (k + 1)); have ha01 : a ∈ Icc (0 : ℝ) 1 := ht_mem _
      have hf_cont : ContinuousOn (fun s ↦ qhDist G (γ a) (γ s)) (Icc a τ) :=
        (continuousOn_qhDist_right hq hG (hmaps ha01)).comp
          (hcont.mono (Icc_subset_Icc ha01.1 hτ.2))
          fun s hs ↦ hmaps ⟨ha01.1.trans hs.1, hs.2.trans hτ.2⟩
      obtain ⟨s', hs', hfs'⟩ := intermediate_value_Icc htk hf_cont
        (by rw [qhDist_self (hmaps ha01)]; exact ⟨hh.le, hrem_gt.le⟩)
      let t' : Fin (k + 3) → ℝ := fun i ↦
        if hi : i.1 ≤ k + 1 then t ⟨i.1, Nat.lt_succ_of_le hi⟩ else s'
      have ht'_le : ∀ (i : Fin (k + 3)) (hi : i.1 ≤ k + 1),
          t' i = t ⟨i.1, Nat.lt_succ_of_le hi⟩ := fun i hi ↦ dite_eq_left hi
      have ht'_gt : ∀ (i : Fin (k + 3)), ¬ i.1 ≤ k + 1 → t' i = s' := fun i hi ↦ dite_eq_right hi
      have ht'_mem : ∀ i : Fin (k + 3), t' i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
        dsimp [t']; split_ifs with hi; exacts [ht_mem _, ⟨ha01.1.trans hs'.1, hs'.2.trans hτ.2⟩]
      have ht'_mono : Monotone t' := fun i j hij ↦ by
        dsimp [t']; split_ifs with hi hj
        exacts [ht_mono (Fin.mk_le_mk.mpr hij), (ht_mono (Fin.le_last _)).trans hs'.1,
          by omega, le_rfl]
      have ht'_step : ∀ j : Fin (k + 2), h ≤ qhDist G (γ (t' j.castSucc)) (γ (t' j.succ)) :=
        fun j ↦ by
          by_cases hj : j.1 < k + 1
          · rw [ht'_le j.castSucc hj.le, ht'_le j.succ hj]; exact ht_step ⟨j.1, hj⟩
          · have hjk : j.1 = k + 1 := by omega
            have h1 : t' j.castSucc = a := by
              rw [ht'_le j.castSucc (by simp [hjk])]; congr 1; ext; simp [hjk]
            rw [h1, ht'_gt j.succ (by simp [hjk])]; exact hfs'.ge
      have ht'_cs : IsCoarseSeq G γ h (k + 2) t' :=
        isCoarseSeq_iff.mpr ⟨by omega, ht'_mem, ht'_mono, ht'_step⟩
      have ht'_last : t' (Fin.last (k + 2)) = s' := ht'_gt _ (by simp)
      have hdist_k2 : qhDist G (γ 0) (γ (t' (Fin.last (k + 2)))) ≤ ↑(k + 2) * h := by
        rw [ht'_last]
        have htri := qhDist_triangle hq hG (hmaps ⟨le_rfl, zero_le_one⟩) (hmaps ha01)
          (hmaps ⟨ha01.1.trans hs'.1, hs'.2.trans hτ.2⟩)
        push_cast at hdist_k ⊢; linarith [hfs']
      rcases le_or_gt (qhDist G (γ s') (γ τ)) h with hle | hgt'
      · exact Or.inl ⟨k + 2, t', by omega, le_rfl, ht'_cs, hdist_k2, ht'_last ▸ hle⟩
      · exact Or.inr ⟨t', (ht'_le 0 (Nat.zero_le _)).trans ht0, ht'_last ▸ hs'.2, ht'_cs,
          hdist_k2, ht'_last ▸ hgt'⟩
private lemma qhDist_point_le_of_isSolidCurve {c ν h : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hgt : h < qhDist G (γ 0) (γ τ)) :
    qhDist G (γ 0) (γ τ) ≤ 2 * ν * qhDist G (γ 0) (γ 1) := by
  obtain ⟨hν, hh, hcont, hmaps, hsol⟩ := isSolidCurve_iff.mp hγ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsol01 : coarseQhLength G γ h ≤ ENNReal.ofReal (ν * qhDist G (γ 0) (γ 1)) := by
    simpa only [affineSubcurve_zero_one] using hsol 0 h0 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hνk_nn : 0 ≤ ν * qhDist G (γ 0) (γ 1) :=
    mul_nonneg (zero_le_one.trans hν) (qhDist_nonneg G (γ 0) (γ 1))
  rcases hh.eq_or_lt with rfl | hh_pos
  · let t : Fin 2 → ℝ := ![0, τ]
    have ht_cs : IsCoarseSeq G γ 0 1 t := isCoarseSeq_iff.mpr
      ⟨le_rfl, fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ by
        fin_cases i <;> fin_cases j; exacts [le_rfl, hτ.1, absurd hij (by decide), le_rfl],
        fun j ↦ by fin_cases j; exact qhDist_nonneg G _ _⟩
    have hle : ENNReal.ofReal (qhDist G (γ 0) (γ τ)) ≤ coarseQhLength G γ 0 := by
      rw [coarseQhLength_def]
      exact le_iSup_of_le 1 (le_iSup_of_le t (le_iSup_of_le ht_cs (by simp [t])))
    linarith [(ENNReal.ofReal_le_ofReal_iff hνk_nn).mp (hle.trans hsol01)]
  · let N : ℕ := ⌊ν * qhDist G (γ 0) (γ 1) / h⌋₊ + 1
    have hsum_coarse : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), IsCoarseSeq G γ h m t →
        (m : ℝ) * h ≤ ν * qhDist G (γ 0) (γ 1) := fun m t hcs ↦ by
      obtain ⟨_, _, _, hstep⟩ := isCoarseSeq_iff.mp hcs
      have hle2 : ∑ _ : Fin m, ENNReal.ofReal h ≤ ENNReal.ofReal (ν * qhDist G (γ 0) (γ 1)) := by
        refine (Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal (hstep j)).trans
          (le_trans ?_ hsol01)
        rw [coarseQhLength_def]
        exact le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le hcs le_rfl))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] at hle2
      exact (ENNReal.ofReal_le_ofReal_iff hνk_nn).mp hle2
    rcases coarse_step_induction hq hG hcont hmaps hh_pos hτ hgt N (Nat.le_add_left 1 _) with
      ⟨m, t, hm1, _, hcs, hdist_m, hrem⟩ | ⟨t, _, _, hcs, _, _⟩
    · obtain ⟨_, ht_mem, _, _⟩ := isCoarseSeq_iff.mp hcs
      have htri := qhDist_triangle hq hG (hmaps h0) (hmaps (ht_mem (Fin.last m))) (hmaps hτ)
      linarith [hsum_coarse m t hcs, le_mul_of_one_le_left hh_pos.le (Nat.one_le_cast.mpr hm1)]
    · have hlt : ν * qhDist G (γ 0) (γ 1) / h < N := by
        dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
      linarith [hsum_coarse N t hcs, (div_lt_iff₀ hh_pos).mp hlt]
private lemma dist_start_le_of_isSolidCurve_left {c ν h : ℝ} (hq : IsQuasiconvexSpace X c)
    {G : Set X} (hG : IsProperDomain G) {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ) {x y : X}
    (hx : γ 0 = x) (hy : γ 1 = y) (hdist : 3 * c * dist x y ≤ frontierDist G x)
    {u : X} (hu : u ∈ γ '' Icc 0 1) :
    dist u x ≤ max (3 * c * (Real.exp (2 * ν) - 1) * dist x y)
      (frontierDist G x * (Real.exp h - 1)) := by
  obtain ⟨hν, _, _, hmaps, _⟩ := isSolidCurve_iff.mp hγ
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  have hxG : x ∈ G := hx ▸ hmaps ⟨le_rfl, zero_le_one⟩
  have hyG : y ∈ G := hy ▸ hmaps ⟨zero_le_one, le_rfl⟩
  have : Nonempty X := ⟨x⟩; have : ConnectedSpace X := hq.connectedSpace
  set r := frontierDist G x; have hr : 0 < r := frontierDist_pos_of_isProperDomain hG hxG
  rcases hu with ⟨τ, hτ, rfl⟩
  have hdu : dist (γ τ) x ≤ (Real.exp (qhDist G x (γ τ)) - 1) * r :=
    dist_comm (γ τ) x ▸ dist_le_exp_qhDist_sub_one_mul hG
      (qhEDist_ne_top_of_isQuasiconvexSpace hq hG hxG (hmaps hτ))
  rcases le_or_gt (qhDist G x (γ τ)) h with hle_h | hgt_h
  · refine le_max_of_le_right ?_
    linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr hle_h) 1) hr.le]
  · refine le_max_of_le_left ?_
    have hk_xy := (ll_11_le hq hG hxG hyG
      (Or.inl ((le_div_iff₀ (by positivity)).mpr (by linarith)))).2
    have h1 : qhDist G x (γ τ) ≤ 2 * ν * qhDist G x y := by
      simpa only [hx, hy] using
        qhDist_point_le_of_isSolidCurve hq hG hγ hτ (by simpa only [hx] using hgt_h)
    have hk_u : qhDist G x (γ τ) ≤ 6 * c * ν * (dist x y / r) := by
      linarith [mul_le_mul_of_nonneg_left hk_xy (by linarith : 0 ≤ 2 * ν)]
    set s := dist x y / r
    have hs1 : 3 * c * s ≤ 1 := by dsimp [s]; rw [← mul_div_assoc]; exact (div_le_one hr).mpr hdist
    have hexp_u := mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr hk_u) 1) hr.le
    have hconv := mul_le_mul_of_nonneg_right (exp_mul_sub_one_le ν hc (div_nonneg dist_nonneg hr.le)
      hs1) hr.le
    have heq : (3 * c * (Real.exp (2 * ν) - 1) * s) * r =
        3 * c * (Real.exp (2 * ν) - 1) * dist x y := by
      dsimp [s]; rw [mul_assoc, div_mul_cancel₀ _ hr.ne']
    linarith
/-- Diameter bound for `(ν, h)`-solid curves with nearby endpoints: in a `c`-quasiconvex space, if
`γ` is a `(ν, h)`-solid curve in a proper domain `G` joining `x = γ 0` to `y = γ 1` with
`3 * c * dist x y ≤ min (frontierDist G x) (frontierDist G y)`, then
`diam (γ '' Icc 0 1) ≤ max (6 * c * (exp (2 * ν) - 1) * dist x y)
  (2 * min (frontierDist G x) (frontierDist G y) * (exp h - 1))`. -/
theorem ll_14 {c ν h : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X} (hG : IsProperDomain G)
    {γ : ℝ → X} (hγ : IsSolidCurve G ν h γ) {x y : X} (hx : γ 0 = x) (hy : γ 1 = y)
    (hdist : 3 * c * dist x y ≤ min (frontierDist G x) (frontierDist G y)) :
    diam (γ '' Icc 0 1) ≤
      max (6 * c * (Real.exp (2 * ν) - 1) * dist x y)
        (2 * min (frontierDist G x) (frontierDist G y) * (Real.exp h - 1)) := by
  wlog hxy_δ : frontierDist G x ≤ frontierDist G y generalizing γ x y
  · have himg : affineSubcurve γ 1 0 '' Icc 0 1 = γ '' Icc 0 1 := by
      ext z; simp only [mem_image, mem_Icc, affineSubcurve_one_zero]
      exact ⟨fun ⟨t, ht, htz⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, htz⟩,
        fun ⟨t, ht, htz⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using htz⟩⟩
    rw [← himg, dist_comm x y, min_comm (frontierDist G x) (frontierDist G y)]
    refine this hγ.symm (by simp [hy]) (by simp [hx]) ?_ (le_of_not_ge hxy_δ)
    rwa [dist_comm y x, min_comm]
  rw [min_eq_left hxy_δ] at hdist ⊢
  obtain ⟨_, hh, _, _, _⟩ := isSolidCurve_iff.mp hγ
  set M := max (3 * c * (Real.exp (2 * ν) - 1) * dist x y) (frontierDist G x * (Real.exp h - 1))
  have hM_nn : 0 ≤ M := le_max_of_le_right
    (mul_nonneg (frontierDist_nonneg G x) (sub_nonneg.mpr (Real.one_le_exp hh)))
  have h2M : 2 * M = max (6 * c * (Real.exp (2 * ν) - 1) * dist x y)
      (2 * frontierDist G x * (Real.exp h - 1)) := by
    dsimp [M]; rw [mul_max_of_nonneg _ _ zero_le_two]; congr 1 <;> ring
  rw [← h2M]; refine diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
  linarith [dist_triangle_right u v x,
    dist_start_le_of_isSolidCurve_left hq hG hγ hx hy hdist hu,
    dist_start_le_of_isSolidCurve_left hq hG hγ hx hy hdist hv]
end LemmaLl14

end Papers.arxiv_1501_07375
