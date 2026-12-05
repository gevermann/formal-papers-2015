module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.SolidArcs

import Mathlib.Analysis.MeanInequalities

/-!
# Curve Partition Helpers, Frontier–Boundary Bridges, and Distortion Inverses

Shared geometric and variational curve helpers supporting Sections 3–5 of Y. Li, M. Huang,
X. Wang, and Q. Zhou, *On the subinvariance of uniform domains in metric spaces*
(`arXiv:1501.07375`):

- Bridge from `IsFrontierUniformDomain` to `Metric.IsUniformDomain` in quasiconvex spaces and
  `IsUniformDomain.isQuasiconvexSet`.
- Additivity, continuity, monotonicity, first-hitting, bisection, and two-cut partition lemmas
  for arc length along rectifiable curves.
- Symmetric cone-curve assembly (`isConeCurve_of_double_side`) and `IsShortCurve.symm`.
- Explicit inverse `distortionInv` for `IsDistortionFun`, plus elementary exponential and
  logarithmic inequalities.

## Main declarations

- **Frontier–boundary bridges**: `frontierDist_le_mul_boundaryDist`,
  `IsFrontierUniformDomain.isUniformDomain`, `isQuasiconvexSet_of_isUniformDomain`.
- **Curve variation & partitions**: `toReal_eVariationOn_affineSubcurve`,
  `toReal_eVariationOn_affineSubcurve_add`, `continuousOn_toReal_eVariationOn_left`,
  `exists_isMaxOn_frontierDist`, `exists_first_hitting_zero`, `exists_param_eVariationOn_eq`,
  `exists_two_cut_eVariationOn`, `exists_mem_frontier_dist_lt`, `isShortCurve_symm`,
  `isConeCurve_of_double_side`.
- **Distortion inverses & real bounds**: `distortionInv`, `distortionInv_nonneg`,
  `distortionInv_pos`, `apply_distortionInv`, `distortionInv_apply`, `le_distortionInv_iff`,
  `distortionInv_le_iff`, `lt_distortionInv_iff`, `distortionInv_lt_iff`,
  `exp_sub_one_le_exp_one_mul`, `log_one_add_mul_le`.

## Source correspondence

Read against `main.tex`:

- Uniformity–quasiconvexity remark (`main.tex:426-427`) and frontier/boundary bridge for
  `main.tex:406-454`: `frontierDist_le_mul_boundaryDist`,
  `IsFrontierUniformDomain.isUniformDomain`, `isQuasiconvexSet_of_isUniformDomain`.
- Arc-length partitions and first-hitting selections (`main.tex:881, 919, 985, 1128, 1172, 1238,
  1317`): `exists_isMaxOn_frontierDist`, `exists_first_hitting_zero`,
  `exists_param_eVariationOn_eq`, `exists_two_cut_eVariationOn`, `isConeCurve_of_double_side`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Frontier–Boundary Bridges in Quasiconvex Spaces -/

section FrontierBoundaryBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- In a `c`-quasiconvex space, for any proper domain `G` and `z ∈ G`,
`frontierDist G z ≤ c * boundaryDist G z`. -/
theorem frontierDist_le_mul_boundaryDist {c : ℝ} (hq : IsQuasiconvexSpace X c) {G : Set X}
    (hG : IsProperDomain G) {z : X} (hz : z ∈ G) :
    frontierDist G z ≤ c * boundaryDist G z := by
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  rw [mul_comm, ← div_le_iff₀ hc_pos, boundaryDist_def, le_infDist hG.compl_nonempty]
  intro w hw
  obtain ⟨γ, hγ, hlen⟩ := (isQuasiconvexSpace_iff.mp hq).2 z trivial w trivial
  obtain ⟨_, _, b, hb, hsub⟩ := curveFamilyMinorized_connectingCurves_exit hG.isOpen
    (singleton_subset_iff.mpr hz) (disjoint_singleton_left.mpr hw) γ
    (mem_connectingCurves_iff.mpr ⟨hγ.isCurveJoining.continuousOn, hγ.isCurveJoining.source,
      hγ.isCurveJoining.target, fun _ _ ↦ mem_univ _⟩)
  have hfr : γ b ∈ frontier G := by
    have hmem := (mem_connectingCurves_iff.mp hsub).2.2.1
    simpa [affineSubcurve_apply, AffineMap.lineMap_apply_one] using hmem
  have hed : edist (γ 0) (γ b) ≤ eVariationOn γ (Icc 0 1) :=
    (hγ.subcurve ⟨le_rfl, zero_le_one⟩ hb).isCurveJoining.edist_le.trans <| by
      rw [eVariationOn_affineSubcurve_eq]
      exact eVariationOn.mono γ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hb)
  rw [hγ.isCurveJoining.source, edist_dist] at hed
  have hdist_le : dist z (γ b) ≤ (eVariationOn γ (Icc 0 1)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hγ.boundedVariationOn).mp hed
  have hlen_real : (eVariationOn γ (Icc 0 1)).toReal ≤ c * dist z w :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc_pos.le dist_nonneg) hlen
  have hfr_le : frontierDist G z ≤ dist z (γ b) := frontierDist_le_dist_of_mem_frontier hfr
  exact (div_le_iff₀ hc_pos).mpr
    ((hfr_le.trans hdist_le).trans hlen_real |>.trans_eq (mul_comm _ _))

/-- In a `c`-quasiconvex space, every proper frontier `b`-uniform domain is `Metric.IsUniformDomain`
with constant `c * b`. -/
theorem IsFrontierUniformDomain.isUniformDomain {c b : ℝ} (hq : IsQuasiconvexSpace X c)
    {G : Set X} (hG : IsProperDomain G) (hunif : IsFrontierUniformDomain G b) :
    Metric.IsUniformDomain G (c * b) := by
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  obtain ⟨hb, hex⟩ := isFrontierUniformDomain_iff.mp hunif
  refine isUniformDomain_iff.mpr ⟨one_le_mul_of_one_le_of_one_le hc hb, fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hcone, hlen⟩ := hex x hx y hy
  have hcb_le : b ≤ c * b := le_mul_of_one_le_left (zero_le_one.trans hb) hc
  refine ⟨γ, isUniformCurve_iff.mpr ⟨one_le_mul_of_one_le_of_one_le hc hb, hcone.2.1.isCurveJoining,
    hcone.2.1.mapsTo, hlen.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcb_le dist_nonneg)), fun t ht ↦ ?_⟩⟩
  refine (hcone.2.2 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hfr := frontierDist_le_mul_boundaryDist hq hG (hcone.2.1.mapsTo ht)
  nlinarith [zero_le_one.trans hb]

/-- In a connected space, every proper `Metric.IsUniformDomain` is `b`-quasiconvex. -/
theorem isQuasiconvexSet_of_isUniformDomain [ConnectedSpace X] {G : Set X} {b : ℝ}
    (hG : IsProperDomain G) (h : Metric.IsUniformDomain G b) : IsQuasiconvexSet G b :=
  (IsUniformDomain.isFrontierUniformDomain hG.isOpen hG.frontier_nonempty h).isQuasiconvexSet

end FrontierBoundaryBridges

/-! ### 2. Curve Arc-Length Variation, First-Hitting, and Two-Cut Partitions -/

section CurvePartitions

variable {X : Type*} [PseudoMetricSpace X]

/-- Subcurve arc-length formula `(eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal` for
`0 ≤ a ≤ b ≤ 1`. -/
theorem toReal_eVariationOn_affineSubcurve {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal =
      variationOnFromTo γ (Icc 0 1) 0 b - variationOnFromTo γ (Icc 0 1) 0 a := by
  rw [hγ.toReal_eVariationOn_affineSubcurve_eq ha hb, min_eq_left hab, max_eq_right hab]

/-- Additivity of real arc-length along `[a, b]` and `[b, c]` when `0 ≤ a ≤ b ≤ c ≤ 1`. -/
theorem toReal_eVariationOn_affineSubcurve_add {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (eVariationOn (affineSubcurve γ a c) (Icc 0 1)).toReal =
      (eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal +
        (eVariationOn (affineSubcurve γ b c) (Icc 0 1)).toReal := by
  rw [toReal_eVariationOn_affineSubcurve hγ ha hc (hab.trans hbc),
    toReal_eVariationOn_affineSubcurve hγ ha hb hab,
    toReal_eVariationOn_affineSubcurve hγ hb hc hbc]
  ring

/-- Arc length from `a` to `t` is monotone in `t ∈ [a, b]`. -/
theorem toReal_eVariationOn_affineSubcurve_mono_right {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a 1) (ht₂ : t₂ ∈ Icc a 1)
    (h12 : t₁ ≤ t₂) :
    (eVariationOn (affineSubcurve γ a t₁) (Icc 0 1)).toReal ≤
      (eVariationOn (affineSubcurve γ a t₂) (Icc 0 1)).toReal := by
  have ht₁01 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ht₁.1, ht₁.2⟩
  have ht₂01 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ht₂.1, ht₂.2⟩
  rw [toReal_eVariationOn_affineSubcurve hγ ha ht₁01 ht₁.1,
    toReal_eVariationOn_affineSubcurve hγ ha ht₂01 ht₂.1]
  exact sub_le_sub_right (hγ.monotoneOn_variationOnFromTo ht₁01 ht₂01 h12) _

/-- Continuity of `t ↦ (eVariationOn (affineSubcurve γ a t) (Icc 0 1)).toReal` on `[a, b]`. -/
theorem continuousOn_toReal_eVariationOn_left {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ (eVariationOn (affineSubcurve γ a t) (Icc 0 1)).toReal) (Icc a b) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hcont : ContinuousOn (fun t ↦ variationOnFromTo γ (Icc 0 1) 0 t -
      variationOnFromTo γ (Icc 0 1) 0 a) (Icc a b) :=
    (hγ.continuousOn_variationOnFromTo.mono hsub).sub continuousOn_const
  exact hcont.congr fun t ht ↦ toReal_eVariationOn_affineSubcurve hγ ha (hsub ht) ht.1

/-- Continuity of `t ↦ (eVariationOn (affineSubcurve γ t b) (Icc 0 1)).toReal` on `[a, b]`. -/
theorem continuousOn_toReal_eVariationOn_right {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ (eVariationOn (affineSubcurve γ t b) (Icc 0 1)).toReal) (Icc a b) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hcont : ContinuousOn (fun t ↦ variationOnFromTo γ (Icc 0 1) 0 b -
      variationOnFromTo γ (Icc 0 1) 0 t) (Icc a b) :=
    continuousOn_const.sub (hγ.continuousOn_variationOnFromTo.mono hsub)
  exact hcont.congr fun t ht ↦ toReal_eVariationOn_affineSubcurve hγ (hsub ht) hb ht.2

/-- Endpoints distance is bounded by the subcurve arc length. -/
theorem dist_le_toReal_eVariationOn_affineSubcurve {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    dist (γ a) (γ b) ≤ (eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal := by
  have hsub := hγ.affineSubcurve ha hb
  have hed : edist (affineSubcurve γ a b 0) (affineSubcurve γ a b 1) ≤
      eVariationOn (affineSubcurve γ a b) (Icc 0 1) :=
    eVariationOn.edist_le _ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [affineSubcurve_apply, affineSubcurve_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, edist_dist] at hed
  exact (ENNReal.ofReal_le_iff_le_toReal hsub.2).mp hed

/-- Diameter of `γ '' Icc a b` is bounded by the subcurve arc length for `0 ≤ a ≤ b ≤ 1`. -/
theorem diam_image_Icc_le_toReal_eVariationOn {γ : ℝ → X} (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    diam (γ '' Icc a b) ≤ (eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal := by
  refine diam_le_of_forall_dist_le ENNReal.toReal_nonneg ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hv.1, hv.2.trans hb.2⟩
  wlog huv : u ≤ v
  · rw [dist_comm]
    exact this hγ ha hb hab v hv u hu hv01 hu01 (le_of_not_ge huv)
  refine (dist_le_toReal_eVariationOn_affineSubcurve hγ hu01 hv01).trans ?_
  rw [toReal_eVariationOn_affineSubcurve hγ hu01 hv01 huv,
    toReal_eVariationOn_affineSubcurve hγ ha hb hab]
  exact sub_le_sub (hγ.monotoneOn_variationOnFromTo hv01 hb hv.2)
    (hγ.monotoneOn_variationOnFromTo ha hu01 hu.1)

/-- Reversal symmetry of subcurve arc length: for `t ∈ [0, 1]`, the reversed curve's prefix
`[0, 1 - t]` has the same arc length as `γ[t, 1]`. -/
theorem toReal_eVariationOn_rev_left {γ : ℝ → X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (eVariationOn (affineSubcurve (affineSubcurve γ 1 0) 0 (1 - t)) (Icc 0 1)).toReal =
      (eVariationOn (affineSubcurve γ t 1) (Icc 0 1)).toReal := by
  have heq : affineSubcurve (affineSubcurve γ 1 0) 0 (1 - t) =
      affineSubcurve (affineSubcurve γ t 1) 1 0 := by
    ext u
    simp only [affineSubcurve_apply, AffineMap.lineMap_apply_ring']
    congr 1
    ring
  rw [heq, eVariationOn_affineSubcurve_eq, eVariationOn_affineSubcurve_eq,
    uIcc_comm 1 0, uIcc_of_le zero_le_one, uIcc_of_le ht.2, eVariationOn_affineSubcurve_eq,
    uIcc_of_le ht.2]

/-- Existence of a point maximizing `frontierDist D (γ t)` along a continuous curve `γ`. -/
theorem exists_isMaxOn_frontierDist {D : Set X} {γ : ℝ → X} (hcont : ContinuousOn γ (Icc 0 1)) :
    ∃ t₀ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, frontierDist D (γ t) ≤ frontierDist D (γ t₀) := by
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hmax⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont).exists_isMaxOn
      ⟨γ 0, mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩⟩ (continuous_frontierDist D).continuousOn
  exact ⟨t₀, ht₀, fun t ht ↦ hmax (mem_image_of_mem γ ht)⟩

/-- First-hitting-time lemma: if `f` is continuous on `[a, b]`, `f a < 0`, and `0 ≤ f s₀` for some
`s₀ ∈ [a, b]`, then `t₁ = sInf {t ∈ [a, b] | 0 ≤ f t}` satisfies `a < t₁ ≤ s₀`, `f t₁ = 0`,
`f t < 0` for all `t ∈ [a, t₁)`, and `f t ≤ 0` for all `t ∈ [a, t₁]`. -/
theorem exists_first_hitting_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b)
    (hfs₀ : 0 ≤ f s₀) :
    ∃ t₁ ∈ Icc a b, a < t₁ ∧ t₁ ≤ s₀ ∧ f t₁ = 0 ∧
      (∀ t ∈ Ico a t₁, f t < 0) ∧ (∀ t ∈ Icc a t₁, f t ≤ 0) := by
  set S : Set ℝ := {t ∈ Icc a b | 0 ≤ f t}
  have hS_ne : S.Nonempty := ⟨s₀, hs₀, hfs₀⟩
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  set t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_le_s₀ : t₁ ≤ s₀ := csInf_le hS_bdd ⟨hs₀, hfs₀⟩
  have hat₁ : a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ ha.not_ge (h ▸ ht₁_mem.2)
  have hlt : ∀ t ∈ Ico a t₁, f t < 0 := fun t ht ↦ by
    by_contra! hge
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hge⟩
    exact ht.2.not_ge (csInf_le hS_bdd htS)
  have hf_le : f t₁ ≤ 0 := by
    let u : ℕ → ℝ := fun n ↦ max a (t₁ - (t₁ - a) / ((n : ℝ) + 2))
    have hu_mem : ∀ n : ℕ, u n ∈ Ico a t₁ := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsub_pos : 0 < (t₁ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hat₁) hn
      have hsub_lt : (t₁ - a) / ((n : ℝ) + 2) < t₁ - a :=
        div_lt_self (sub_pos.mpr hat₁) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨le_max_left _ _, max_lt hat₁ (by linarith)⟩
    have hu_Icc : ∀ n : ℕ, u n ∈ Icc a b := fun n ↦
      ⟨(hu_mem n).1, (hu_mem n).2.le.trans ht₁_mem.1.2⟩
    have hu_tend : Tendsto u atTop (𝓝[Icc a b] t₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ?_ (.of_forall hu_Icc)
      have heq_fn : (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) =
          (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
        ext n; dsimp; rw [one_div, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      have hdiv : Tendsto (fun n : ℕ ↦ (t₁ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          heq_fn ▸ tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
        simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
      have hsub : Tendsto (fun n : ℕ ↦ t₁ - (t₁ - a) / ((n : ℝ) + 2)) atTop (𝓝 t₁) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
      have hmax := (tendsto_const_nhds (x := a)).max hsub
      simpa only [max_eq_right hat₁.le] using hmax
    exact le_of_tendsto ((hf t₁ ht₁_mem.1).tendsto.comp hu_tend)
      (.of_forall fun n ↦ (hlt (u n) (hu_mem n)).le)
  have hf_eq : f t₁ = 0 := le_antisymm hf_le ht₁_mem.2
  have hle : ∀ t ∈ Icc a t₁, f t ≤ 0 := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt_t
    · exact hf_eq.le
    · exact (hlt t ⟨ht.1, hlt_t⟩).le
  exact ⟨t₁, ht₁_mem.1, hat₁, ht₁_le_s₀, hf_eq, hlt, hle⟩

/-- Existence of a parameter `t ∈ [a, b]` achieving any prescribed arc length
`L₀ ∈ [0, len(γ[a, b])]`. -/
theorem exists_param_eVariationOn_eq {γ : ℝ → X} (hγ : IsRectifiableCurve γ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) {L₀ : ℝ} (hL₀0 : 0 ≤ L₀)
    (hL₀ : L₀ ≤ (eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal) :
    ∃ t ∈ Icc a b,
      (eVariationOn (affineSubcurve γ a t) (Icc 0 1)).toReal = L₀ ∧
        (eVariationOn (affineSubcurve γ t b) (Icc 0 1)).toReal =
          (eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal - L₀ := by
  let g : ℝ → ℝ := fun t ↦ (eVariationOn (affineSubcurve γ a t) (Icc 0 1)).toReal
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_toReal_eVariationOn_left hγ ha hb
  have hga : g a = 0 := by simp [g, affineSubcurve_same, eVariationOn.constant_on]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hab hg_cont
    (by dsimp [g] at hga ⊢; rw [hga]; exact ⟨hL₀0, hL₀⟩)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  have hadd := toReal_eVariationOn_affineSubcurve_add hγ ha ht01 hb ht.1 ht.2
  exact ⟨t, ht, hgt, by linarith⟩

/-- Two-cut partition of a rectifiable curve `γ`: when `0 ≤ L₁, 0 ≤ L₂`, and
`L₁ + L₂ < (eVariationOn γ (Icc 0 1)).toReal`, there exist `0 ≤ t₁ < t₂ ≤ 1` cutting off initial
and terminal pieces of lengths `L₁` and `L₂`. -/
theorem exists_two_cut_eVariationOn {γ : ℝ → X} (hγ : IsRectifiableCurve γ) {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hlt : L₁ + L₂ < (eVariationOn γ (Icc 0 1)).toReal) :
    ∃ t₁ t₂ : ℝ, t₁ ∈ Icc (0 : ℝ) 1 ∧ t₂ ∈ Icc (0 : ℝ) 1 ∧ t₁ < t₂ ∧
      (eVariationOn (affineSubcurve γ 0 t₁) (Icc 0 1)).toReal = L₁ ∧
        (eVariationOn (affineSubcurve γ t₂ 1) (Icc 0 1)).toReal = L₂ ∧
          (eVariationOn (affineSubcurve γ t₁ t₂) (Icc 0 1)).toReal =
            (eVariationOn γ (Icc 0 1)).toReal - L₁ - L₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htot : (eVariationOn (affineSubcurve γ 0 1) (Icc 0 1)).toReal =
      (eVariationOn γ (Icc 0 1)).toReal := by rw [affineSubcurve_zero_one]
  set T := (eVariationOn γ (Icc 0 1)).toReal
  obtain ⟨t₁, ht₁, hlen₁, _⟩ :=
    exists_param_eVariationOn_eq hγ h0 h1 zero_le_one hL₁ (by rw [htot]; linarith)
  obtain ⟨t₂, ht₂, hlen₂_left, hlen₂_right⟩ :=
    exists_param_eVariationOn_eq hγ h0 h1 zero_le_one (show 0 ≤ T - L₂ by linarith)
      (by rw [htot]; linarith)
  have ht12 : t₁ < t₂ := by
    by_contra! hle
    have hmono := toReal_eVariationOn_affineSubcurve_mono_right hγ h0 ht₂ ht₁ hle
    linarith
  have hadd := toReal_eVariationOn_affineSubcurve_add hγ ht₁ ht₂ h1 ht12.le ht₂.2
  have h01 := toReal_eVariationOn_affineSubcurve_add hγ h0 ht₁ h1 ht₁.1 ht₁.2
  rw [htot] at hlen₂_right h01
  exact ⟨t₁, t₂, ht₁, ht₂, ht12, hlen₁, by linarith, by linarith⟩

/-- In a connected metric space, for any proper domain `D`, `x ∈ D`, and `1 < κ`, there exists
`w ∈ frontier D` with `dist x w < κ * frontierDist D x`. -/
theorem exists_mem_frontier_dist_lt [ConnectedSpace X] {D : Set X} (hD : IsProperDomain D)
    {x : X} (hx : x ∈ D) {κ : ℝ} (hκ : 1 < κ) :
    ∃ w ∈ frontier D, dist x w < κ * frontierDist D x := by
  have hδ : 0 < frontierDist D x := frontierDist_pos_of_isProperDomain hD hx
  exact (Metric.infDist_lt_iff hD.frontier_nonempty).mp (lt_mul_of_one_lt_left hδ hκ)

/-- Orientation reversal via `affineSubcurve γ 1 0` preserves `ε`-shortness in `MetricSpace`. -/
theorem isShortCurve_symm {Y : Type*} [MetricSpace Y] {G : Set Y} {ε : ℝ} {γ : ℝ → Y} {x y : Y}
    (h : IsShortCurve G ε γ x y) : IsShortCurve G ε (affineSubcurve γ 1 0) y x := by
  obtain ⟨hε, hγ, hlen⟩ := isShortCurve_iff.mp h
  refine isShortCurve_iff.mpr ⟨hε, hγ.symm, ?_⟩
  rwa [qhLength_symm, qhDist_comm G y x]

/-- Assembling `IsConeCurve D A γ x y` from one-sided prefix/suffix estimates around `t₀ : ℝ`. -/
theorem isConeCurve_of_double_side {D : Set X} {A : ℝ} (hA : 1 ≤ A) {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveIn D γ x y) {t₀ : ℝ}
    (hleft : ∀ t ∈ Icc (0 : ℝ) t₀,
      (eVariationOn (affineSubcurve γ 0 t) (Icc 0 1)).toReal ≤ A * frontierDist D (γ t))
    (hright : ∀ t ∈ Icc t₀ 1,
      (eVariationOn (affineSubcurve γ t 1) (Icc 0 1)).toReal ≤ A * frontierDist D (γ t)) :
    IsConeCurve D A γ x y := by
  refine isConeCurve_iff.mpr ⟨hA, hγ, fun t ht ↦ ?_⟩
  have hfin0t : eVariationOn γ (Icc 0 t) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ.boundedVariationOn (eVariationOn.mono γ (Icc_subset_Icc_right ht.2))
  have hfint1 : eVariationOn γ (Icc t 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ.boundedVariationOn (eVariationOn.mono γ (Icc_subset_Icc_left ht.1))
  have heq_left : eVariationOn γ (Icc 0 t) = eVariationOn (affineSubcurve γ 0 t) (Icc 0 1) := by
    rw [eVariationOn_affineSubcurve_eq, uIcc_of_le ht.1]
  have heq_right : eVariationOn γ (Icc t 1) = eVariationOn (affineSubcurve γ t 1) (Icc 0 1) := by
    rw [eVariationOn_affineSubcurve_eq, uIcc_of_le ht.2]
  rcases le_or_gt t t₀ with hle | hgt
  · refine (min_le_left _ _).trans ?_
    rw [← ENNReal.ofReal_toReal hfin0t, heq_left]
    exact ENNReal.ofReal_le_ofReal (hleft t ⟨ht.1, hle⟩)
  · refine (min_le_right _ _).trans ?_
    rw [← ENNReal.ofReal_toReal hfint1, heq_right]
    exact ENNReal.ofReal_le_ofReal (hright t ⟨hgt.le, ht.2⟩)

end CurvePartitions

/-! ### 3. Distortion-Function Inverse and Elementary Exponential/Logarithmic Bounds -/

section DistortionInvAndBounds

/-- Canonical inverse `η⁻¹(y)` on `[0, ∞)` for a distortion function `η : ℝ → ℝ`. -/
@[expose] noncomputable def distortionInv (η : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x ∈ Ici (0 : ℝ) | y ≤ η x}

lemma distortionInv_def (η : ℝ → ℝ) (y : ℝ) :
    distortionInv η y = sInf {x ∈ Ici (0 : ℝ) | y ≤ η x} := rfl

lemma distortionInv_nonneg (η : ℝ → ℝ) (y : ℝ) :
    0 ≤ distortionInv η y := by
  by_cases hne : {x ∈ Ici (0 : ℝ) | y ≤ η x}.Nonempty
  · exact le_csInf hne fun _ hx ↦ hx.1
  · rw [distortionInv_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem distortionInv_zero {η : ℝ → ℝ} (hη : IsDistortionFun η) :
    distortionInv η 0 = 0 := by
  have h0 : (0 : ℝ) ∈ {x ∈ Ici (0 : ℝ) | 0 ≤ η x} := ⟨le_rfl, by rw [hη.2.2.1]⟩
  exact le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ h0) (distortionInv_nonneg η 0)

theorem apply_distortionInv {η : ℝ → ℝ} (hη : IsDistortionFun η) {y : ℝ} (hy : 0 ≤ y) :
    η (distortionInv η y) = y := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hη.2.2.2 y).exists_forall_of_atTop
  have hM_mem : max 0 M ∈ Ici (0 : ℝ) := le_max_left 0 M
  have hy_le : y ≤ η (max 0 M) := hM (max 0 M) (le_max_right 0 M)
  set S := {x ∈ Ici (0 : ℝ) | y ≤ η x}
  have hS_ne : S.Nonempty := ⟨max 0 M, hM_mem, hy_le⟩
  have hS_closed : IsClosed S := hη.1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
  have hmem : distortionInv η y ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hM_mem (hη.1.mono Icc_subset_Ici_self)
    (show y ∈ Icc (η 0) (η (max 0 M)) by rw [hη.2.2.1]; exact ⟨hy, hy_le⟩)
  have hu_le : distortionInv η y ≤ u := csInf_le hS_bdd ⟨hu.1, hu_eq.ge⟩
  have hle : η (distortionInv η y) ≤ y := hu_eq ▸ hη.2.1.monotoneOn hmem.1 hu.1 hu_le
  exact le_antisymm hle hmem.2

theorem distortionInv_apply {η : ℝ → ℝ} (hη : IsDistortionFun η) {x : ℝ} (hx : 0 ≤ x) :
    distortionInv η (η x) = x := by
  have hηx : 0 ≤ η x := hη.nonneg hx
  have heq := apply_distortionInv hη hηx
  have hnn := distortionInv_nonneg η (η x)
  rcases lt_trichotomy (distortionInv η (η x)) x with hlt | he | hgt
  · exact absurd heq (hη.2.1 hnn hx hlt).ne
  · exact he
  · exact absurd heq.symm (hη.2.1 hx hnn hgt).ne

theorem distortionInv_pos {η : ℝ → ℝ} (hη : IsDistortionFun η) {y : ℝ} (hy : 0 < y) :
    0 < distortionInv η y := by
  refine lt_of_le_of_ne (distortionInv_nonneg η y) ?_
  intro h0
  have h := apply_distortionInv hη hy.le
  rw [← h0, hη.2.2.1] at h
  linarith

theorem le_distortionInv_iff {η : ℝ → ℝ} (hη : IsDistortionFun η) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ distortionInv η y ↔ η x ≤ y := by
  constructor
  · intro h
    calc η x ≤ η (distortionInv η y) := hη.2.1.monotoneOn hx (distortionInv_nonneg η y) h
      _ = y := apply_distortionInv hη hy
  · intro h
    rw [← distortionInv_apply hη hx]
    rcases h.eq_or_lt with he | hlt
    · rw [he]
    · by_contra! hgt
      have h1 := hη.2.1 (distortionInv_nonneg η y) (distortionInv_nonneg η (η x)) hgt
      rw [apply_distortionInv hη hy, apply_distortionInv hη (hη.nonneg hx)] at h1
      linarith

theorem distortionInv_le_iff {η : ℝ → ℝ} (hη : IsDistortionFun η) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    distortionInv η y ≤ x ↔ y ≤ η x := by
  constructor
  · intro h
    have h1 := hη.2.1.monotoneOn (distortionInv_nonneg η y) hx h
    rwa [apply_distortionInv hη hy] at h1
  · intro h
    exact csInf_le ⟨0, fun _ hz ↦ hz.1⟩ ⟨hx, h⟩

theorem lt_distortionInv_iff {η : ℝ → ℝ} (hη : IsDistortionFun η) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x < distortionInv η y ↔ η x < y := by
  rw [← not_le, ← not_le, distortionInv_le_iff hη hx hy]

theorem distortionInv_lt_iff {η : ℝ → ℝ} (hη : IsDistortionFun η) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    distortionInv η y < x ↔ y < η x := by
  rw [← not_le, ← not_le, le_distortionInv_iff hη hx hy]

theorem distortionInv_le_self_of_isDistortionHomeo {φ : ℝ → ℝ} (hφ : IsDistortionHomeo φ)
    {y : ℝ} (hy : 0 ≤ y) : distortionInv φ y ≤ y :=
  (distortionInv_le_iff hφ.1 hy hy).mpr (hφ.2 y hy)

/-- Elementary bound `exp u - 1 ≤ exp 1 * u` for `0 ≤ u ≤ 1`. -/
theorem exp_sub_one_le_exp_one_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ Real.exp 1 * u := by
  have hconv : Real.exp (u • (1 : ℝ) + (1 - u) • (0 : ℝ)) ≤
      u * Real.exp 1 + (1 - u) * Real.exp 0 :=
    convexOn_exp.2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) hu0 (sub_nonneg.mpr hu1) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hconv
  linarith

/-- Logarithmic multiplier bound `log (1 + K * x) ≤ K * log (1 + x)` for `1 ≤ K` and `0 ≤ x`. -/
theorem log_one_add_mul_le {K x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) :
    Real.log (1 + K * x) ≤ K * Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ K * Real.log (1 + t) - Real.log (1 + K * t)
  let g' : ℝ → ℝ := fun t ↦ K / (1 + t) - K / (1 + K * t)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hg_cont : ContinuousOn g' (Icc 0 x) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun t ht ↦ by change 1 + t ≠ 0; linarith [ht.1]
    · exact continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun t ht ↦ by change 1 + K * t ≠ 0; nlinarith [ht.1]
  have hderiv : ∀ t ∈ uIcc 0 x, HasDerivAt g (g' t) t := fun t ht ↦ by
    rw [uIcc_of_le hx] at ht
    have h1t : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have hKt : (0 : ℝ) < 1 + K * t := by nlinarith [ht.1]
    have d1 : HasDerivAt (fun s : ℝ ↦ K * Real.log (1 + s)) (K / (1 + t)) t := by
      have hlin := (hasDerivAt_id' t).const_add 1
      simpa only [mul_one_div] using (hlin.log h1t.ne').const_mul K
    have d2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + K * s)) (K / (1 + K * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + K * s) K t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul K).const_add 1
      exact hlin.log hKt.ne'
    exact d1.sub d2
  have hint_ivl : IntervalIntegrable g' volume 0 x := (uIcc_of_le hx ▸ hg_cont).intervalIntegrable
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, g' t := by
    refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    dsimp [g']
    have h1t : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have hle : 1 + t ≤ 1 + K * t := by nlinarith [ht.1]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left hK0 h1t hle)
  dsimp [g] at hint_eq
  simp only [add_zero, mul_zero, Real.log_one, mul_zero, sub_zero] at hint_eq
  linarith

end DistortionInvAndBounds

end Papers.arxiv_1501_07375
