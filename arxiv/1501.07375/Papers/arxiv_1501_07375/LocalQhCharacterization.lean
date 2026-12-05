module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.FqcToLocalQs
public import Papers.arxiv_1501_07375.CurvePartition
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Local Quasihyperbolic Characterization and Normed-Space Domain Primitives

Formalization of Section 5 (`\label{sec-6}`, Lemmas `\label{lem5-1}`, and
`\label{lem5-4}` at `main.tex:1447-1497`) together with the normed-space quasiconvexity,
non-point-cut, and locally John domain properties needed for Väisälä's Theorem B (`\label{ThmB}`,
`main.tex:390-394`) in Y. Li, M. Huang, X. Wang, and Q. Zhou, *On the subinvariance of uniform
domains in metric spaces* (`arXiv:1501.07375`), proved completely under standard Lean axioms.

## Main declarations

- **Non-isolation in proper domains**: `neBot_nhdsWithin_ne_of_isProperDomain`.
- **Section 5 local characterization & FQC bridge**: `lem5_1`, `lem5_3`,
  `lem5_4_isFullyCoarselyQH`, `lem5_4`.
- **Normed-space primitives**: `isQuasiconvexSpace_normedSpace`, `isNonPointCut_of_one_lt_rank`,
  `isLocallyJohnDomain_normedSpace`.

## Source correspondence

Read against `main.tex`:

- `\label{lem5-1}` (`main.tex:1456-1470`): `neBot_nhdsWithin_ne_of_isProperDomain`, `lem5_1`.
- `\label{lem5-3}` (`main.tex:1476-1480`): `lem5_3` (proved directly via 1-dimensional `sSup`
  along `τ`-quasihyperbolic-short curves in `(G, k_G)`).
- `\label{lem5-4}` (`main.tex:1484-1497`): `lem5_4_isFullyCoarselyQH`, `lem5_4`.
- Normed/Banach-space domain properties for `\label{ThmB}` (`main.tex:390-394`, `456-457`,
  `635`): `isQuasiconvexSpace_normedSpace`, `isNonPointCut_of_one_lt_rank`,
  `isLocallyJohnDomain_normedSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Non-Isolation and Lemma `\label{lem5-1}` -/

section LocalLipschitzComparison

variable {X : Type*} [PseudoMetricSpace X]

/-- In a `c`-quasiconvex pseudometric space, every point `x` of a proper domain `G` is
non-isolated in `G`, i.e. `(𝓝[≠] x).NeBot`. -/
theorem neBot_nhdsWithin_ne_of_isProperDomain {c : ℝ} (hqX : IsQuasiconvexSpace X c)
    {G : Set X} (hG : IsProperDomain G) (x : G) : (𝓝[≠] x).NeBot := by
  have : Nonempty X := ⟨x.1⟩
  have : ConnectedSpace X := hqX.connectedSpace
  have hδ : 0 < frontierDist G x.1 := frontierDist_pos_of_isProperDomain hG x.2
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  set α : ℝ := min (1 / 2) (ε / (2 * frontierDist G x.1))
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨z, hzG, hdist⟩ := exists_mem_domain_dist_eq hqX hG x.2 hα0 hα1
  have hz_ne : (⟨z, hzG⟩ : G) ≠ x := by
    intro heq
    have hzx : z = x.1 := congrArg Subtype.val heq
    rw [hzx, dist_self] at hdist
    linarith [mul_pos hα0 hδ]
  refine ⟨⟨z, hzG⟩, hz_ne, ?_⟩
  change dist x.1 z < ε
  rw [hdist]
  have hle : α * frontierDist G x.1 ≤ (ε / (2 * frontierDist G x.1)) * frontierDist G x.1 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
  have hhalf : (ε / (2 * frontierDist G x.1)) * frontierDist G x.1 = ε / 2 := by
    have hδ_ne : frontierDist G x.1 ≠ 0 := hδ.ne'
    field_simp
  linarith

end LocalLipschitzComparison

section Lemma51

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Lemma `\label{lem5-1}` (`main.tex:1456-1470`): for proper domains `G ⊊ X`, `G' ⊊ Y` in
`c`- and `c'`-quasiconvex metric spaces and a continuous map `f : G → G'`, the local Euclidean and
quasihyperbolic Lipschitz constants at `x : G` are comparable up to `6 * c` and `6 * c'` times
`frontierDist G x.1 / frontierDist G' (f x).1`. -/
theorem lem5_1 {c c' : ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c')
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (f : G → G') (hf : Continuous f) (x : G) :
    (upperLocalLip f x *
        ENNReal.ofReal (frontierDist G x.1 / (6 * c * frontierDist G' (f x).1)) ≤
          upperQhLip G G' f x ∧
      upperQhLip G G' f x ≤
        ENNReal.ofReal (6 * c' * frontierDist G x.1 / frontierDist G' (f x).1) *
          upperLocalLip f x) ∧
    (lowerLocalLip f x *
        ENNReal.ofReal (frontierDist G x.1 / (6 * c * frontierDist G' (f x).1)) ≤
          lowerQhLip G G' f x ∧
      lowerQhLip G G' f x ≤
        ENNReal.ofReal (6 * c' * frontierDist G x.1 / frontierDist G' (f x).1) *
          lowerLocalLip f x) := by
  have : Nonempty X := ⟨x.1⟩
  have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨(f x).1⟩
  have : ConnectedSpace Y := hqY.connectedSpace
  have : (𝓝[≠] x).NeBot := neBot_nhdsWithin_ne_of_isProperDomain hqX hG x
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hc' : 1 ≤ c' := (isQuasiconvexSpace_iff.mp hqY).1
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hc'_pos : 0 < c' := zero_lt_one.trans_le hc'
  set δ := frontierDist G x.1
  set δ' := frontierDist G' (f x).1
  have hδ : 0 < δ := frontierDist_pos_of_isProperDomain hG x.2
  have hδ' : 0 < δ' := frontierDist_pos_of_isProperDomain hG' (f x).2
  set a := ENNReal.ofReal (δ / (6 * c * δ'))
  set b := ENNReal.ofReal (6 * c' * δ / δ')
  have hx_ev : ∀ᶠ y : G in 𝓝[≠] x, dist y.1 x.1 ≤ δ / (3 * c) := by
    have htend : Tendsto (fun y : G ↦ dist y.1 x.1) (𝓝[≠] x) (𝓝 0) := by
      have h0 : dist x.1 x.1 = 0 := dist_self x.1
      exact h0 ▸ ((continuous_subtype_val.dist continuous_const).tendsto x).mono_left
        nhdsWithin_le_nhds
    filter_upwards [htend (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / (3 * c)))] with _ h
    exact le_of_lt h
  have hfx_ev : ∀ᶠ y : G in 𝓝[≠] x, dist (f y).1 (f x).1 ≤ δ' / (3 * c') := by
    have htend : Tendsto (fun y : G ↦ dist (f y).1 (f x).1) (𝓝[≠] x) (𝓝 0) := by
      have h0 : dist (f x).1 (f x).1 = 0 := dist_self (f x).1
      exact h0 ▸ (((continuous_subtype_val.comp hf).dist continuous_const).tendsto x).mono_left
        nhdsWithin_le_nhds
    filter_upwards [htend (Iio_mem_nhds (by positivity : (0 : ℝ) < δ' / (3 * c')))] with _ h
    exact le_of_lt h
  have hne_ev : ∀ᶠ y : G in 𝓝[≠] x, y ≠ x := eventually_nhdsWithin_of_forall fun _ hy ↦ hy
  have hpt : ∀ᶠ y : G in 𝓝[≠] x,
      (edist (f y) (f x) / edist y x) * a ≤
        ENNReal.ofReal (qhDist G' (f x).1 (f y).1) / ENNReal.ofReal (qhDist G x.1 y.1) ∧
      ENNReal.ofReal (qhDist G' (f x).1 (f y).1) / ENNReal.ofReal (qhDist G x.1 y.1) ≤
        b * (edist (f y) (f x) / edist y x) := by
    filter_upwards [hx_ev, hfx_ev, hne_ev] with y hy_dist hfy_dist hyx
    set d := dist y.1 x.1
    set d' := dist (f y).1 (f x).1
    set k := qhDist G x.1 y.1
    set k' := qhDist G' (f x).1 (f y).1
    have hd_pos : 0 < d := dist_pos.mpr (Subtype.coe_ne_coe.mpr hyx)
    have hxy_le : dist x.1 y.1 ≤ δ / (3 * c) := by rw [dist_comm]; exact hy_dist
    have hfx_le : dist (f x).1 (f y).1 ≤ δ' / (3 * c') := by rw [dist_comm]; exact hfy_dist
    obtain ⟨hkl, hku⟩ := ll_11_lt hqX hG x.2 y.2 (Subtype.coe_ne_coe.mpr hyx).symm
      (Or.inl hxy_le)
    obtain ⟨hk'l, hk'u⟩ := ll_11_le hqY hG' (f x).2 (f y).2 (Or.inl hfx_le)
    rw [dist_comm x.1 y.1] at hkl hku
    rw [dist_comm (f x).1 (f y).1] at hk'l hk'u
    have hk_pos : 0 < k := lt_trans (by positivity) hkl
    have hk'_nonneg : 0 ≤ k' := qhDist_nonneg G' (f x).1 (f y).1
    have hed_eq : edist (f y) (f x) / edist y x = ENNReal.ofReal (d' / d) := by
      rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist,
        ENNReal.ofReal_div_of_pos hd_pos]
    have hqh_eq : ENNReal.ofReal k' / ENNReal.ofReal k = ENNReal.ofReal (k' / k) :=
      (ENNReal.ofReal_div_of_pos hk_pos).symm
    rw [hed_eq, hqh_eq]
    constructor
    · rw [← ENNReal.ofReal_mul (div_nonneg dist_nonneg hd_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd'_le : d' ≤ 2 * δ' * k' := by
        have h1 : d' / δ' ≤ 2 * k' := by linarith
        exact ((div_le_iff₀ hδ').mp h1).trans_eq (by ring)
      have hmul_le : (d' / d) * (δ / (6 * c * δ')) ≤ k' / (3 * c * (d / δ)) := by
        have h1 : (d' / d) * (δ / (6 * c * δ')) ≤ ((2 * δ' * k') / d) * (δ / (6 * c * δ')) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd'_le hd_pos.le)
            (by positivity)
        have h2 : ((2 * δ' * k') / d) * (δ / (6 * c * δ')) = k' / (3 * c * (d / δ)) := by
          have hδ_ne : δ ≠ 0 := hδ.ne'
          have hδ'_ne : δ' ≠ 0 := hδ'.ne'
          have hc_ne : c ≠ 0 := hc_pos.ne'
          have hd_ne : d ≠ 0 := hd_pos.ne'
          field_simp
          ring
        exact h1.trans_eq h2
      exact hmul_le.trans (div_le_div_of_nonneg_left hk'_nonneg hk_pos hku.le)
    · rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * c' * δ / δ')]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv_le : k' / k ≤ (3 * c' * (d' / δ')) / ((1 / 2) * (d / δ)) :=
        div_le_div₀ (by positivity) hk'u (by positivity) hkl.le
      have heq : (3 * c' * (d' / δ')) / ((1 / 2) * (d / δ)) = (6 * c' * δ / δ') * (d' / d) := by
        have hδ_ne : δ ≠ 0 := hδ.ne'
        have hδ'_ne : δ' ≠ 0 := hδ'.ne'
        have hd_ne : d ≠ 0 := hd_pos.ne'
        field_simp
        ring
      exact hdiv_le.trans_eq heq
  have hpt₁ : ∀ᶠ y : G in 𝓝[≠] x,
      (edist (f y) (f x) / edist y x) * a ≤
        ENNReal.ofReal (qhDist G' (f x).1 (f y).1) / ENNReal.ofReal (qhDist G x.1 y.1) :=
    hpt.mono fun _ h ↦ h.1
  have hpt₂ : ∀ᶠ y : G in 𝓝[≠] x,
      ENNReal.ofReal (qhDist G' (f x).1 (f y).1) / ENNReal.ofReal (qhDist G x.1 y.1) ≤
        b * (edist (f y) (f x) / edist y x) :=
    hpt.mono fun _ h ↦ h.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc upperLocalLip f x * a
        = a * upperLocalLip f x := mul_comm _ _
      _ = limsup (fun y : G ↦ (edist (f y) (f x) / edist y x) * a) (𝓝[≠] x) :=
          (ENNReal.limsup_mul_const_of_ne_top ENNReal.ofReal_ne_top).symm
      _ ≤ upperQhLip G G' f x := limsup_le_limsup hpt₁
  · calc upperQhLip G G' f x
        ≤ limsup (fun y : G ↦ b * (edist (f y) (f x) / edist y x)) (𝓝[≠] x) :=
          limsup_le_limsup hpt₂
      _ = b * upperLocalLip f x := ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
  · calc lowerLocalLip f x * a
        = a * lowerLocalLip f x := mul_comm _ _
      _ = liminf (fun y : G ↦ (edist (f y) (f x) / edist y x) * a) (𝓝[≠] x) :=
          (ENNReal.liminf_mul_const_of_ne_top ENNReal.ofReal_ne_top).symm
      _ ≤ lowerQhLip G G' f x := liminf_le_liminf hpt₁
  · calc lowerQhLip G G' f x
        ≤ liminf (fun y : G ↦ b * (edist (f y) (f x) / edist y x)) (𝓝[≠] x) :=
          liminf_le_liminf hpt₂
      _ = b * lowerLocalLip f x := ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top

end Lemma51

/-! ### 2. Local Quasihyperbolic Characterization -/

section Lemma53

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma continuousOn_toReal_qhLength_affineSubcurve [ConnectedSpace X] {D : Set X}
    (hD : IsProperDomain D) {γ : ℝ → X} {x y : X} (hγ : IsRectifiableCurveIn D γ x y) :
    ContinuousOn (fun t : ℝ ↦ (qhLength D (affineSubcurve γ 0 t)).toReal) (Icc 0 1) := by
  have hrect := hγ.toIsRectifiableCurve
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨_, ⟨t_m, ht_m, rfl⟩, hmin⟩ :=
    (isCompact_Icc.image_of_continuousOn hrect.1).exists_isMinOn
      ⟨γ 0, mem_image_of_mem γ h0⟩ (continuous_frontierDist D).continuousOn
  set δ_m := frontierDist D (γ t_m)
  have hδ_m : 0 < δ_m := frontierDist_pos_of_isProperDomain hD (hγ.mapsTo ht_m)
  set v : ℝ → ℝ := fun t ↦ (qhLength D (affineSubcurve γ 0 t)).toReal
  set var : ℝ → ℝ := variationOnFromTo γ (Icc 0 1) 0
  have hdiff_le : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      v b - v a ≤ δ_m⁻¹ * (var b - var a) := by
    intro a ha b hb hab
    have hadd := qhLength_affineSubcurve_add D hrect h0 ha hb ha.1 hab
    have hfin0a := qhLength_ne_top hD (hγ.subcurve h0 ha)
    have hfinab := qhLength_ne_top hD (hγ.subcurve ha hb)
    dsimp [v]
    rw [hadd, ENNReal.toReal_add hfin0a hfinab, add_sub_cancel_left]
    have hle_lint : qhLength D (affineSubcurve γ a b) ≤
        ENNReal.ofReal (δ_m⁻¹ * (var b - var a)) := by
      rw [qhLength_affineSubcurve_eq hrect ha hb, min_eq_left hab, max_eq_right hab]
      calc ∫⁻ s in Icc (var a) (var b), qhDensity D (naturalParameterization γ (Icc 0 1) 0 s)
          ≤ ∫⁻ _ in Icc (var a) (var b), ENNReal.ofReal δ_m⁻¹ := by
              refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
              have hs_full : s ∈ Icc 0 (eVariationOn γ (Icc 0 1)).toReal := by
                have ha_ge := hrect.monotoneOn_variationOnFromTo h0 ha ha.1
                have hb_le := hrect.monotoneOn_variationOnFromTo hb ⟨zero_le_one, le_rfl⟩ hb.2
                rw [variationOnFromTo.self] at ha_ge
                rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self] at hb_le
                exact ⟨ha_ge.trans hs.1, hs.2.trans hb_le⟩
              obtain ⟨u, hu, rfl⟩ : s ∈ var '' Icc 0 1 := by
                rwa [hrect.image_variationOnFromTo_Icc]
              rw [hrect.naturalParameterization_variationOnFromTo hu, qhDensity_def]
              exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ_m (hmin (mem_image_of_mem γ hu)))
        _ = ENNReal.ofReal (δ_m⁻¹ * (var b - var a)) := by
              rw [setLIntegral_const, Real.volume_Icc,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_m.le)]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (inv_nonneg.mpr hδ_m.le)
      (sub_nonneg.mpr (hrect.monotoneOn_variationOnFromTo ha hb hab))) hle_lint
  have hmono_v : MonotoneOn v (Icc 0 1) := fun a ha b hb hab ↦ by
    dsimp [v]
    rw [qhLength_affineSubcurve_add D hrect h0 ha hb ha.1 hab,
      ENNReal.toReal_add (qhLength_ne_top hD (hγ.subcurve h0 ha))
        (qhLength_ne_top hD (hγ.subcurve ha hb))]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hlip_v : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |v b - v a| ≤ δ_m⁻¹ * |var b - var a| := by
    intro a ha b hb
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono_v ha hb hab)),
        abs_of_nonneg (sub_nonneg.mpr (hrect.monotoneOn_variationOnFromTo ha hb hab))]
      exact hdiff_le a ha b hb hab
    · rw [abs_sub_comm (v b), abs_sub_comm (var b),
        abs_of_nonneg (sub_nonneg.mpr (hmono_v hb ha hba)),
        abs_of_nonneg (sub_nonneg.mpr (hrect.monotoneOn_variationOnFromTo hb ha hba))]
      exact hdiff_le b hb a ha hba
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  obtain ⟨δ, hδ, hvar⟩ := Metric.continuousOn_iff.mp
    hrect.continuousOn_variationOnFromTo a ha (ε * δ_m) (mul_pos hε hδ_m)
  refine ⟨δ, hδ, fun b hb hdist ↦ ?_⟩
  have hvar_lt : |var b - var a| < ε * δ_m := by simpa only [Real.dist_eq] using hvar b hb hdist
  rw [Real.dist_eq]
  calc |v b - v a| ≤ δ_m⁻¹ * |var b - var a| := hlip_v a ha b hb
    _ < δ_m⁻¹ * (ε * δ_m) := mul_lt_mul_of_pos_left hvar_lt (inv_pos.mpr hδ_m)
    _ = ε := by field_simp

private lemma qhDist_le_of_upperQhLip_le {c c' : ℝ} (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c') {G : Set X} {G' : Set Y} (hG : IsProperDomain G)
    (hG' : IsProperDomain G') {g : G → G'} (hg : Continuous g) {M : ℝ} (hM : 0 < M)
    (hupp : ∀ x : G, upperQhLip G G' g x ≤ ENNReal.ofReal M) (x y : G) :
    qhDist G' (g x).1 (g y).1 ≤ M * qhDist G x.1 y.1 := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  have : Nonempty X := ⟨x.1⟩
  have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨(g x).1⟩
  have : ConnectedSpace Y := hqY.connectedSpace
  have hstep : ∀ τ : ℝ, 1 < τ →
      qhDist G' (g x).1 (g y).1 ≤ τ * M * (τ * qhDist G x.1 y.1) := fun τ hτ ↦ by
    obtain ⟨γ, hγ, hlen, hsub⟩ := exists_qhLength_lt hqX hG x.2 y.2
      (Subtype.coe_ne_coe.mpr hne) hτ
    have hrect := hγ.toIsRectifiableCurve
    set q : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
    have hq_mem : ∀ t : ℝ, q t ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hq_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → q t = t := fun ht ↦ by
      dsimp [q]; rw [min_eq_right ht.2, max_eq_right ht.1]
    set γG : ℝ → G := fun t ↦ ⟨γ (q t), hγ.mapsTo (hq_mem t)⟩
    have hγG_cont : Continuous γG :=
      Continuous.subtype_mk (hγ.1.continuousOn.comp_continuous (by fun_prop) hq_mem) _
    set gv : ℝ → ℝ := fun t ↦ qhDist G' (g x).1 (g (γG t)).1
    have hgv_cont : Continuous gv :=
      (continuous_qhDist_subtype hqY hG').comp (continuous_const.prodMk (hg.comp hγG_cont))
    set v : ℝ → ℝ := fun t ↦ (qhLength G (affineSubcurve γ 0 t)).toReal
    have hv_cont : ContinuousOn v (Icc 0 1) := continuousOn_toReal_qhLength_affineSubcurve hG hγ
    set M' : ℝ := τ * M
    have hM'_lt : M < M' := lt_mul_of_one_lt_left hM hτ
    have hM'_pos : 0 < M' := hM.trans hM'_lt
    set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | gv t ≤ M' * v t}
    have h0_S : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      have hq0 : q 0 = 0 := hq_eq ⟨le_rfl, zero_le_one⟩
      have hγG0 : γG 0 = x := Subtype.ext (by simp [γG, hq0, hγ.1.source])
      have hv0 : v 0 = 0 := by simp [v]
      simp [gv, hγG0, hv0]
    have hS_eq : S = Icc (0 : ℝ) 1 ∩ (fun t ↦ gv t - M' * v t) ⁻¹' Iic 0 := by
      ext t; simp [S]
    have hS_closed : IsClosed S := by
      rw [hS_eq]
      exact (hgv_cont.continuousOn.sub
        (continuousOn_const.mul hv_cont)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    set s := sSup S
    have hs_mem : s ∈ S := hS_closed.csSup_mem ⟨0, h0_S⟩ hS_bdd
    have hs_one : s = 1 := by
      by_contra hne_one
      have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.1.2 hne_one
      set z : G := γG s
      have hz_eq : z.1 = γ s := by simp [z, γG, hq_eq hs_mem.1]
      have hupp_z : upperQhLip G G' g z < ENNReal.ofReal M' :=
        (hupp z).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hM'_pos).mpr hM'_lt)
      have hev_lt : ∀ᶠ w : G in 𝓝[≠] z,
          ENNReal.ofReal (qhDist G' (g z).1 (g w).1) /
            ENNReal.ofReal (qhDist G z.1 w.1) < ENNReal.ofReal M' :=
        eventually_lt_of_limsup_lt hupp_z
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_lt
      have hball_le : ∀ w : G, dist w.1 z.1 < r →
          qhDist G' (g z).1 (g w).1 ≤ M' * qhDist G z.1 w.1 := fun w hw ↦ by
        rcases eq_or_ne w z with rfl | hwz
        · simp
        · have hlt : ENNReal.ofReal (qhDist G' (g z).1 (g w).1) /
              ENNReal.ofReal (qhDist G z.1 w.1) < ENNReal.ofReal M' := hball ⟨hw, hwz⟩
          have hk_pos : 0 < qhDist G z.1 w.1 :=
            qhDist_pos_of_ne hqX hG z.2 w.2 (Subtype.coe_ne_coe.mpr hwz).symm
          rw [← ENNReal.ofReal_div_of_pos hk_pos,
            ENNReal.ofReal_lt_ofReal_iff hM'_pos] at hlt
          exact ((div_lt_iff₀ hk_pos).mp hlt).le
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hγG_cont.continuousAt (x := s)) r hr
      set t : ℝ := min 1 (s + δ / 2)
      have hst : s < t := lt_min hs_lt (by linarith)
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨hs_mem.1.1.trans hst.le, min_le_left _ _⟩
      have ht_dist : dist (γG t).1 z.1 < r := by
        change dist (γG t) (γG s) < r
        apply hδ_ball
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
        linarith [min_le_right 1 (s + δ / 2)]
      have hloc := hball_le (γG t) ht_dist
      have hadd := qhLength_affineSubcurve_add G hrect ⟨le_rfl, zero_le_one⟩ hs_mem.1 ht_mem
        hs_mem.1.1 hst.le
      have hfin0s := qhLength_ne_top hG (hγ.subcurve ⟨le_rfl, zero_le_one⟩ hs_mem.1)
      have hfinst := qhLength_ne_top hG (hγ.subcurve hs_mem.1 ht_mem)
      have hv_sub : (qhLength G (affineSubcurve γ s t)).toReal = v t - v s := by
        dsimp [v]
        rw [hadd, ENNReal.toReal_add hfin0s hfinst]
        ring
      have hk_st : qhDist G z.1 (γG t).1 ≤ v t - v s := by
        have ht_eq : (γG t).1 = γ t := by simp [γG, hq_eq ht_mem]
        rw [hz_eq, ht_eq, ← hv_sub]
        exact hsub s hs_mem.1 t ht_mem hst.le
      have hgv_t : gv t ≤ M' * v t := calc
        gv t ≤ gv s + qhDist G' (g z).1 (g (γG t)).1 :=
          qhDist_triangle hqY hG' (g x).2 (g z).2 (g (γG t)).2
        _ ≤ M' * v s + M' * qhDist G z.1 (γG t).1 := add_le_add hs_mem.2 hloc
        _ ≤ M' * v s + M' * (v t - v s) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hk_st hM'_pos.le)
        _ = M' * v t := by ring
      exact hst.not_ge (le_csSup hS_bdd ⟨ht_mem, hgv_t⟩)
    have h1_S : (1 : ℝ) ∈ S := hs_one ▸ hs_mem
    have hq1 : q 1 = 1 := hq_eq ⟨zero_le_one, le_rfl⟩
    have hγG1 : γG 1 = y := Subtype.ext (by simp [γG, hq1, hγ.1.target])
    have hv1 : v 1 ≤ τ * qhDist G x.1 y.1 := by
      dsimp [v]
      rw [affineSubcurve_zero_one]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (zero_le_one.trans hτ.le)
        (qhDist_nonneg G x.1 y.1)) hlen
    calc qhDist G' (g x).1 (g y).1 = gv 1 := by simp [gv, hγG1]
      _ ≤ M' * v 1 := h1_S.2
      _ ≤ M' * (τ * qhDist G x.1 y.1) := mul_le_mul_of_nonneg_left hv1 hM'_pos.le
      _ = τ * M * (τ * qhDist G x.1 y.1) := rfl
  let u : ℕ → ℝ :=
    fun n ↦ (1 + 1 / ((n : ℝ) + 1)) * M * ((1 + 1 / ((n : ℝ) + 1)) * qhDist G x.1 y.1)
  have hu_tend : Tendsto u atTop (𝓝 (M * qhDist G x.1 y.1)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_mul] using
      (h1.mul (tendsto_const_nhds (x := M))).mul
        (h1.mul (tendsto_const_nhds (x := qhDist G x.1 y.1)))
  exact ge_of_tendsto hu_tend (Eventually.of_forall fun n ↦
    hstep (1 + 1 / ((n : ℝ) + 1)) (lt_add_of_pos_right 1 (by positivity)))

private lemma upperQhLip_symm_le_of_le_lowerQhLip {c c' : ℝ} (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c') {G : Set X} {G' : Set Y} (hG : IsProperDomain G)
    (hG' : IsProperDomain G') (f : G ≃ₜ G') {M : ℝ} (hM : 0 < M)
    (hlow : ∀ x : G, ENNReal.ofReal M⁻¹ ≤ lowerQhLip G G' f x) (x' : G') :
    upperQhLip G' G f.symm x' ≤ ENNReal.ofReal M := by
  have : Nonempty X := ⟨(f.symm x').1⟩
  have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'.1⟩
  have : ConnectedSpace Y := hqY.connectedSpace
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set M₁ : ℝ := M + (ε : ℝ)
  have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hM₁_pos : 0 < M₁ := add_pos hM hε_pos
  have hlt_inv : M₁⁻¹ < M⁻¹ := inv_strictAnti₀ hM (by linarith)
  have hlt_enn : ENNReal.ofReal M₁⁻¹ < lowerQhLip G G' f (f.symm x') :=
    ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hM)).mpr hlt_inv).trans_le (hlow (f.symm x'))
  have hev_y : ∀ᶠ y : G in 𝓝[≠] (f.symm x'),
      ENNReal.ofReal M₁⁻¹ <
        ENNReal.ofReal (qhDist G' (f (f.symm x')).1 (f y).1) /
          ENNReal.ofReal (qhDist G (f.symm x').1 y.1) :=
    eventually_lt_of_lt_liminf hlt_enn
  have htend : Tendsto f.symm (𝓝[≠] x') (𝓝[≠] (f.symm x')) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f.symm
      ((f.symm.continuous.tendsto x').mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hy' h ↦
        hy' (f.symm.injective (mem_singleton_iff.mp h)))
  have hev_y' : ∀ᶠ y' : G' in 𝓝[≠] x',
      ENNReal.ofReal (qhDist G (f.symm x').1 (f.symm y').1) /
        ENNReal.ofReal (qhDist G' x'.1 y'.1) ≤ ENNReal.ofReal M₁ := by
    filter_upwards [htend hev_y, eventually_nhdsWithin_of_forall fun _ hy' ↦ hy'] with y' hlt hy'
    change ENNReal.ofReal M₁⁻¹ <
      ENNReal.ofReal (qhDist G' (f (f.symm x')).1 (f (f.symm y')).1) /
        ENNReal.ofReal (qhDist G (f.symm x').1 (f.symm y').1) at hlt
    have hy_ne : f.symm y' ≠ f.symm x' := f.symm.injective.ne hy'
    have hk_pos : 0 < qhDist G (f.symm x').1 (f.symm y').1 :=
      qhDist_pos_of_ne hqX hG (f.symm x').2 (f.symm y').2 (Subtype.coe_ne_coe.mpr hy_ne).symm
    have hk'_pos : 0 < qhDist G' x'.1 y'.1 :=
      qhDist_pos_of_ne hqY hG' x'.2 y'.2 (Subtype.coe_ne_coe.mpr hy').symm
    simp only [f.apply_symm_apply] at hlt
    rw [← ENNReal.ofReal_div_of_pos hk_pos,
      ENNReal.ofReal_lt_ofReal_iff (div_pos hk'_pos hk_pos)] at hlt
    have hdiv_lt : qhDist G (f.symm x').1 (f.symm y').1 / qhDist G' x'.1 y'.1 < M₁ := by
      have hmul : M₁⁻¹ * qhDist G (f.symm x').1 (f.symm y').1 < qhDist G' x'.1 y'.1 :=
        (lt_div_iff₀ hk_pos).mp hlt
      rw [div_lt_iff₀ hk'_pos]
      calc qhDist G (f.symm x').1 (f.symm y').1
          = M₁ * (M₁⁻¹ * qhDist G (f.symm x').1 (f.symm y').1) := by
              have hne : M₁ ≠ 0 := hM₁_pos.ne'
              field_simp
        _ < M₁ * qhDist G' x'.1 y'.1 := mul_lt_mul_of_pos_left hmul hM₁_pos
    rw [← ENNReal.ofReal_div_of_pos hk'_pos]
    exact ENNReal.ofReal_le_ofReal hdiv_lt.le
  calc upperQhLip G' G f.symm x' ≤ ENNReal.ofReal M₁ := limsup_le_of_le (h := hev_y')
    _ = ENNReal.ofReal M + ↑ε := by
        rw [ENNReal.ofReal_add hM.le hε_pos.le, ENNReal.ofReal_coe_nnreal]

/-- Lemma `\label{lem5-3}` (`main.tex:1476-1480`): a homeomorphism `f : G ≃ₜ G'` between proper
domains of quasiconvex metric spaces is `M`-quasihyperbolic if and only if `1 ≤ M` and
`M⁻¹ ≤ l_{k_G}(x, f) ≤ L_{k_G}(x, f) ≤ M` for all `x : G`. -/
theorem lem5_3 {c c' : ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c')
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (f : G ≃ₜ G') (M : ℝ) :
    IsQuasihyperbolicMap M f ↔
      1 ≤ M ∧ ∀ x : G,
        ENNReal.ofReal M⁻¹ ≤ lowerQhLip G G' f x ∧ upperQhLip G G' f x ≤ ENNReal.ofReal M := by
  constructor
  · intro hf
    rw [isQuasihyperbolicMap_iff, isCoarselyQH_iff] at hf
    obtain ⟨hM, -, hqh⟩ := hf
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    refine ⟨hM, fun x ↦ ?_⟩
    have : Nonempty X := ⟨x.1⟩
    have : ConnectedSpace X := hqX.connectedSpace
    have : (𝓝[≠] x).NeBot := neBot_nhdsWithin_ne_of_isProperDomain hqX hG x
    have hpt : ∀ᶠ y : G in 𝓝[≠] x,
        ENNReal.ofReal M⁻¹ ≤
          ENNReal.ofReal (qhDist G' (f x).1 (f y).1) / ENNReal.ofReal (qhDist G x.1 y.1) ∧
        ENNReal.ofReal (qhDist G' (f x).1 (f y).1) / ENNReal.ofReal (qhDist G x.1 y.1) ≤
          ENNReal.ofReal M := by
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hy ↦ hy] with y hyx
      have hk_pos : 0 < qhDist G x.1 y.1 :=
        qhDist_pos_of_ne hqX hG x.2 y.2 (Subtype.coe_ne_coe.mpr hyx).symm
      obtain ⟨hlow, hupp⟩ := hqh x y
      simp only [sub_zero, add_zero] at hlow hupp
      rw [← ENNReal.ofReal_div_of_pos hk_pos]
      refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
      · rw [inv_eq_one_div, div_le_div_iff₀ hM_pos hk_pos]
        have h1 := (div_le_iff₀ hM_pos).mp hlow
        linarith
      · exact (div_le_iff₀ hk_pos).mpr (by linarith)
    exact ⟨le_liminf_of_le (h := hpt.mono fun _ h ↦ h.1),
      limsup_le_of_le (h := hpt.mono fun _ h ↦ h.2)⟩
  · rintro ⟨hM, hlip⟩
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    rw [isQuasihyperbolicMap_iff, isCoarselyQH_iff]
    refine ⟨hM, le_rfl, fun x y ↦ ?_⟩
    have hupp_f := qhDist_le_of_upperQhLip_le hqX hqY hG hG' f.continuous hM_pos
      (fun z ↦ (hlip z).2) x y
    have hupp_symm_pt : ∀ x' : G', upperQhLip G' G f.symm x' ≤ ENNReal.ofReal M :=
      upperQhLip_symm_le_of_le_lowerQhLip hqX hqY hG hG' f hM_pos (fun z ↦ (hlip z).1)
    have hupp_symm := qhDist_le_of_upperQhLip_le hqY hqX hG' hG f.symm.continuous hM_pos
      hupp_symm_pt (f x) (f y)
    simp only [f.symm_apply_apply] at hupp_symm
    exact ⟨(div_le_iff₀ hM_pos).mpr (by simpa only [sub_zero, mul_comm] using hupp_symm),
      by simpa only [add_zero] using hupp_f⟩

end Lemma53

/-! ### 3. Lemma `\label{lem5-4}`: $M$-QH Implies Fully $216(cc'M)^2$-QH and FQC -/

section Lemma54

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma upperLocalLip_restrictHomeo_le {G : Set X} {G' : Set Y} (f : G ≃ₜ G')
    {D : Set X} (hDG : D ⊆ G) (x : D) :
    upperLocalLip (restrictHomeo f hDG) x ≤ upperLocalLip f ⟨x.1, hDG x.2⟩ := by
  set xG : G := ⟨x.1, hDG x.2⟩
  have htend : Tendsto (Set.inclusion hDG) (𝓝[≠] x) (𝓝[≠] xG) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_inclusion hDG).tendsto x).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hy h ↦
        hy (Subtype.ext (congrArg (Subtype.val : G → X) (mem_singleton_iff.mp h))))
  have hfn : (fun y : D ↦ edist (restrictHomeo f hDG y) (restrictHomeo f hDG x) / edist y x) =
      (fun z : G ↦ edist (f z) (f xG) / edist z xG) ∘ Set.inclusion hDG := by
    ext y
    simp only [Function.comp_apply, Subtype.edist_eq, restrictHomeo_coe_apply]
    rfl
  rw [upperLocalLip_def, upperLocalLip_def, hfn, limsup_eq, limsup_eq]
  exact le_sInf fun _ hb ↦ sInf_le (htend hb)

private lemma frontierDist_ratio_lem5_4 {c c' M : ℝ} (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c') {G : Set X} {G' : Set Y} (hG : IsProperDomain G)
    (hG' : IsProperDomain G') (f : G ≃ₜ G') (hf : IsQuasihyperbolicMap M f)
    {D : Set X} (hDG : D ⊆ G) (hD : IsDomain D) (x : D) :
    frontierDist D x.1 * frontierDist G' (f ⟨x.1, hDG x.2⟩).1 ≤
      6 * c * c' * M * frontierDist G x.1 *
        frontierDist (homeoImage f D) (f ⟨x.1, hDG x.2⟩).1 := by
  have : Nonempty X := ⟨x.1⟩
  have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨(f ⟨x.1, hDG x.2⟩).1⟩
  have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hc' : 1 ≤ c' := (isQuasiconvexSpace_iff.mp hqY).1
  have hM : 1 ≤ M := (isCoarselyQH_iff.mp (isQuasihyperbolicMap_iff.mp hf)).1
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hc'_pos : 0 < c' := zero_lt_one.trans_le hc'
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  set D' := homeoImage f D
  have hD'_prop : IsProperDomain D' := isProperDomain_homeoImage f hG' hDG hD
  set xG : G := ⟨x.1, hDG x.2⟩
  set x' : Y := (f xG).1
  set δD := frontierDist D x.1
  set δD' := frontierDist D' x'
  set δG := frontierDist G x.1
  set δG' := frontierDist G' x'
  have hδG : 0 < δG := frontierDist_pos_of_isProperDomain hG xG.2
  have hδG' : 0 < δG' := frontierDist_pos_of_isProperDomain hG' (f xG).2
  have hx'_D' : x' ∈ D' := ⟨xG, x.2, rfl⟩
  by_cases hcase : δG' / (3 * c' * M) ≤ δD'
  · have hδD_le : δD ≤ c * δG := frontierDist_le_mul_of_subset hqX hG hD hDG x.2
    have hmul1 : δD * δG' ≤ (c * δG) * (3 * c' * M * δD') :=
      mul_le_mul hδD_le
        (((div_le_iff₀ (by positivity : 0 < 3 * c' * M)).mp hcase).trans_eq (mul_comm _ _))
        hδG'.le (mul_nonneg hc_pos.le hδG.le)
    have hmul2 : (c * δG) * (3 * c' * M * δD') = 3 * c * c' * M * δG * δD' := by ring
    have hnn : 0 ≤ c * c' * M * δG * δD' :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le hc'_pos.le) hM_pos.le) hδG.le)
        (frontierDist_nonneg D' x')
    linarith
  · push Not at hcase
    have hle_eps : ∀ ε : ℝ, 0 < ε → ε < δG' / (3 * c' * M) - δD' →
        δD ≤ 6 * c' * M * ((δD' + ε) / δG') * δG := fun ε hε hε_lt ↦ by
      have hδD' : 0 < δD' := frontierDist_pos_of_isProperDomain hD'_prop hx'_D'
      have hκ : 1 < (δD' + ε) / δD' := (one_lt_div hδD').mpr (by linarith)
      obtain ⟨y', hy'_fr, hy'_dist⟩ := exists_mem_frontier_dist_lt hD'_prop hx'_D' hκ
      have hy'_lt : dist x' y' < δG' / (3 * c' * M) := by
        have hmul : (δD' + ε) / δD' * δD' = δD' + ε := div_mul_cancel₀ _ hδD'.ne'
        linarith
      have hy'_lt_c' : dist x' y' < δG' / c' := by
        refine hy'_lt.trans_le (div_le_div_of_nonneg_left hδG'.le hc'_pos ?_)
        nlinarith
      have hy'G' : y' ∈ G' := ball_subset_of_isQuasiconvexSpace hqY hG' (f xG).2
        (by simpa only [mem_ball, dist_comm] using hy'_lt_c')
      set yG : G := f.symm ⟨y', hy'G'⟩
      have hy_fr : yG.1 ∈ frontier D ∧ yG.1 ∈ G :=
        (frontier_homeoImage_inter f hG.isOpen hG'.isOpen D hy'G').mp ⟨hy'_fr, hy'G'⟩
      have hδD_le_y : δD ≤ dist x.1 yG.1 := frontierDist_le_dist_of_mem_frontier hy_fr.1
      have hy'_le_3c' : dist x' y' ≤ δG' / (3 * c') :=
        hy'_lt.le.trans (div_le_div_of_nonneg_left hδG'.le (by positivity) (by nlinarith))
      have hk'_le : qhDist G' x' y' ≤ 3 * c' * (dist x' y' / δG') :=
        (ll_11_le hqY hG' (f xG).2 hy'G' (Or.inl hy'_le_3c')).2
      have hk'_le_inv : qhDist G' x' y' ≤ 1 / M := by
        have hdiv : dist x' y' / δG' ≤ (δG' / (3 * c' * M)) / δG' :=
          div_le_div_of_nonneg_right hy'_lt.le hδG'.le
        have heq : 3 * c' * ((δG' / (3 * c' * M)) / δG') = 1 / M := by
          have hc'_ne : c' ≠ 0 := hc'_pos.ne'
          have hδG'_ne : δG' ≠ 0 := hδG'.ne'
          have hM_ne : M ≠ 0 := hM_pos.ne'
          field_simp
        exact hk'_le.trans ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq heq)
      have hqh_f := (isCoarselyQH_iff.mp (isQuasihyperbolicMap_iff.mp hf)).2.2 xG yG
      have hfyG : (f yG).1 = y' := congrArg Subtype.val (f.apply_symm_apply ⟨y', hy'G'⟩)
      have hk_le_Mk' : qhDist G x.1 yG.1 ≤ M * qhDist G' x' y' := by
        have h1 := hqh_f.1
        simp only [sub_zero, hfyG] at h1
        have h2 := (div_le_iff₀ hM_pos).mp h1
        linarith
      have hk_le_one : qhDist G x.1 yG.1 ≤ 1 := by
        have h1 : M * qhDist G' x' y' ≤ M * (1 / M) :=
          mul_le_mul_of_nonneg_left hk'_le_inv hM_pos.le
        have heq : M * (1 / M) = 1 := mul_one_div_cancel hM_pos.ne'
        linarith
      have hk_lb : (1 / 2) * (dist x.1 yG.1 / δG) ≤ qhDist G x.1 yG.1 :=
        (ll_11_le hqX hG xG.2 yG.2 (Or.inr hk_le_one)).1
      have hdist_le : dist x.1 yG.1 ≤ 2 * qhDist G x.1 yG.1 * δG := by
        have h1 : dist x.1 yG.1 / δG ≤ 2 * qhDist G x.1 yG.1 := by linarith
        exact (div_le_iff₀ hδG).mp h1
      have hdist_xy_le : dist x' y' ≤ δD' + ε := by
        have hmul : (δD' + ε) / δD' * δD' = δD' + ε := div_mul_cancel₀ _ hδD'.ne'
        linarith
      calc δD ≤ dist x.1 yG.1 := hδD_le_y
        _ ≤ 2 * qhDist G x.1 yG.1 * δG := hdist_le
        _ ≤ 2 * (M * qhDist G' x' y') * δG := by gcongr
        _ ≤ 2 * (M * (3 * c' * (dist x' y' / δG'))) * δG := by gcongr
        _ ≤ 2 * (M * (3 * c' * ((δD' + ε) / δG'))) * δG := by gcongr
        _ = 6 * c' * M * ((δD' + ε) / δG') * δG := by ring
    set η := δG' / (3 * c' * M) - δD'
    have hη_pos : 0 < η := sub_pos.mpr hcase
    let u : ℕ → ℝ :=
      fun n ↦ 6 * c' * M * ((δD' + min (η / 2) (1 / ((n : ℝ) + 1))) / δG') * δG
    have hu_ge : ∀ n : ℕ, δD ≤ u n := fun n ↦ by
      have hmin_pos : 0 < min (η / 2) (1 / ((n : ℝ) + 1)) :=
        lt_min (half_pos hη_pos) (by positivity)
      have hmin_lt : min (η / 2) (1 / ((n : ℝ) + 1)) < η :=
        (min_le_left _ _).trans_lt (half_lt_self hη_pos)
      exact hle_eps _ hmin_pos hmin_lt
    have hu_tend : Tendsto u atTop (𝓝 (6 * c' * M * (δD' / δG') * δG)) := by
      have hmin_tend : Tendsto (fun n : ℕ ↦ min (η / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [min_eq_right (half_pos hη_pos).le] using
          (tendsto_const_nhds (x := η / 2)).min tendsto_one_div_add_atTop_nhds_zero_nat
      dsimp only [u]
      simpa only [add_zero] using (((tendsto_const_nhds (x := 6 * c' * M)).mul
        (((tendsto_const_nhds (x := δD')).add hmin_tend).div_const δG')).mul
          (tendsto_const_nhds (x := δG)))
    have hδD_lim : δD ≤ 6 * c' * M * (δD' / δG') * δG :=
      ge_of_tendsto hu_tend (Eventually.of_forall hu_ge)
    have h1 : δD * δG' ≤ 6 * c' * M * δG * δD' := by
      have h2 := mul_le_mul_of_nonneg_right hδD_lim hδG'.le
      have heq : 6 * c' * M * (δD' / δG') * δG * δG' = 6 * c' * M * δG * δD' := by
        have hne : δG' ≠ 0 := hδG'.ne'
        field_simp
      linarith
    have h3 : 6 * c' * M * δG * δD' ≤ 6 * c * c' * M * δG * δD' := by
      have hnn : 0 ≤ 6 * c' * M * δG * δD' :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hM_pos.le) hδG.le)
          (frontierDist_nonneg D' x')
      nlinarith
    exact h1.trans h3

private lemma upperQhLip_restrictHomeo_le {c c' M : ℝ} (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c') {G : Set X} {G' : Set Y} (hG : IsProperDomain G)
    (hG' : IsProperDomain G') (f : G ≃ₜ G') (hf : IsQuasihyperbolicMap M f)
    {D : Set X} (hDG : D ⊆ G) (hD : IsDomain D) (x : D) :
    upperQhLip D (homeoImage f D) (restrictHomeo f hDG) x ≤
      ENNReal.ofReal (216 * (c * c' * M) ^ 2) := by
  have : Nonempty X := ⟨x.1⟩
  have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨(f ⟨x.1, hDG x.2⟩).1⟩
  have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hc' : 1 ≤ c' := (isQuasiconvexSpace_iff.mp hqY).1
  have hM : 1 ≤ M := (isCoarselyQH_iff.mp (isQuasihyperbolicMap_iff.mp hf)).1
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hc'_pos : 0 < c' := zero_lt_one.trans_le hc'
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  set D' := homeoImage f D
  have hD_prop : IsProperDomain D :=
    ⟨hD, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩
  have hD'_prop : IsProperDomain D' := isProperDomain_homeoImage f hG' hDG hD
  set xG : G := ⟨x.1, hDG x.2⟩
  set x' : Y := (f xG).1
  have hx'G' : x' ∈ G' := (f xG).2
  have hx'D' : x' ∈ D' := ⟨xG, x.2, rfl⟩
  have hδD : 0 < frontierDist D x.1 := frontierDist_pos_of_isProperDomain hD_prop x.2
  have hδD' : 0 < frontierDist D' x' := frontierDist_pos_of_isProperDomain hD'_prop hx'D'
  have hδG : 0 < frontierDist G x.1 := frontierDist_pos_of_isProperDomain hG xG.2
  have hδG' : 0 < frontierDist G' x' := frontierDist_pos_of_isProperDomain hG' hx'G'
  have h51_D := (lem5_1 hqX hqY hD_prop hD'_prop (restrictHomeo f hDG)
    (restrictHomeo f hDG).continuous x).1.2
  have h51_G := (lem5_1 hqX hqY hG hG' f f.continuous xG).1.1
  have h53_G : upperQhLip G G' f xG ≤ ENNReal.ofReal M :=
    ((lem5_3 hqX hqY hG hG' f M).mp hf).2 xG |>.2
  have hmul_G : upperLocalLip f xG *
      ENNReal.ofReal (frontierDist G x.1 / (6 * c * frontierDist G' x')) ≤ ENNReal.ofReal M :=
    h51_G.trans h53_G
  have hloc_G : upperLocalLip f xG ≤
      ENNReal.ofReal M * ENNReal.ofReal (6 * c * frontierDist G' x' / frontierDist G x.1) := by
    have hone : ENNReal.ofReal (frontierDist G x.1 / (6 * c * frontierDist G' x')) *
        ENNReal.ofReal (6 * c * frontierDist G' x' / frontierDist G x.1) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have heq : frontierDist G x.1 / (6 * c * frontierDist G' x') *
          (6 * c * frontierDist G' x' / frontierDist G x.1) = 1 := by
        have hδG_ne : frontierDist G x.1 ≠ 0 := hδG.ne'
        have hδG'_ne : frontierDist G' x' ≠ 0 := hδG'.ne'
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp
      rw [heq, ENNReal.ofReal_one]
    calc upperLocalLip f xG
        = upperLocalLip f xG *
            (ENNReal.ofReal (frontierDist G x.1 / (6 * c * frontierDist G' x')) *
              ENNReal.ofReal (6 * c * frontierDist G' x' / frontierDist G x.1)) := by
            rw [hone, mul_one]
      _ = (upperLocalLip f xG *
            ENNReal.ofReal (frontierDist G x.1 / (6 * c * frontierDist G' x'))) *
            ENNReal.ofReal (6 * c * frontierDist G' x' / frontierDist G x.1) := by
            rw [← mul_assoc]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (6 * c * frontierDist G' x' / frontierDist G x.1) :=
            mul_le_mul' hmul_G le_rfl
  have hloc_D : upperLocalLip (restrictHomeo f hDG) x ≤ upperLocalLip f xG :=
    upperLocalLip_restrictHomeo_le f hDG x
  have hbound : upperQhLip D D' (restrictHomeo f hDG) x ≤
      ENNReal.ofReal (6 * c' * frontierDist D x.1 / frontierDist D' x') *
        (ENNReal.ofReal M * ENNReal.ofReal (6 * c * frontierDist G' x' / frontierDist G x.1)) := by
    refine h51_D.trans (mul_le_mul' le_rfl (hloc_D.trans hloc_G))
  have hprod : ENNReal.ofReal (6 * c' * frontierDist D x.1 / frontierDist D' x') *
      (ENNReal.ofReal M * ENNReal.ofReal (6 * c * frontierDist G' x' / frontierDist G x.1)) =
      ENNReal.ofReal (36 * c * c' * M *
        ((frontierDist D x.1 * frontierDist G' x') /
          (frontierDist D' x' * frontierDist G x.1))) := by
    rw [← ENNReal.ofReal_mul hM_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hprod] at hbound
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hratio := frontierDist_ratio_lem5_4 hqX hqY hG hG' f hf hDG hD x
  have hden_pos : 0 < frontierDist D' x' * frontierDist G x.1 := mul_pos hδD' hδG
  have hratio_div : (frontierDist D x.1 * frontierDist G' x') /
      (frontierDist D' x' * frontierDist G x.1) ≤ 6 * c * c' * M :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  calc 36 * c * c' * M *
        ((frontierDist D x.1 * frontierDist G' x') / (frontierDist D' x' * frontierDist G x.1))
      ≤ 36 * c * c' * M * (6 * c * c' * M) :=
        mul_le_mul_of_nonneg_left hratio_div (by positivity)
    _ = 216 * (c * c' * M) ^ 2 := by ring

/-- Fully `M'`-quasihyperbolic statement of Lemma `\label{lem5-4}` (`main.tex:1484-1497`): if
`f : G ≃ₜ G'` is `M`-quasihyperbolic between proper domains of `c`- and `c'`-quasiconvex metric
spaces, then `f` is fully `(216 * (c * c' * M) ^ 2, 0)`-coarsely quasihyperbolic. -/
theorem lem5_4_isFullyCoarselyQH {c c' M : ℝ} (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c') {G : Set X} {G' : Set Y} (hG : IsProperDomain G)
    (hG' : IsProperDomain G') (f : G ≃ₜ G') (hf : IsQuasihyperbolicMap M f) :
    IsFullyCoarselyQH (216 * (c * c' * M) ^ 2) 0 f := by
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hc' : 1 ≤ c' := (isQuasiconvexSpace_iff.mp hqY).1
  have hM : 1 ≤ M := (isCoarselyQH_iff.mp (isQuasihyperbolicMap_iff.mp hf)).1
  set M' : ℝ := 216 * (c * c' * M) ^ 2
  have hM' : 1 ≤ M' := by
    have h1 : 1 ≤ (c * c' * M) ^ 2 :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hc') hM)
    dsimp [M']
    linarith
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'
  rw [isFullyCoarselyQH_iff]
  refine ⟨hM', le_rfl, fun D hDG hD ↦ ?_⟩
  set D' := homeoImage f D
  have hD_prop : IsProperDomain D :=
    ⟨hD, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩
  have hD'_prop : IsProperDomain D' := isProperDomain_homeoImage f hG' hDG hD
  have hD'G' : D' ⊆ G' := homeoImage_subset f D
  have hupp_f : ∀ x : D, upperQhLip D D' (restrictHomeo f hDG) x ≤ ENNReal.ofReal M' :=
    upperQhLip_restrictHomeo_le hqX hqY hG hG' f hf hDG hD
  have hupp_f_dist := qhDist_le_of_upperQhLip_le hqX hqY hD_prop hD'_prop
    (restrictHomeo f hDG).continuous hM'_pos hupp_f
  have hupp_symm : ∀ x' : D',
      upperQhLip D' (homeoImage f.symm D') (restrictHomeo f.symm hD'G') x' ≤
        ENNReal.ofReal (216 * (c' * c * M) ^ 2) :=
    upperQhLip_restrictHomeo_le hqY hqX hG' hG f.symm hf.symm hD'G' hD'_prop.isDomain
  have hupp_symm_dist := qhDist_le_of_upperQhLip_le hqY hqX hD'_prop
    (isProperDomain_homeoImage f.symm hG hD'G' hD'_prop.isDomain)
    (restrictHomeo f.symm hD'G').continuous hM'_pos (fun x' ↦ by
      simpa only [show 216 * (c' * c * M) ^ 2 = M' by dsimp [M']; ring] using hupp_symm x')
  rw [isCoarselyQH_iff]
  refine ⟨hM', le_rfl, fun a b ↦ ⟨?_, ?_⟩⟩
  · have hsymm := hupp_symm_dist (restrictHomeo f hDG a) (restrictHomeo f hDG b)
    have himg : homeoImage f.symm D' = D := homeoImage_symm_homeoImage f hDG
    have ha_coe : (restrictHomeo f.symm hD'G' (restrictHomeo f hDG a) : X) = a.1 := by
      simp [f.symm_apply_apply]
    have hb_coe : (restrictHomeo f.symm hD'G' (restrictHomeo f hDG b) : X) = b.1 := by
      simp [f.symm_apply_apply]
    rw [ha_coe, hb_coe, himg] at hsymm
    rw [sub_zero, div_le_iff₀ hM'_pos]
    exact hsymm.trans_eq (mul_comm _ _)
  · simpa only [add_zero] using hupp_f_dist a b

/-- Lemma `\label{lem5-4}` (`main.tex:1484-1497`): if `f : G ≃ₜ G'` is `M`-quasihyperbolic between
proper domains of `c`- and `c'`-quasiconvex metric spaces, then `f` is `φ`-freely quasiconformal
with `φ(t) = 216 * (c * c' * M) ^ 2 * t`. -/
theorem lem5_4 {c c' M : ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c')
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (f : G ≃ₜ G') (hf : IsQuasihyperbolicMap M f) :
    IsFreelyQuasiconformal (fun t ↦ 216 * (c * c' * M) ^ 2 * t) f := by
  have hfc := lem5_4_isFullyCoarselyQH hqX hqY hG hG' f hf
  rw [isFullyCoarselyQH_iff] at hfc
  obtain ⟨hM', -, hrest⟩ := hfc
  set M' : ℝ := 216 * (c * c' * M) ^ 2
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'
  have hφ : IsDistortionHomeo (fun t ↦ M' * t) := by
    refine ⟨⟨continuousOn_const.mul continuousOn_id, fun x _ y _ hxy ↦ ?_, mul_zero M', ?_⟩,
      fun t ht ↦ le_mul_of_one_le_left ht hM'⟩
    · exact mul_lt_mul_of_pos_left hxy hM'_pos
    · exact tendsto_id.const_mul_atTop hM'_pos
  refine isFreelyQuasiconformal_iff.mpr ⟨hφ, fun D hDG hD ↦ ?_⟩
  obtain ⟨_, _, hqh⟩ := (isCoarselyQH_iff.mp (hrest D hDG hD))
  refine ⟨⟨hφ, fun a b ↦ ?_⟩, ⟨hφ, fun a' b' ↦ ?_⟩⟩
  · simpa only [add_zero] using (hqh a b).2
  · have hlow := (hqh ((restrictHomeo f hDG).symm a') ((restrictHomeo f hDG).symm b')).1
    simp only [sub_zero, Homeomorph.apply_symm_apply] at hlow
    exact (div_le_iff₀ hM'_pos).mp hlow |>.trans_eq (mul_comm _ _)

end Lemma54

/-! ### 4. Normed-Space Primitives for Theorem B -/

section NormedSpacePrimitives

/-- Every real seminormed space is `1`-quasiconvex (`IsQuasiconvexSpace E 1`). -/
theorem isQuasiconvexSpace_normedSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : IsQuasiconvexSpace E 1 := by
  rw [isQuasiconvexSpace_iff, isQuasiconvexSet_iff]
  refine ⟨le_rfl, fun x _ y _ ↦ ?_⟩
  have hseg := TauCeti.isGeodesicSegment_lineMap x y
  have hvar : eVariationOn (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) =
      ENNReal.ofReal (1 * dist x y) := by
    rw [hseg.eVariationOn_eq, edist_dist, one_mul]
  have hbv : BoundedVariationOn (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) := by
    rw [BoundedVariationOn, hvar]
    exact ENNReal.ofReal_ne_top
  exact ⟨AffineMap.lineMap x y, ⟨hseg.isCurveJoining, hbv, fun _ _ ↦ mem_univ _⟩, hvar.le⟩

/-- Every open connected subset `G` of a real normed space `E` with `1 < Module.rank ℝ E` is
non-point-cut (`IsNonPointCut G`). -/
theorem isNonPointCut_of_one_lt_rank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {G : Set E} (hG : IsDomain G) : IsNonPointCut G := by
  intro x hx
  have hopen : IsOpen (G \ {x}) := hG.isOpen.sdiff isClosed_singleton
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hG.isOpen x hx
  have hB_conn : IsConnected (ball x r \ {x}) := TauCeti.isConnected_ball_sdiff_singleton hE x hr
  have hB_sub : ball x r \ {x} ⊆ G \ {x} := sdiff_subset_sdiff hr_sub Subset.rfl
  have hne : (G \ {x}).Nonempty := hB_conn.nonempty.mono hB_sub
  refine ⟨hopen, hne, isPreconnected_iff_subset_of_disjoint.mpr fun U V hU hV hcov hdisj ↦ ?_⟩
  have hB_side : ball x r \ {x} ⊆ U ∨ ball x r \ {x} ⊆ V :=
    isPreconnected_iff_subset_of_disjoint.mp hB_conn.isPreconnected U V hU hV
      (hB_sub.trans hcov) (subset_empty_iff.mp (hdisj ▸ inter_subset_inter_left _ hB_sub))
  have hx_not_both : ∀ W W' : Set E, IsOpen W' → ball x r \ {x} ⊆ W →
      (G \ {x}) ∩ (W ∩ W') = ∅ → x ∉ W' := by
    intro W W' hW'_open hBW hWW' hxW'
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hW'_open x hxW'
    obtain ⟨z, hz⟩ := (TauCeti.isConnected_ball_sdiff_singleton hE x (lt_min hr hρ)).nonempty
    have hzB : z ∈ ball x r \ {x} := ⟨(ball_subset_ball (min_le_left _ _)) hz.1, hz.2⟩
    have hzW' : z ∈ W' := hρ_sub ((ball_subset_ball (min_le_right _ _)) hz.1)
    exact (eq_empty_iff_forall_notMem.mp hWW') z ⟨hB_sub hzB, hBW hzB, hzW'⟩
  rcases hB_side with hBU | hBV
  · have hUV_disj : G ∩ ((U ∪ ball x r) ∩ V) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y ⟨hyG, hyUr, hyV⟩ ↦ ?_
      rcases eq_or_ne y x with rfl | hyx
      · exact hx_not_both U V hV hBU hdisj hyV
      · have hyU : y ∈ U := hyUr.elim id fun hyr ↦ hBU ⟨hyr, hyx⟩
        exact (eq_empty_iff_forall_notMem.mp hdisj) y ⟨⟨hyG, hyx⟩, hyU, hyV⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hG.isConnected.isPreconnected
        (U ∪ ball x r) V (hU.union isOpen_ball) hV
        (fun y hyG ↦ by
          rcases eq_or_ne y x with rfl | hyx
          · exact Or.inl (Or.inr (mem_ball_self hr))
          · exact (hcov ⟨hyG, hyx⟩).imp Or.inl id) hUV_disj with hGU | hGV
    · left
      intro y ⟨hyG, hyx⟩
      exact (hGU hyG).elim id fun hyr ↦ hBU ⟨hyr, hyx⟩
    · right
      exact Set.sdiff_subset.trans hGV
  · have hUV_disj : G ∩ (U ∩ (V ∪ ball x r)) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y ⟨hyG, hyU, hyVr⟩ ↦ ?_
      rcases eq_or_ne y x with rfl | hyx
      · exact hx_not_both V U hU hBV (by rwa [inter_comm V U]) hyU
      · have hyV : y ∈ V := hyVr.elim id fun hyr ↦ hBV ⟨hyr, hyx⟩
        exact (eq_empty_iff_forall_notMem.mp hdisj) y ⟨⟨hyG, hyx⟩, hyU, hyV⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hG.isConnected.isPreconnected
        U (V ∪ ball x r) hU (hV.union isOpen_ball)
        (fun y hyG ↦ by
          rcases eq_or_ne y x with rfl | hyx
          · exact Or.inr (Or.inr (mem_ball_self hr))
          · exact (hcov ⟨hyG, hyx⟩).imp id Or.inl) hUV_disj with hGU | hGV
    · left
      exact Set.sdiff_subset.trans hGU
    · right
      intro y ⟨hyG, hyx⟩
      exact (hGV hyG).elim id fun hyr ↦ hBV ⟨hyr, hyx⟩

/-- Every subset `G` of a nontrivial real normed space `E` is a locally `1`-John domain
(`IsLocallyJohnDomain G 1`). -/
theorem isLocallyJohnDomain_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (G : Set E) : IsLocallyJohnDomain G 1 := by
  refine isLocallyJohnDomain_iff.mpr ⟨le_rfl, fun x _ r hr _ ↦ ?_⟩
  have hfr : (frontier (ball x r)).Nonempty := by
    rw [frontier_ball x hr.ne']
    exact NormedSpace.sphere_nonempty.mpr hr.le
  exact IsJohnDomain.isCigarJohnDomain isOpen_ball hfr (Metric.isJohnDomain_ball x hr)

end NormedSpacePrimitives

end Papers.arxiv_1501_07375
