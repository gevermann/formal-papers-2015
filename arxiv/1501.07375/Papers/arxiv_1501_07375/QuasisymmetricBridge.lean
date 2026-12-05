module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.SolidArcs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Quasisymmetric, Freely Quasiconformal, and Coarsely Quasihyperbolic Bridges

Elementary Lean proofs of the external mapping-class bridges (`[HL]` Thm 1.6, `[HWZ]` Thm 1, and
`\label{ll-000}`) cited in Section 2 (`main.tex:802-812`) of Y. Li, M. Huang, X. Wang, and Q. Zhou,
*On the subinvariance of uniform domains in metric spaces* (`arXiv:1501.07375`):

- A homeomorphism `f : G ≃ₜ G'` between proper domains of complete `c`-quasiconvex spaces such
  that both `f` and `f⁻¹` are weakly `H`-quasisymmetric is `φ`-FQC (`φ = φ(c, H)`) and fully
  `(M, C)`-coarsely quasihyperbolic (`M, C = M(c, H), C(c, H)`).

## Main declarations

- **Subdivision, symmetry & ball-inclusion helpers**:
  `IsWeaklyQuasisymmetricWith.coe_target`, `IsFreelyQuasiconformal.symm`,
  `qhDist_image_le_of_local_bound`, `ball_div_subset_of_isQuasiconvexSpace`,
  `isDomain_joinedIn_ball`.
- **Huang–Liu (`[HL]` Thm 1.6), `[HWZ]` Thm 1 & `\label{ll-000}`**: `hlPhi`,
  `isDistortionHomeo_hlPhi`, `isSemisolid_of_weaklyQuasisymmetric`,
  `isSolidMap_of_weaklyQuasisymmetric`, `isFullyCoarselyQH_of_isFreelyQuasiconformal`, `ll_000`.

## Source correspondence

Read against `main.tex`:

- `\label{ll-000}` (`main.tex:802-812`, citing `[HL]` Thm 1.6 and `[HWZ]` Thm 1):
  `hlPhi`, `isSolidMap_of_weaklyQuasisymmetric`, `isFullyCoarselyQH_of_isFreelyQuasiconformal`,
  `ll_000`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Quasihyperbolic Curve Subdivision, Symmetry, and Ball-Inclusion Helpers -/

section Helpers

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Coercing a weakly `H`-quasisymmetric map `g : D ≃ₜ D'` to `D → Y` preserves weak
`H`-quasisymmetry. -/
lemma IsWeaklyQuasisymmetricWith.coe_target {D : Set X} {D' : Set Y} {H : ℝ} {g : D ≃ₜ D'}
    (hg : IsWeaklyQuasisymmetricWith H g) :
    IsWeaklyQuasisymmetricWith H (fun x : D ↦ (g x : Y)) :=
  ⟨hg.1, Topology.IsEmbedding.subtypeVal.comp hg.2.1, fun x a b hab ↦ hg.2.2 x a b hab⟩

/-- If `f : G ≃ₜ G'` is `φ`-FQC on domains `G ⊆ X`, `G' ⊆ Y` (with `G` open), then `f.symm` is
also `φ`-FQC. -/
theorem IsFreelyQuasiconformal.symm {φ : ℝ → ℝ} {G : Set X} {G' : Set Y} (hG : IsOpen G)
    {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f) : IsFreelyQuasiconformal φ f.symm := by
  refine ⟨hf.1, fun D' hD' hDom' ↦ ?_⟩
  let D : Set X := homeoImage f.symm D'
  have hDG : D ⊆ G := homeoImage_subset f.symm D'
  have hDom : IsDomain D := isDomain_homeoImage f.symm hG hD' hDom'
  have hsol := hf.2 D hDG hDom
  have himg : homeoImage f D = D' := by
    dsimp [D]; simpa only [Homeomorph.symm_symm] using homeoImage_symm_homeoImage f.symm hD'
  refine ⟨⟨hf.1, fun x' y' ↦ ?_⟩, ⟨hf.1, fun x y ↦ ?_⟩⟩
  · have h := hsol.2.2 ⟨x'.1, himg.symm ▸ x'.2⟩ ⟨y'.1, himg.symm ▸ y'.2⟩
    rw [restrictHomeo_symm_coe_apply, restrictHomeo_symm_coe_apply] at h
    change qhDist D (f.symm ⟨x'.1, hD' x'.2⟩ : X) (f.symm ⟨y'.1, hD' y'.2⟩ : X) ≤
      φ (qhDist (homeoImage f D) x'.1 y'.1) at h
    simpa only [restrictHomeo_coe_apply, himg] using h
  · have hxD : x.1 ∈ D := x.2
    have hyD : y.1 ∈ D := y.2
    have h := hsol.1.2 ⟨x.1, hxD⟩ ⟨y.1, hyD⟩
    rw [restrictHomeo_coe_apply, restrictHomeo_coe_apply, himg] at h
    have hfx : (f ⟨x.1, hDG hxD⟩ : Y) = ((restrictHomeo f.symm hD').symm x : Y) := by
      rcases x with ⟨xv, z', hz', hfz'⟩
      have h1 : (⟨xv, hDG ⟨z', hz', hfz'⟩⟩ : G) = f.symm z' := Subtype.ext hfz'.symm
      have h2 : restrictHomeo f.symm hD' ⟨z'.1, hz'⟩ = ⟨xv, z', hz', hfz'⟩ := Subtype.ext hfz'
      rw [h1, f.apply_symm_apply, ← h2, Homeomorph.symm_apply_apply]
    have hfy : (f ⟨y.1, hDG hyD⟩ : Y) = ((restrictHomeo f.symm hD').symm y : Y) := by
      rcases y with ⟨yv, z', hz', hfz'⟩
      have h1 : (⟨yv, hDG ⟨z', hz', hfz'⟩⟩ : G) = f.symm z' := Subtype.ext hfz'.symm
      have h2 : restrictHomeo f.symm hD' ⟨z'.1, hz'⟩ = ⟨yv, z', hz', hfz'⟩ := Subtype.ext hfz'
      rw [h1, f.apply_symm_apply, ← h2, Homeomorph.symm_apply_apply]
    rwa [hfx, hfy] at h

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
  have hdiff_le : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      (qhLength D (affineSubcurve γ 0 b)).toReal -
        (qhLength D (affineSubcurve γ 0 a)).toReal ≤
      δ_m⁻¹ * (variationOnFromTo γ (Icc 0 1) 0 b - variationOnFromTo γ (Icc 0 1) 0 a) := by
    intro a ha b hb hab
    have hadd := qhLength_affineSubcurve_add D hrect h0 ha hb ha.1 hab
    have hfin0a := qhLength_ne_top hD (hγ.subcurve h0 ha)
    have hfinab := qhLength_ne_top hD (hγ.subcurve ha hb)
    have hfin0b := qhLength_ne_top hD (hγ.subcurve h0 hb)
    rw [hadd, ENNReal.toReal_add hfin0a hfinab, add_sub_cancel_left]
    have hle_lint : qhLength D (affineSubcurve γ a b) ≤
        ENNReal.ofReal (δ_m⁻¹ *
          (variationOnFromTo γ (Icc 0 1) 0 b - variationOnFromTo γ (Icc 0 1) 0 a)) := by
      rw [qhLength_affineSubcurve_eq hrect ha hb, min_eq_left hab, max_eq_right hab]
      calc ∫⁻ s in Icc (variationOnFromTo γ (Icc 0 1) 0 a)
            (variationOnFromTo γ (Icc 0 1) 0 b),
            qhDensity D (naturalParameterization γ (Icc 0 1) 0 s)
          ≤ ∫⁻ _ in Icc (variationOnFromTo γ (Icc 0 1) 0 a)
              (variationOnFromTo γ (Icc 0 1) 0 b), ENNReal.ofReal δ_m⁻¹ := by
              refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
              have hs_full : s ∈ Icc 0 (eVariationOn γ (Icc 0 1)).toReal := by
                have ha_ge := hrect.monotoneOn_variationOnFromTo h0 ha ha.1
                have hb_le := hrect.monotoneOn_variationOnFromTo hb ⟨zero_le_one, le_rfl⟩ hb.2
                rw [variationOnFromTo.self] at ha_ge
                rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self] at hb_le
                exact ⟨ha_ge.trans hs.1, hs.2.trans hb_le⟩
              obtain ⟨u, hu, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 := by
                rwa [hrect.image_variationOnFromTo_Icc]
              rw [hrect.naturalParameterization_variationOnFromTo hu, qhDensity_def]
              exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ_m (hmin (mem_image_of_mem γ hu)))
        _ = ENNReal.ofReal (δ_m⁻¹ *
              (variationOnFromTo γ (Icc 0 1) 0 b - variationOnFromTo γ (Icc 0 1) 0 a)) := by
              rw [setLIntegral_const, Real.volume_Icc,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_m.le)]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (inv_nonneg.mpr hδ_m.le)
      (sub_nonneg.mpr (hrect.monotoneOn_variationOnFromTo ha hb hab))) hle_lint
  have hmono_v : MonotoneOn (fun t : ℝ ↦ (qhLength D (affineSubcurve γ 0 t)).toReal) (Icc 0 1) := by
    intro a ha b hb hab
    dsimp only
    have hadd := qhLength_affineSubcurve_add D hrect h0 ha hb ha.1 hab
    rw [hadd, ENNReal.toReal_add (qhLength_ne_top hD (hγ.subcurve h0 ha))
      (qhLength_ne_top hD (hγ.subcurve ha hb))]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  obtain ⟨δ, hδ, hvar⟩ := Metric.continuousOn_iff.mp
    hrect.continuousOn_variationOnFromTo a ha (ε * δ_m) (mul_pos hε hδ_m)
  refine ⟨δ, hδ, fun b hb hdist ↦ ?_⟩
  have hvar_lt : |variationOnFromTo γ (Icc 0 1) 0 b - variationOnFromTo γ (Icc 0 1) 0 a| <
      ε * δ_m := by simpa only [Real.dist_eq] using hvar b hb hdist
  rw [Real.dist_eq]
  rcases le_total a b with hab | hba
  · have h1 := hdiff_le a ha b hb hab
    have h2 : 0 ≤ (qhLength D (affineSubcurve γ 0 b)).toReal -
        (qhLength D (affineSubcurve γ 0 a)).toReal := sub_nonneg.mpr (hmono_v ha hb hab)
    have hvar_nonneg : 0 ≤ variationOnFromTo γ (Icc 0 1) 0 b -
        variationOnFromTo γ (Icc 0 1) 0 a :=
      sub_nonneg.mpr (hrect.monotoneOn_variationOnFromTo ha hb hab)
    rw [abs_of_nonneg hvar_nonneg] at hvar_lt
    rw [abs_of_nonneg h2]
    have h3 : δ_m⁻¹ * (variationOnFromTo γ (Icc 0 1) 0 b -
        variationOnFromTo γ (Icc 0 1) 0 a) < δ_m⁻¹ * (ε * δ_m) :=
      mul_lt_mul_of_pos_left hvar_lt (inv_pos.mpr hδ_m)
    have heq : δ_m⁻¹ * (ε * δ_m) = ε := by field_simp
    linarith
  · have h1 := hdiff_le b hb a ha hba
    have h2 : 0 ≤ (qhLength D (affineSubcurve γ 0 a)).toReal -
        (qhLength D (affineSubcurve γ 0 b)).toReal := sub_nonneg.mpr (hmono_v hb ha hba)
    have hvar_nonneg : 0 ≤ variationOnFromTo γ (Icc 0 1) 0 a -
        variationOnFromTo γ (Icc 0 1) 0 b :=
      sub_nonneg.mpr (hrect.monotoneOn_variationOnFromTo hb ha hba)
    rw [abs_sub_comm, abs_of_nonneg hvar_nonneg] at hvar_lt
    rw [abs_sub_comm, abs_of_nonneg h2]
    have h3 : δ_m⁻¹ * (variationOnFromTo γ (Icc 0 1) 0 a -
        variationOnFromTo γ (Icc 0 1) 0 b) < δ_m⁻¹ * (ε * δ_m) :=
      mul_lt_mul_of_pos_left hvar_lt (inv_pos.mpr hδ_m)
    have heq : δ_m⁻¹ * (ε * δ_m) = ε := by field_simp
    linarith

/-- Subdivision lemma along a `2`-short curve in `D`: if `g : D → D'` satisfies
`qhDist D' (g a) (g b) ≤ M₀` whenever `qhDist D a b ≤ r₀` (`r₀ > 0`, `M₀ ≥ 0`), then for all
`x, y : D`, `qhDist D' (g x) (g y) ≤ (⌊2 * qhDist D x y / r₀⌋₊ + 1 : ℕ) * M₀`. -/
theorem qhDist_image_le_of_local_bound {c c' : ℝ} (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c') {D : Set X} {D' : Set Y} (hD : IsProperDomain D)
    (hD' : IsProperDomain D') {g : D → D'} {r₀ M₀ : ℝ} (hr₀ : 0 < r₀) (hM₀ : 0 ≤ M₀)
    (hloc : ∀ a b : D, qhDist D a.1 b.1 ≤ r₀ → qhDist D' (g a).1 (g b).1 ≤ M₀)
    (x y : D) :
    qhDist D' (g x).1 (g y).1 ≤ ((Nat.floor (2 * qhDist D x.1 y.1 / r₀) + 1 : ℕ) : ℝ) * M₀ := by
  rcases eq_or_ne x y with rfl | hne
  · rw [qhDist_self (g x).2]
    exact mul_nonneg (Nat.cast_nonneg _) hM₀
  · have : Nonempty X := ⟨x.1⟩; have : ConnectedSpace X := hqX.connectedSpace
    obtain ⟨γ, hγ, hlen, hsub⟩ := exists_qhLength_lt hqX hD x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
      (by norm_num : (1 : ℝ) < 2)
    have hrect := hγ.toIsRectifiableCurve
    set L : ℝ := (qhLength D γ).toReal
    have hL_le : L ≤ 2 * qhDist D x.1 y.1 :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two (qhDist_nonneg D _ _)) hlen
    set N : ℕ := Nat.floor (2 * qhDist D x.1 y.1 / r₀) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hL_div : L / N ≤ r₀ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have h1 : 2 * qhDist D x.1 y.1 / r₀ < N := by
        dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hr₀).mp h1
      linarith
    set v : ℝ → ℝ := fun t ↦ (qhLength D (affineSubcurve γ 0 t)).toReal
    have hv_cont := continuousOn_toReal_qhLength_affineSubcurve hD hγ
    have hv0 : v 0 = 0 := by simp [v, affineSubcurve_same, qhLength_const]
    have hv1 : v 1 = L := by simp [v, L, affineSubcurve_zero_one]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let t : Fin (N + 1) → ℝ := fun i ↦
      if i.1 = 0 then 0
      else if i.1 = N then 1
      else sInf {s ∈ Icc (0 : ℝ) 1 | (i.1 : ℝ) / N * L ≤ v s}
    have ht_zero : ∀ i : Fin (N + 1), i.1 = 0 → t i = 0 := fun i hi ↦ by
      dsimp [t]; split_ifs; rfl
    have ht_one : ∀ i : Fin (N + 1), i.1 = N → t i = 1 := fun i hi ↦ by
      dsimp [t]; split_ifs with h0i; · exact absurd h0i (by omega)
      rfl
    have ht_mid : ∀ i : Fin (N + 1), i.1 ≠ 0 → i.1 ≠ N →
        t i = sInf {s ∈ Icc (0 : ℝ) 1 | (i.1 : ℝ) / N * L ≤ v s} := fun i h0i hNi ↦ by
      dsimp [t]; split_ifs <;> first | contradiction | rfl
    have ht_mem : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
      dsimp [t]; split_ifs with hi0 hiN
      · exact h0
      · exact h1
      · set S := {s ∈ Icc (0 : ℝ) 1 | (i.1 : ℝ) / N * L ≤ v s}
        have h1S : (1 : ℝ) ∈ S := ⟨h1, by
          rw [hv1]
          exact mul_le_of_le_one_left (ENNReal.toReal_nonneg)
            ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)))⟩
        have hS_closed : IsClosed S :=
          hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        exact (hS_closed.csInf_mem ⟨1, h1S⟩ ⟨0, fun _ hs ↦ hs.1.1⟩).1
    have ht_mono : Monotone t := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · by_cases hi0 : i.1 = 0
        · rw [ht_zero i hi0]; exact (ht_mem j).1
        · by_cases hjN : j.1 = N
          · rw [ht_one j hjN]; exact (ht_mem i).2
          · have hiN : i.1 ≠ N := by omega
            have hj0 : j.1 ≠ 0 := by omega
            rw [ht_mid i hi0 hiN, ht_mid j hj0 hjN]
            have hjN_lt : j.1 < N := by omega
            set S_j := {s ∈ Icc (0 : ℝ) 1 | (j.1 : ℝ) / N * L ≤ v s}
            have hS_j_ne : S_j.Nonempty := ⟨1, h1, by
              rw [hv1]
              exact mul_le_of_le_one_left ENNReal.toReal_nonneg
                ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hjN_lt.le))⟩
            refine csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ?_
            have hS_j_closed : IsClosed S_j :=
              hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
            have hj_mem := hS_j_closed.csInf_mem hS_j_ne ⟨0, fun _ hs ↦ hs.1.1⟩
            refine ⟨hj_mem.1, le_trans ?_ hj_mem.2⟩
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) (Nat.cast_nonneg N))
              ENNReal.toReal_nonneg
    have hv_val : ∀ i : Fin (N + 1), v (t i) = (i.1 : ℝ) / N * L := fun i ↦ by
      by_cases hi0 : i.1 = 0
      · rw [ht_zero i hi0, hi0]; simp [hv0]
      · by_cases hiN : i.1 = N
        · rw [ht_one i hiN, hiN]; simp [hv1, (Nat.cast_pos.mpr hN_pos).ne']
        · rw [ht_mid i hi0 hiN]
          set S := {s ∈ Icc (0 : ℝ) 1 | (i.1 : ℝ) / N * L ≤ v s}
          have hS_closed : IsClosed S :=
            hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          have h1S : (1 : ℝ) ∈ S := ⟨h1, by
            rw [hv1]
            exact mul_le_of_le_one_left ENNReal.toReal_nonneg
              ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr
                (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)))⟩
          have hs_mem := hS_closed.csInf_mem ⟨1, h1S⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
          refine le_antisymm ?_ hs_mem.2
          by_contra! hgt
          have hs0_ne : sInf S ≠ 0 := by
            intro h0_eq
            rw [h0_eq, hv0] at hgt
            exact hgt.not_ge (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              ENNReal.toReal_nonneg)
          have hs0_pos : 0 < sInf S := lt_of_le_of_ne hs_mem.1.1 hs0_ne.symm
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hv_cont (sInf S) hs_mem.1
            (v (sInf S) - (i.1 : ℝ) / N * L) (sub_pos.mpr hgt)
          set s' := max 0 (sInf S - δ / 2)
          have hs'_lt : s' < sInf S := max_lt hs0_pos (by linarith)
          have hs'_mem : s' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hs'_lt.le.trans hs_mem.1.2⟩
          have hval := hball s' hs'_mem (by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt), neg_sub]
            have hs'_ge : sInf S - δ / 2 ≤ s' := le_max_right _ _
            linarith)
          rw [Real.dist_eq, abs_lt] at hval
          change - (v (sInf S) - (i.1 : ℝ) / N * L) < v s' - v (sInf S) ∧
            v s' - v (sInf S) < v (sInf S) - (i.1 : ℝ) / N * L at hval
          exact hs'_lt.not_ge (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ⟨hs'_mem, by linarith⟩)
    have hstep_r₀ : ∀ j : Fin N, qhDist D (γ (t j.castSucc)) (γ (t j.succ)) ≤ r₀ := fun j ↦ by
      have h1_le := hsub (t j.castSucc) (ht_mem j.castSucc) (t j.succ) (ht_mem j.succ)
        (ht_mono j.castSucc_le_succ)
      have hadd := qhLength_affineSubcurve_add D hrect h0 (ht_mem j.castSucc) (ht_mem j.succ)
        (ht_mem j.castSucc).1 (ht_mono j.castSucc_le_succ)
      have hsub_len : (qhLength D (affineSubcurve γ (t j.castSucc) (t j.succ))).toReal =
          v (t j.succ) - v (t j.castSucc) := by
        dsimp [v]
        rw [hadd, ENNReal.toReal_add (qhLength_ne_top hD (hγ.subcurve h0 (ht_mem j.castSucc)))
          (qhLength_ne_top hD (hγ.subcurve (ht_mem j.castSucc) (ht_mem j.succ)))]
        ring
      have hdiff : v (t j.succ) - v (t j.castSucc) = L / N := by
        rw [hv_val j.succ, hv_val j.castSucc]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      linarith
    have hchain : ∀ k : ℕ, ∀ hk : k ≤ N,
        qhDist D' (g ⟨γ (t 0), hγ.mapsTo (ht_mem 0)⟩).1
          (g ⟨γ (t ⟨k, Nat.lt_succ_of_le hk⟩), hγ.mapsTo (ht_mem ⟨k, Nat.lt_succ_of_le hk⟩)⟩).1 ≤
          (k : ℝ) * M₀ := by
      intro k
      induction k with
      | zero =>
        intro hk
        change qhDist D' (g ⟨γ (t 0), hγ.mapsTo (ht_mem 0)⟩).1
          (g ⟨γ (t 0), hγ.mapsTo (ht_mem 0)⟩).1 ≤ _
        rw [qhDist_self (g _).2, Nat.cast_zero, zero_mul]
      | succ k ih =>
        intro hk
        have htri := qhDist_triangle hqY hD'
          (g ⟨γ (t 0), hγ.mapsTo (ht_mem 0)⟩).2
          (g ⟨γ (t ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            hγ.mapsTo (ht_mem _)⟩).2
          (g ⟨γ (t ⟨k + 1, Nat.lt_succ_of_le hk⟩), hγ.mapsTo (ht_mem _)⟩).2
        have hih := ih (Nat.le_of_succ_le hk)
        have hloc_step := hloc
          ⟨γ (t (Fin.castSucc ⟨k, hk⟩)), hγ.mapsTo (ht_mem _)⟩
          ⟨γ (t (Fin.succ ⟨k, hk⟩)), hγ.mapsTo (ht_mem _)⟩
          (hstep_r₀ ⟨k, hk⟩)
        change qhDist D'
            (g ⟨γ (t ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩), hγ.mapsTo (ht_mem _)⟩).1
            (g ⟨γ (t ⟨k + 1, Nat.lt_succ_of_le hk⟩), hγ.mapsTo (ht_mem _)⟩).1 ≤ M₀ at hloc_step
        push_cast
        linarith
    have ht0 : t 0 = 0 := ht_zero 0 rfl
    have htN : t ⟨N, Nat.lt_succ_self N⟩ = 1 := ht_one ⟨N, Nat.lt_succ_self N⟩ rfl
    have hx_eq : (⟨γ (t 0), hγ.mapsTo (ht_mem 0)⟩ : D) = x :=
      Subtype.ext (by change γ (t 0) = x.1; rw [ht0, hγ.isCurveJoining.source])
    have hy_eq : (⟨γ (t ⟨N, Nat.lt_succ_self N⟩), hγ.mapsTo (ht_mem _)⟩ : D) = y :=
      Subtype.ext (by
        change γ (t ⟨N, Nat.lt_succ_self N⟩) = y.1
        rw [htN, hγ.isCurveJoining.target])
    have hfinal := hchain N le_rfl
    rw [hx_eq, hy_eq] at hfinal
    exact hfinal

/-- In a `c`-quasiconvex space, any ball `ball x r` with `r ≤ frontierDist D x / c` is contained
in the proper domain `D`. -/
theorem ball_div_subset_of_isQuasiconvexSpace {c : ℝ} (hq : IsQuasiconvexSpace X c) {D : Set X}
    (hD : IsProperDomain D) {x : X} (hx : x ∈ D) {r : ℝ} (hr : r ≤ frontierDist D x / c) :
    ball x r ⊆ D :=
  (ball_subset_ball hr).trans (ball_subset_of_isQuasiconvexSpace hq hD hx)

/-- In a `c`-quasiconvex space, the path component of `x` in `ball x R` (`R > 0`) is a domain
containing `ball x (R / c)`. -/
lemma isDomain_joinedIn_ball {c : ℝ} (hq : IsQuasiconvexSpace X c) (x : X) {R : ℝ} (hR : 0 < R) :
    let D : Set X := {z ∈ ball x R | JoinedIn (ball x R) x z}
    IsDomain D ∧ x ∈ D ∧ D ⊆ ball x R ∧ ball x (R / c) ⊆ D := by
  intro D
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hq).1
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hxB : x ∈ ball x R := mem_ball_self hR
  have hxD : x ∈ D := ⟨hxB, JoinedIn.refl hxB⟩
  have hD_sub : D ⊆ ball x R := fun _ hz ↦ hz.1
  have hopen : IsOpen D := by
    rw [Metric.isOpen_iff]
    intro z hz
    have hzR : dist z x < R := hz.1
    refine ⟨(R - dist z x) / c, div_pos (sub_pos.mpr hzR) hc_pos, fun w hw ↦ ?_⟩
    rw [mem_ball, dist_comm] at hw
    obtain ⟨γ, hγ, hlen⟩ := (isQuasiconvexSpace_iff.mp hq).2 z trivial w trivial
    have hL : (eVariationOn γ (Icc 0 1)).toReal < R - dist z x := by
      have h1 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc_pos.le dist_nonneg) hlen
      have h2 : c * dist z w < R - dist z x := by rwa [lt_div_iff₀ hc_pos, mul_comm] at hw
      linarith
    have hmaps : MapsTo γ (Icc 0 1) (ball x R) := fun t ht ↦ by
      have hed : edist (γ 0) (γ t) ≤ eVariationOn γ (Icc 0 1) :=
        (hγ.subcurve ⟨le_rfl, zero_le_one⟩ ht).isCurveJoining.edist_le.trans <| by
          rw [eVariationOn_affineSubcurve_eq]
          exact eVariationOn.mono γ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)
      rw [hγ.isCurveJoining.source, edist_dist] at hed
      have hd := (ENNReal.ofReal_le_iff_le_toReal hγ.boundedVariationOn).mp hed
      rw [mem_ball]
      linarith [dist_triangle (γ t) z x, dist_comm z (γ t)]
    have hzw : JoinedIn (ball x R) z w :=
      JoinedIn.ofLine hγ.isCurveJoining.continuousOn hγ.isCurveJoining.source
        hγ.isCurveJoining.target hmaps.image_subset
    have hwB : w ∈ ball x R := hγ.isCurveJoining.target ▸ hmaps ⟨zero_le_one, le_rfl⟩
    exact ⟨hwB, hz.2.trans hzw⟩
  have hconn : IsConnected D := by
    refine IsPathConnected.isConnected ⟨x, hxD, fun z hz ↦ ?_⟩
    let p := hz.2.somePath
    have hp := hz.2.somePath_mem
    refine ⟨p, fun t ↦ ⟨hp t, ?_⟩⟩
    let q : Path x (p t) :=
      { toFun := fun s ↦ p ⟨s.1 * t.1, mul_nonneg s.2.1 t.2.1,
          by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩
        continuous_toFun := p.continuous.comp (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_id).mul continuous_const) _)
        source' := by simp [p.source]
        target' := by simp }
    exact ⟨q, fun s ↦ hp _⟩
  have hinner : ball x (R / c) ⊆ D := fun z hz ↦ by
    rw [mem_ball, dist_comm] at hz
    obtain ⟨γ, hγ, hlen⟩ := (isQuasiconvexSpace_iff.mp hq).2 x trivial z trivial
    have hL : (eVariationOn γ (Icc 0 1)).toReal < R := by
      have h1 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc_pos.le dist_nonneg) hlen
      have h2 : c * dist x z < R := by rwa [lt_div_iff₀ hc_pos, mul_comm] at hz
      linarith
    have hmaps : MapsTo γ (Icc 0 1) (ball x R) := fun t ht ↦ by
      have hed : edist (γ 0) (γ t) ≤ eVariationOn γ (Icc 0 1) :=
        (hγ.subcurve ⟨le_rfl, zero_le_one⟩ ht).isCurveJoining.edist_le.trans <| by
          rw [eVariationOn_affineSubcurve_eq]
          exact eVariationOn.mono γ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)
      rw [hγ.isCurveJoining.source, edist_dist] at hed
      have hd := (ENNReal.ofReal_le_iff_le_toReal hγ.boundedVariationOn).mp hed
      rw [mem_ball, dist_comm]
      linarith
    have hzB : z ∈ ball x R := hγ.isCurveJoining.target ▸ hmaps ⟨zero_le_one, le_rfl⟩
    exact ⟨hzB, JoinedIn.ofLine hγ.isCurveJoining.continuousOn hγ.isCurveJoining.source
      hγ.isCurveJoining.target hmaps.image_subset⟩
  exact ⟨⟨hopen, hconn⟩, hxD, hD_sub, hinner⟩

end Helpers

/-! ### 2. Huang–Liu (`[HL]` Thm 1.6), `[HWZ]` Thm 1, and Lemma `\label{ll-000}` -/

section WeakQsToFqcAndCqh

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Auxiliary constant `A(c, H) = 2 * c^2 * H + H` for `[HL]` Thm 1.6. -/
noncomputable def hlExpA (c H : ℝ) : ℝ := 2 * c ^ 2 * H + H

/-- Auxiliary constant `B(c, H) = 2 * c * (H + 1)` for `[HL]` Thm 1.6. -/
noncomputable def hlExpB (c H : ℝ) : ℝ := 2 * c * (H + 1)

/-- Local threshold `r₀(c, H) = (1 / 2) * exp (-(A + 3 * c * B))` in `[HL]` Thm 1.6. -/
noncomputable def hlThresh (c H : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-(hlExpA c H + 3 * c * hlExpB c H))

/-- Explicit distortion homeomorphism `hlPhi c H : ℝ → ℝ` for `[HL]` Thm 1.6 and `\label{ll-000}`.
-/
noncomputable def hlPhi (c H s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ hlThresh c H then s + 9 * c * hlExpB c H / (-Real.log (2 * s) - hlExpA c H)
  else (hlThresh c H + 3) + (2 / hlThresh c H) * (s - hlThresh c H)

private lemma hlExpA_pos {c H : ℝ} (hH : 1 ≤ H) : 0 < hlExpA c H := by
  dsimp [hlExpA]; positivity

private lemma hlExpB_pos {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) : 0 < hlExpB c H := by
  dsimp [hlExpB]; positivity

private lemma hlThresh_pos (c H : ℝ) : 0 < hlThresh c H := by
  dsimp [hlThresh]; positivity

private lemma hlThresh_lt_half {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) : hlThresh c H < 1 / 2 := by
  dsimp [hlThresh]
  have hpos : 0 < hlExpA c H + 3 * c * hlExpB c H := by
    linarith [hlExpA_pos (c := c) hH, mul_pos (by linarith : 0 < 3 * c) (hlExpB_pos hc hH)]
  have hexp : Real.exp (-(hlExpA c H + 3 * c * hlExpB c H)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma hlLogDen_ge {c H s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ hlThresh c H) : 3 * c * hlExpB c H ≤ -Real.log (2 * s) - hlExpA c H := by
  have h2s : 2 * s ≤ Real.exp (-(hlExpA c H + 3 * c * hlExpB c H)) := by
    have := mul_le_mul_of_nonneg_left hs zero_le_two
    dsimp [hlThresh] at this
    linarith
  have hlog : Real.log (2 * s) ≤ -(hlExpA c H + 3 * c * hlExpB c H) :=
    (Real.log_le_iff_le_exp (by linarith)).mpr h2s
  linarith

private lemma hlLogDen_pos {c H s : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) (hs0 : 0 < s)
    (hs : s ≤ hlThresh c H) : 0 < -Real.log (2 * s) - hlExpA c H := by
  have hB := hlExpB_pos hc hH
  linarith [hlLogDen_ge hs0 hs, mul_pos (by linarith : 0 < 3 * c) hB]

private lemma hlPhi_at_thresh {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) :
    hlPhi c H (hlThresh c H) = hlThresh c H + 3 := by
  have hr₀ := hlThresh_pos c H
  have hden : -Real.log (2 * hlThresh c H) - hlExpA c H = 3 * c * hlExpB c H := by
    dsimp [hlThresh]
    rw [show 2 * ((1 / 2) * Real.exp (-(hlExpA c H + 3 * c * hlExpB c H))) =
      Real.exp (-(hlExpA c H + 3 * c * hlExpB c H)) by ring, Real.log_exp]
    ring
  have hBc_ne : 3 * c * hlExpB c H ≠ 0 :=
    (mul_pos (by linarith : 0 < 3 * c) (hlExpB_pos hc hH)).ne'
  dsimp [hlPhi]
  split_ifs with h0 hle
  · linarith
  · rw [hden]
    have hfrac : 9 * c * hlExpB c H / (3 * c * hlExpB c H) = 3 := by
      rw [show (9 : ℝ) * c * hlExpB c H = 3 * (3 * c * hlExpB c H) by ring]
      exact mul_div_cancel_right₀ 3 hBc_ne
    rw [hfrac]
  · exact absurd le_rfl hle

/-- `hlPhi c H` is a distortion homeomorphism (`IsDistortionHomeo`) for `1 ≤ c` and `1 ≤ H`. -/
theorem isDistortionHomeo_hlPhi {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) :
    IsDistortionHomeo (hlPhi c H) := by
  set r₀ := hlThresh c H
  set A := hlExpA c H
  set B := hlExpB c H
  have hr₀ : 0 < r₀ := hlThresh_pos c H
  have hB : 0 < B := hlExpB_pos hc hH
  let g : ℝ → ℝ := fun s ↦ s + 9 * c * B / (-Real.log (2 * s) - A)
  have hg_at_0 : Filter.Tendsto (fun s : ℝ ↦ 9 * c * B / (-Real.log (2 * s) - A)) (𝓝[>] 0)
      (𝓝 0) := by
    have hlog_bot : Filter.Tendsto (fun s : ℝ ↦ Real.log (2 * s)) (𝓝[>] 0) Filter.atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ ↦ 2 * s) ?_ ?_
      · have hc2 : Continuous (fun s : ℝ ↦ (2 : ℝ) * s) := continuous_const.mul continuous_id
        simpa only [mul_zero] using
          ((hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      · exact eventually_mem_nhdsWithin.mono fun s hs ↦ by change 0 < 2 * s; linarith [hs.out]
    have hden_top : Filter.Tendsto (fun s : ℝ ↦ -Real.log (2 * s) - A) (𝓝[>] 0) Filter.atTop := by
      have h1 := (Filter.tendsto_neg_atBot_atTop.comp hlog_bot).atTop_add
        (tendsto_const_nhds (x := -A))
      simpa only [Function.comp_apply, ← sub_eq_add_neg] using h1
    exact tendsto_const_nhds.div_atTop hden_top
  have hcont_left : ContinuousOn (hlPhi c H) (Icc 0 r₀) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · have h0 : hlPhi c H 0 = 0 := by simp [hlPhi]
      rw [ContinuousWithinAt, h0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hg_lim := Metric.tendsto_nhdsWithin_nhds.mp hg_at_0 (ε / 2) (half_pos hε)
      obtain ⟨δ₁, hδ₁, hball₁⟩ := hg_lim
      refine ⟨min r₀ (min (ε / 2) δ₁), lt_min hr₀ (lt_min (half_pos hε) hδ₁), fun u hu hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      have hu0 : 0 ≤ u := hu.1
      rw [abs_of_nonneg hu0] at hdist
      rcases hu0.eq_or_lt with rfl | hu_pos
      · simpa [hlPhi] using hε
      · have hu_r₀ : u ≤ r₀ := hu.2
        have hphi_u : hlPhi c H u = u + 9 * c * B / (-Real.log (2 * u) - A) := by
          dsimp [hlPhi, r₀, A, B]
          split_ifs <;> linarith
        have hval₁ := hball₁ hu_pos (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
          exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rw [Real.dist_eq, sub_zero] at hval₁
        have hden_u := hlLogDen_pos hc hH hu_pos hu_r₀
        have hu_half : u < ε / 2 := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hfrac_nn : 0 ≤ 9 * c * B / (-Real.log (2 * u) - A) := by positivity
        rw [hphi_u, abs_of_nonneg (by positivity)]
        rw [abs_of_nonneg hfrac_nn] at hval₁
        linarith
    · have hg_cont : ContinuousAt g s := by
        refine continuousAt_id.add (continuousAt_const.div ?_ (hlLogDen_pos hc hH hs_pos hs.2).ne')
        exact ((Real.continuousAt_log (by linarith : 2 * s ≠ 0)).comp
          (continuousAt_const.mul continuousAt_id)).neg.sub continuousAt_const
      have h_eq : hlPhi c H =ᶠ[𝓝[Icc 0 r₀] s] g := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_pos), self_mem_nhdsWithin] with
          u hu₁ hu₂
        dsimp [hlPhi, g, r₀, A, B]
        split_ifs with h0 hle
        · linarith [hu₁.out]
        · rfl
        · exact absurd hu₂.2 hle
      have hs_eq : hlPhi c H s = g s := by
        dsimp [hlPhi, g, r₀, A, B]; split_ifs with h0 hle
        · linarith
        · rfl
        · exact absurd hs.2 hle
      exact hg_cont.continuousWithinAt.congr_of_eventuallyEq h_eq hs_eq
  have hcont_right : ContinuousOn (hlPhi c H) (Ici r₀) := by
    let h : ℝ → ℝ := fun s ↦ (r₀ + 3) + (2 / r₀) * (s - r₀)
    have hh_cont : ContinuousOn h (Ici r₀) :=
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    refine hh_cont.congr fun s hs ↦ ?_
    rcases hs.eq_or_lt with rfl | hgt
    · simpa [h, r₀] using hlPhi_at_thresh hc hH
    · dsimp [hlPhi, h, r₀, A, B]; split_ifs with h0 hle
      · linarith
      · linarith
      · rfl
  have hcont : ContinuousOn (hlPhi c H) (Ici 0) := by
    have hunion : Icc (0 : ℝ) r₀ ∪ Ici r₀ = Ici 0 := Icc_union_Ici_eq_Ici hr₀.le
    rw [← hunion]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Ici
  have hmono : StrictMonoOn (hlPhi c H) (Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hphi_pos : ∀ s > 0, 0 < hlPhi c H s := fun s hs ↦ by
      dsimp [hlPhi]; split_ifs with h0 hle
      · linarith
      · have hden := hlLogDen_pos hc hH hs hle
        have hfrac : 0 < 9 * c * hlExpB c H / (-Real.log (2 * s) - hlExpA c H) := by positivity
        linarith
      · have h1 : 0 < 2 / hlThresh c H * (s - hlThresh c H) := by
          have : 0 < hlThresh c H := hlThresh_pos c H
          have : hlThresh c H < s := lt_of_not_ge hle
          positivity
        have : 0 < hlThresh c H := hlThresh_pos c H
        linarith
    rcases hs₁.eq_or_lt with rfl | hs₁_pos
    · rw [show hlPhi c H 0 = 0 by simp [hlPhi]]
      exact hphi_pos s₂ hlt
    · have hs₂_pos : 0 < s₂ := hs₁_pos.trans hlt
      by_cases h1 : s₁ ≤ r₀ <;> by_cases h2 : s₂ ≤ r₀
      · have heq₁ : hlPhi c H s₁ = s₁ + 9 * c * B / (-Real.log (2 * s₁) - A) := by
          dsimp [hlPhi, r₀, A, B]; split_ifs <;> linarith
        have heq₂ : hlPhi c H s₂ = s₂ + 9 * c * B / (-Real.log (2 * s₂) - A) := by
          dsimp [hlPhi, r₀, A, B]; split_ifs <;> linarith
        rw [heq₁, heq₂]
        have hlog : Real.log (2 * s₁) < Real.log (2 * s₂) :=
          Real.log_lt_log (by linarith) (by linarith)
        have hden₂ := hlLogDen_pos hc hH hs₂_pos h2
        have hden₁ : -Real.log (2 * s₂) - A < -Real.log (2 * s₁) - A := by linarith
        have hfrac : 9 * c * B / (-Real.log (2 * s₁) - A) <
            9 * c * B / (-Real.log (2 * s₂) - A) :=
          div_lt_div_of_pos_left (by positivity) hden₂ hden₁
        linarith
      · push Not at h2
        have hleft : hlPhi c H s₁ ≤ r₀ + 3 := by
          rcases h1.eq_or_lt with rfl | h1_lt
          · exact (hlPhi_at_thresh hc hH).le
          · have heq₁ : hlPhi c H s₁ = s₁ + 9 * c * B / (-Real.log (2 * s₁) - A) := by
              dsimp [hlPhi, r₀, A, B]
              split_ifs <;> linarith
            rw [heq₁]
            have hlog : Real.log (2 * s₁) < Real.log (2 * r₀) :=
              Real.log_lt_log (by linarith) (by linarith)
            have hden₀ : -Real.log (2 * r₀) - A = 3 * c * B := by
              dsimp [r₀, hlThresh]
              rw [show 2 * ((1 / 2) * Real.exp (-(A + 3 * c * B))) =
                Real.exp (-(A + 3 * c * B)) by ring, Real.log_exp]
              ring
            have hden₁ : 3 * c * B < -Real.log (2 * s₁) - A := by linarith
            have hfrac : 9 * c * B / (-Real.log (2 * s₁) - A) <
                9 * c * B / (3 * c * B) :=
              div_lt_div_of_pos_left (by positivity) (by positivity) hden₁
            have h3 : 9 * c * B / (3 * c * B) = 3 := by
              rw [show 9 * c * B = 3 * (3 * c * B) by ring]
              exact mul_div_cancel_right₀ 3 (by positivity)
            linarith
        have hright : r₀ + 3 < hlPhi c H s₂ := by
          have heq₂ : hlPhi c H s₂ = (r₀ + 3) + (2 / r₀) * (s₂ - r₀) := by
            dsimp [hlPhi, r₀, A, B]; split_ifs with h0 hle
            · linarith
            · linarith
            · rfl
          rw [heq₂]
          have : 0 < 2 / r₀ * (s₂ - r₀) := by positivity
          linarith
        linarith
      · exact absurd (hlt.le.trans h2) h1
      · push Not at h1 h2
        have heq₁ : hlPhi c H s₁ = (r₀ + 3) + (2 / r₀) * (s₁ - r₀) := by
          dsimp [hlPhi, r₀, A, B]; split_ifs with h0 hle <;> [linarith; linarith; rfl]
        have heq₂ : hlPhi c H s₂ = (r₀ + 3) + (2 / r₀) * (s₂ - r₀) := by
          dsimp [hlPhi, r₀, A, B]; split_ifs with h0 hle <;> [linarith; linarith; rfl]
        rw [heq₁, heq₂]
        have : 2 / r₀ * (s₁ - r₀) < 2 / r₀ * (s₂ - r₀) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        linarith
  have hzero : hlPhi c H 0 = 0 := by simp [hlPhi]
  have htend : Filter.Tendsto (hlPhi c H) Filter.atTop Filter.atTop := by
    have hev : hlPhi c H =ᶠ[Filter.atTop] fun s : ℝ ↦ (r₀ + 3) + (2 / r₀) * (s - r₀) := by
      filter_upwards [eventually_gt_atTop r₀] with s hs
      dsimp [hlPhi, r₀, A, B]; split_ifs with h0 hle <;> [linarith; linarith; rfl]
    rw [tendsto_congr' hev]
    have hsub_top : Filter.Tendsto (fun s : ℝ ↦ s - r₀) Filter.atTop Filter.atTop :=
      (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -r₀))).congr
        fun _ ↦ (sub_eq_add_neg _ _).symm
    exact tendsto_const_nhds.add_atTop (hsub_top.const_mul_atTop (by positivity))
  refine ⟨⟨hcont, hmono, hzero, htend⟩, fun s hs ↦ ?_⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [hlPhi]
  · dsimp [hlPhi]; split_ifs with h0 hle
    · linarith
    · have hden := hlLogDen_pos hc hH hs_pos hle
      have : 0 ≤ 9 * c * B / (-Real.log (2 * s) - A) := by positivity
      linarith
    · push Not at hle
      have hr₀_half : r₀ < 1 / 2 := hlThresh_lt_half hc hH
      have hslope : 1 ≤ 2 / r₀ := (one_le_div hr₀).mpr (by linarith)
      have hmul : s - r₀ ≤ 2 / r₀ * (s - r₀) := le_mul_of_one_le_left (by linarith) hslope
      linarith

private lemma hl_exp_bound {c H t : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) (ht0 : 0 < t) :
    2 * c ^ 2 * H * weakQsTheta 1 H (2 * c / t) ≤ Real.exp (hlExpA c H + hlExpB c H / t) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hu : 0 ≤ 2 * c / t := by positivity
  rw [weakQsTheta_of_nonneg hu, one_mul]
  have h1 : 2 * c ^ 2 * H ≤ Real.exp (2 * c ^ 2 * H) := by
    linarith [Real.add_one_le_exp (2 * c ^ 2 * H)]
  have h2 : 2 * c / t + 1 ≤ Real.exp (2 * c / t) := by
    linarith [Real.add_one_le_exp (2 * c / t)]
  have hlogH : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hH)]
  have h3 : H ^ (2 * c / t + 1) ≤ Real.exp (2 * c * H / t + H) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hH)]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log H * (2 * c / t + 1)
        ≤ H * (2 * c / t + 1) := mul_le_mul_of_nonneg_right hlogH (by positivity)
      _ = 2 * c * H / t + H := by ring
  calc 2 * c ^ 2 * H * ((2 * c / t + 1) * H ^ (2 * c / t + 1))
      ≤ Real.exp (2 * c ^ 2 * H) * (Real.exp (2 * c / t) * Real.exp (2 * c * H / t + H)) := by
        exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = Real.exp (hlExpA c H + hlExpB c H / t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [hlExpA, hlExpB]
        ring

private lemma hl_local_bound {c H : ℝ} [CompleteSpace X] (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c) {D : Set X} {D' : Set Y} (hD : IsProperDomain D)
    (hD' : IsProperDomain D') {g : D ≃ₜ D'}
    (hg : IsWeaklyQuasisymmetricWith H (fun x : D ↦ (g x : Y)))
    (hgi : IsWeaklyQuasisymmetricWith H (fun y : D' ↦ (g.symm y : X)))
    {x y : D} (hx : x ≠ y) (hle : qhDist D x.1 y.1 ≤ hlThresh c H) :
    qhDist D' (g x).1 (g y).1 ≤
      3 * c * hlExpB c H / (-Real.log (2 * qhDist D x.1 y.1) - hlExpA c H) := by
  have : Nonempty X := ⟨x.1⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨(g x).1⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hH : 1 ≤ H := hg.1
  set s := qhDist D x.1 y.1
  have hs_pos : 0 < s := qhDist_pos_of_ne hqX hD x.2 y.2 (Subtype.coe_ne_coe.mpr hx)
  set A := hlExpA c H
  set B := hlExpB c H
  have hB : 0 < B := hlExpB_pos hc hH
  have hden_ge : 3 * c * B ≤ -Real.log (2 * s) - A := hlLogDen_ge hs_pos hle
  have hden_pos : 0 < -Real.log (2 * s) - A := hlLogDen_pos hc hH hs_pos hle
  set t := B / (-Real.log (2 * s) - A)
  have ht_pos : 0 < t := div_pos hB hden_pos
  have ht_le_c : t ≤ 1 / (3 * c) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith
  have ht_le_half : t ≤ 1 / 2 := ht_le_c.trans (by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith)
  set δ := frontierDist D x.1
  set δ' := frontierDist D' (g x).1
  have hδ : 0 < δ := frontierDist_pos_of_isProperDomain hD x.2
  have hδ' : 0 < δ' := frontierDist_pos_of_isProperDomain hD' (g x).2
  have hdist_lt_δ' : dist (g x).1 (g y).1 < t * δ' := by
    by_contra! hge
    obtain ⟨p', hp'fr, hp'dist⟩ := (Metric.infDist_lt_iff hD'.frontier_nonempty).mp
      (show frontierDist D' (g x).1 < 2 * δ' by linarith)
    have hp'D' : p' ∉ D' := by
      rw [frontier, hD'.isOpen.interior_eq] at hp'fr; exact hp'fr.2
    obtain ⟨σ', hσ', hσ'len⟩ := (isQuasiconvexSpace_iff.mp hqY).2 (g x).1 trivial p' trivial
    obtain ⟨a, _, b, _, hsub⟩ := curveFamilyMinorized_connectingCurves_exit hD'.isOpen
      (singleton_subset_iff.mpr (g x).2) (disjoint_singleton_left.mpr hp'D') σ'
      (mem_connectingCurves_iff.mpr ⟨hσ'.isCurveJoining.continuousOn,
        hσ'.isCurveJoining.source, hσ'.isCurveJoining.target, fun _ _ ↦ mem_univ _⟩)
    set η' := affineSubcurve σ' a b
    obtain ⟨hη'_cont, hη'0, hη'1, hη'_int⟩ := mem_connectingCurves_iff.mp hsub
    rw [mem_singleton_iff] at hη'0
    have hη'1_not : η' 1 ∉ D' := by
      rw [frontier, hD'.isOpen.interior_eq] at hη'1; exact hη'1.2
    have hη'_maps_Ico : ∀ u ∈ Ico (0 : ℝ) 1, η' u ∈ D' := fun u hu ↦ by
      rcases hu.1.eq_or_lt with rfl | hu0
      · exact hη'0 ▸ (g x).2
      · exact (hη'_int u ⟨hu0, hu.2⟩).1
    have hη'_bv : BoundedVariationOn η' (Icc 0 1) :=
      (hσ'.toIsRectifiableCurve.affineSubcurve ‹_› ‹_›).2
    have hη'_var : (eVariationOn η' (Icc 0 1)).toReal ≤ 2 * c * δ' := by
      have h1 : eVariationOn η' (Icc 0 1) ≤ eVariationOn σ' (Icc 0 1) := by
        rw [eVariationOn_affineSubcurve_eq]
        exact eVariationOn.mono σ' (uIcc_subset_Icc ‹_› ‹_›)
      have h2 : (eVariationOn σ' (Icc 0 1)).toReal ≤ c * dist (g x).1 p' :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hσ'len
      have h3 : (eVariationOn η' (Icc 0 1)).toReal ≤ (eVariationOn σ' (Icc 0 1)).toReal :=
        ENNReal.toReal_mono hσ'.boundedVariationOn h1
      nlinarith [show (0 : ℝ) ≤ c by linarith]
    have hdist_1 : δ' ≤ dist (g x).1 (η' 1) := frontierDist_le_dist_of_mem_frontier hη'1
    have hcont_dist : ContinuousOn (fun u ↦ dist (g x).1 (η' u)) (Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn hη'_cont
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc zero_le_one hcont_dist
      (show t * δ' ∈ Icc (dist (g x).1 (η' 0)) (dist (g x).1 (η' 1)) by
        rw [hη'0, dist_self]; exact ⟨by positivity, by nlinarith⟩)
    dsimp only at hs₀_eq
    have hs₀_ne1 : s₀ ≠ 1 := by
      rintro rfl
      nlinarith
    have hs₀_Ico : s₀ ∈ Ico (0 : ℝ) 1 := ⟨hs₀.1, lt_of_le_of_ne hs₀.2 hs₀_ne1⟩
    set R := weakQsTheta 1 H (2 * c / t) * H * dist x.1 y.1
    have hR_bound : ∀ u (hu : u ∈ Ico (0 : ℝ) 1),
        dist (g.symm ⟨η' u, hη'_maps_Ico u hu⟩).1 x.1 ≤ R := fun u hu ↦ by
      have hs₀_bound : dist (g.symm ⟨η' s₀, hη'_maps_Ico s₀ hs₀_Ico⟩).1 x.1 ≤ H * dist x.1 y.1 := by
        have hle' : dist (g x : D') ⟨η' s₀, hη'_maps_Ico s₀ hs₀_Ico⟩ ≤
            dist (g x : D') (g y : D') := by
          change dist (g x).1 (η' s₀) ≤ dist (g x).1 (g y).1
          rw [hs₀_eq]; exact hge
        have hqs := hgi.2.2 (g x) ⟨η' s₀, hη'_maps_Ico s₀ hs₀_Ico⟩ (g y) hle'
        change dist (g.symm (g x)).1 (g.symm ⟨η' s₀, hη'_maps_Ico s₀ hs₀_Ico⟩).1 ≤
          H * dist (g.symm (g x)).1 (g.symm (g y)).1 at hqs
        rw [g.symm_apply_apply, g.symm_apply_apply, dist_comm x.1] at hqs
        exact hqs
      by_cases hu_le : dist (g x).1 (η' u) ≤ t * δ'
      · have hle' : dist (g x : D') ⟨η' u, hη'_maps_Ico u hu⟩ ≤ dist (g x : D') (g y : D') := by
          change dist (g x).1 (η' u) ≤ dist (g x).1 (g y).1
          exact hu_le.trans hge
        have hqs := hgi.2.2 (g x) ⟨η' u, hη'_maps_Ico u hu⟩ (g y) hle'
        change dist (g.symm (g x)).1 (g.symm ⟨η' u, hη'_maps_Ico u hu⟩).1 ≤
          H * dist (g.symm (g x)).1 (g.symm (g y)).1 at hqs
        rw [g.symm_apply_apply, g.symm_apply_apply, dist_comm x.1] at hqs
        have hth := weakQsTheta_one_le le_rfl hH (2 * c / t)
        exact hqs.trans (by
          dsimp [R]
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hH) dist_nonneg) hth)
      · have hsub_in : IsRectifiableCurveIn D' (affineSubcurve η' 0 u) (g x).1 (η' u) :=
          ⟨⟨hη'_cont.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
            ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.le⟩),
            by simp [hη'0], by simp⟩,
            (show IsRectifiableCurve η' from ⟨hη'_cont, hη'_bv⟩).affineSubcurve
              ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.le⟩ |>.2,
            fun v hv ↦ hη'_maps_Ico _ ⟨((convex_Icc (0 : ℝ) 1).lineMap_mem ⟨le_rfl, zero_le_one⟩
              ⟨hu.1, hu.2.le⟩ hv).1, by
              rw [AffineMap.lineMap_apply_ring']
              nlinarith [hu.1, hu.2, hv.1, hv.2]⟩⟩
        have hlen_sub : (eVariationOn (affineSubcurve η' 0 u) (Icc 0 1)).toReal ≤
            (2 * c / t) * dist (g x).1 (η' s₀) := by
          have h1 : eVariationOn (affineSubcurve η' 0 u) (Icc 0 1) ≤ eVariationOn η' (Icc 0 1) := by
            rw [eVariationOn_affineSubcurve_eq]
            exact eVariationOn.mono η' (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.le⟩)
          have h2 : (eVariationOn (affineSubcurve η' 0 u) (Icc 0 1)).toReal ≤
              (eVariationOn η' (Icc 0 1)).toReal := ENNReal.toReal_mono hη'_bv h1
          have heq : (2 * c / t) * dist (g x).1 (η' s₀) = 2 * c * δ' := by
            rw [hs₀_eq]; field_simp
          linarith
        have hcurve := dist_le_weakQsTheta_along_curve hgi
          (x := g x) (y := ⟨η' u, hη'_maps_Ico u hu⟩) (z := ⟨η' s₀, hη'_maps_Ico s₀ hs₀_Ico⟩)
          hsub_in hlen_sub
        change dist (g.symm ⟨η' u, hη'_maps_Ico u hu⟩).1 (g.symm (g x)).1 ≤
          weakQsTheta 1 H (2 * c / t) *
            dist (g.symm ⟨η' s₀, hη'_maps_Ico s₀ hs₀_Ico⟩).1 (g.symm (g x)).1 at hcurve
        rw [g.symm_apply_apply] at hcurve
        calc dist (g.symm ⟨η' u, hη'_maps_Ico u hu⟩).1 x.1
            ≤ weakQsTheta 1 H (2 * c / t) *
                dist (g.symm ⟨η' s₀, hη'_maps_Ico s₀ hs₀_Ico⟩).1 x.1 := hcurve
          _ ≤ R := by
              rw [show R = weakQsTheta 1 H (2 * c / t) * (H * dist x.1 y.1) by dsimp [R]; ring]
              exact mul_le_mul_of_nonneg_left hs₀_bound (weakQsTheta_pos le_rfl hH (2 * c / t)).le
    have hR_lt : R < δ / (2 * c ^ 2) := by
      have hs_le1 : s ≤ 1 := hle.trans (hlThresh_lt_half hc hH).le |>.trans (by norm_num)
      have hll := (ll_11_lt hqX hD x.2 y.2 (Subtype.coe_ne_coe.mpr hx) (Or.inr hs_le1)).1
      have hd_lt : dist x.1 y.1 < 2 * s * δ := (div_lt_iff₀ hδ).mp (by linarith)
      have hexp_eq : Real.exp (A + B / t) = (2 * s)⁻¹ := by
        have ht_eq : A + B / t = -Real.log (2 * s) := by
          dsimp [t]
          have : B / (B / (-Real.log (2 * s) - A)) = -Real.log (2 * s) - A := by
            rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hB.ne']
          linarith
        rw [ht_eq, Real.exp_neg, Real.exp_log (by positivity)]
      have hconst_le := (hl_exp_bound hc hH ht_pos).trans_eq hexp_eq
      have hH_pos : 0 < H := zero_lt_one.trans_le hH
      have hpos_wt : 0 < weakQsTheta 1 H (2 * c / t) * H :=
        mul_pos (weakQsTheta_pos le_rfl hH (2 * c / t)) hH_pos
      have hmul := mul_lt_mul_of_pos_left hd_lt hpos_wt
      have hcalc : weakQsTheta 1 H (2 * c / t) * H * (2 * s * δ) =
          (2 * c ^ 2 * H * weakQsTheta 1 H (2 * c / t)) * (2 * s) * (δ / (2 * c ^ 2)) := by
        field_simp
      have hle_inv : (2 * c ^ 2 * H * weakQsTheta 1 H (2 * c / t)) * (2 * s) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hconst_le (by positivity : 0 ≤ 2 * s)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h1 : (2 * c ^ 2 * H * weakQsTheta 1 H (2 * c / t)) * (2 * s) * (δ / (2 * c ^ 2)) ≤
          1 * (δ / (2 * c ^ 2)) := mul_le_mul_of_nonneg_right hle_inv (by positivity)
      dsimp [R]
      linarith
    have hball_sub : ball x.1 (δ / c) ⊆ D := ball_subset_of_isQuasiconvexSpace hqX hD x.2
    let sn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hsn_Ico : ∀ n : ℕ, sn n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
      dsimp [sn]
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
        (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith [one_div_pos.mpr hn]⟩
    let u : ℕ → D := fun n ↦ g.symm ⟨η' (sn n), hη'_maps_Ico (sn n) (hsn_Ico n)⟩
    have hsn_tend : Filter.Tendsto sn Filter.atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sn ?_
        (.of_forall fun n ↦ ⟨(hsn_Ico n).1, (hsn_Ico n).2.le⟩)
      have heq_fn : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
          (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
        ext n; dsimp; rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        heq_fn ▸ tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      simpa only [sub_zero] using tendsto_const_nhds.sub h1
    have hη'n_tend : Filter.Tendsto (fun n ↦ η' (sn n)) Filter.atTop (𝓝 (η' 1)) :=
      (hη'_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hsn_tend
    have hu_cauchy : CauchySeq (fun n ↦ (u n).1) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have h_dist_half : ∀ᶠ n in Filter.atTop, δ' / 2 ≤ dist (g x).1 (η' (sn n)) := by
        have hcont_at : Filter.Tendsto (fun n ↦ dist (g x).1 (η' (sn n))) Filter.atTop
            (𝓝 (dist (g x).1 (η' 1))) :=
          (continuous_const.dist continuous_id).continuousAt.tendsto.comp hη'n_tend
        exact hcont_at.eventually (le_mem_nhds (by linarith))
      set K := weakQsTheta 1 H (c * R / ε)
      have hK_pos : 0 < K := weakQsTheta_pos le_rfl hH _
      have hcauchy_η : CauchySeq (fun n ↦ η' (sn n)) := hη'n_tend.cauchySeq
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hcauchy_η (δ' / (2 * K)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h_dist_half
      refine ⟨max N₁ N₂, fun n hn m hm ↦ ?_⟩
      by_contra! hge_ε
      have hn_dist := hN₂ n ((le_max_right N₁ N₂).trans hn)
      have hnm_dist := hN₁ n ((le_max_left N₁ N₂).trans hn) m ((le_max_left N₁ N₂).trans hm)
      have hu_R : dist (u n).1 x.1 ≤ R := hR_bound (sn n) (hsn_Ico n)
      have hR_nn : 0 ≤ R := dist_nonneg.trans hu_R
      obtain ⟨γn, hγn, hγn_len⟩ := (isQuasiconvexSpace_iff.mp hqX).2 (u n).1 trivial x.1 trivial
      have hγn_L : (eVariationOn γn (Icc 0 1)).toReal ≤ c * R := by
        have h1 := ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg (zero_le_one.trans hc) dist_nonneg) hγn_len
        have h2 : c * dist (u n).1 x.1 ≤ c * R := mul_le_mul_of_nonneg_left hu_R (by linarith)
        linarith
      have hγn_maps : MapsTo γn (Icc 0 1) D := fun v hv ↦ by
        apply hball_sub
        rw [mem_ball, dist_comm]
        have hed : edist (γn 0) (γn v) ≤ eVariationOn γn (Icc 0 1) :=
          (hγn.subcurve ⟨le_rfl, zero_le_one⟩ hv).isCurveJoining.edist_le.trans <| by
            rw [eVariationOn_affineSubcurve_eq]
            exact eVariationOn.mono γn (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hv)
        rw [hγn.isCurveJoining.source, edist_dist] at hed
        have hd := (ENNReal.ofReal_le_iff_le_toReal hγn.boundedVariationOn).mp hed
        have htri := dist_triangle x.1 (u n).1 (γn v)
        rw [dist_comm x.1 (u n).1] at htri
        have hcR_lt : (c + 1) * R < δ / c := by
          have h1 : c * (c + 1) ≤ 2 * c ^ 2 := by nlinarith
          have h2 : c * ((c + 1) * R) ≤ 2 * c ^ 2 * R := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hR_nn
          have h3 : R * (2 * c ^ 2) < δ := (lt_div_iff₀ (by positivity : 0 < 2 * c ^ 2)).mp hR_lt
          exact (lt_div_iff₀ (by linarith : 0 < c)).mpr (by nlinarith)
        linarith
      have hγn_in : IsRectifiableCurveIn D γn (u n).1 x.1 :=
        ⟨hγn.isCurveJoining, hγn.boundedVariationOn, hγn_maps⟩
      have hlen_u : (eVariationOn γn (Icc 0 1)).toReal ≤ (c * R / ε) * dist (u n).1 (u m).1 := by
        have h1 : (c * R / ε) * ε ≤ (c * R / ε) * dist (u n).1 (u m).1 :=
          mul_le_mul_of_nonneg_left hge_ε
            (div_nonneg (mul_nonneg (zero_le_one.trans hc) hR_nn) hε.le)
        have h2 : (c * R / ε) * ε = c * R := by field_simp
        linarith
      have hcurve := dist_le_weakQsTheta_along_curve hg (x := u n) (y := x) (z := u m) hγn_in hlen_u
      change dist (g x).1 (g (u n)).1 ≤ K * dist (g (u m)).1 (g (u n)).1 at hcurve
      have hgun : (g (u n)).1 = η' (sn n) := by simp [u]
      have hgum : (g (u m)).1 = η' (sn m) := by simp [u]
      rw [hgun, hgum, dist_comm (η' (sn m)) (η' (sn n))] at hcurve
      have hmul : K * dist (η' (sn n)) (η' (sn m)) < K * (δ' / (2 * K)) :=
        mul_lt_mul_of_pos_left hnm_dist hK_pos
      have heq : K * (δ' / (2 * K)) = δ' / 2 := by field_simp
      linarith
    obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hu_dist : dist u_lim x.1 ≤ R := by
      have hlim : Filter.Tendsto (fun n ↦ dist (u n).1 x.1) Filter.atTop (𝓝 (dist u_lim x.1)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hu_lim
      exact le_of_tendsto hlim (.of_forall fun n ↦ hR_bound (sn n) (hsn_Ico n))
    have hu_in_D : u_lim ∈ D := by
      apply hball_sub
      rw [mem_ball]
      have h1 : c ≤ 2 * c ^ 2 := by nlinarith
      have h2 : δ / (2 * c ^ 2) ≤ δ / c := div_le_div_of_nonneg_left hδ.le (by linarith) h1
      linarith
    have hu_sub_tend : Filter.Tendsto u Filter.atTop (𝓝 ⟨u_lim, hu_in_D⟩) :=
      tendsto_subtype_rng.mpr hu_lim
    have hgu_tend : Filter.Tendsto (fun n ↦ (g (u n)).1) Filter.atTop
        (𝓝 (g ⟨u_lim, hu_in_D⟩).1) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        (g.continuous.continuousAt.tendsto.comp hu_sub_tend)
    have heq_lim : η' 1 = (g ⟨u_lim, hu_in_D⟩).1 :=
      tendsto_nhds_unique (by simpa [u] using hη'n_tend) hgu_tend
    exact hη'1_not (heq_lim ▸ (g ⟨u_lim, hu_in_D⟩).2)
  have hdist_le : dist (g x).1 (g y).1 ≤ δ' / (3 * c) := by
    have h1 : t * δ' ≤ (1 / (3 * c)) * δ' := mul_le_mul_of_nonneg_right ht_le_c hδ'.le
    linarith [show (1 / (3 * c)) * δ' = δ' / (3 * c) by ring]
  have hll := (ll_11_le hqY hD' (g x).2 (g y).2 (Or.inl hdist_le)).2
  have hdiv : dist (g x).1 (g y).1 / δ' ≤ t := (div_le_iff₀ hδ').mpr hdist_lt_δ'.le
  calc qhDist D' (g x).1 (g y).1
      ≤ 3 * c * (dist (g x).1 (g y).1 / δ') := hll
    _ ≤ 3 * c * t := mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = 3 * c * B / (-Real.log (2 * s) - A) := by dsimp [t]; ring

/-- Semisolid part of Huang–Liu (`[HL]` Theorem 1.6): if `X` is complete `c`-quasiconvex, `Y` is
`c`-quasiconvex, `D ⊆ X` and `D' ⊆ Y` are proper domains, and `g : D ≃ₜ D'` and `g.symm` are both
weakly `H`-quasisymmetric, then `g` is `(hlPhi c H)`-semisolid. -/
theorem isSemisolid_of_weaklyQuasisymmetric {c H : ℝ} [CompleteSpace X]
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c) {D : Set X} {D' : Set Y}
    (hD : IsProperDomain D) (hD' : IsProperDomain D') (g : D ≃ₜ D')
    (hg : IsWeaklyQuasisymmetricWith H (fun x : D ↦ (g x : Y)))
    (hgi : IsWeaklyQuasisymmetricWith H (fun y : D' ↦ (g.symm y : X))) :
    IsSemisolid (hlPhi c H) g := by
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hH : 1 ≤ H := hg.1
  have hphi := isDistortionHomeo_hlPhi hc hH
  refine ⟨hphi, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp [hlPhi]
  · set s := qhDist D x.1 y.1
    set r₀ := hlThresh c H
    have hr₀ : 0 < r₀ := hlThresh_pos c H
    have hloc : ∀ a b : D, qhDist D a.1 b.1 ≤ r₀ → qhDist D' (g a).1 (g b).1 ≤ 1 := fun a b hab ↦ by
      rcases eq_or_ne a b with rfl | hab_ne
      · simp
      · have hloc_b := hl_local_bound hqX hqY hD hD' hg hgi hab_ne hab
        have hpos : 0 < qhDist D a.1 b.1 :=
          qhDist_pos_of_ne hqX hD a.2 b.2 (Subtype.coe_ne_coe.mpr hab_ne)
        have hden_ge := hlLogDen_ge hpos hab
        have hden_pos := hlLogDen_pos hc hH hpos hab
        have hB := hlExpB_pos hc hH
        have hle1 : 3 * c * hlExpB c H / (-Real.log (2 * qhDist D a.1 b.1) - hlExpA c H) ≤ 1 :=
          (div_le_one hden_pos).mpr hden_ge
        exact hloc_b.trans hle1
    by_cases hs : s ≤ r₀
    · have hloc_xy := hl_local_bound hqX hqY hD hD' hg hgi hne hs
      have hs_pos : 0 < s := qhDist_pos_of_ne hqX hD x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
      have heq_phi : hlPhi c H s = s + 9 * c * hlExpB c H / (-Real.log (2 * s) - hlExpA c H) := by
        dsimp [hlPhi, r₀]; split_ifs <;> linarith
      rw [heq_phi]
      have h1 : 3 * c * hlExpB c H / (-Real.log (2 * s) - hlExpA c H) ≤
          9 * c * hlExpB c H / (-Real.log (2 * s) - hlExpA c H) := by
        have hB := hlExpB_pos hc hH
        have hden := hlLogDen_pos hc hH hs_pos hs
        refine div_le_div_of_nonneg_right (by nlinarith) hden.le
      linarith
    · push Not at hs
      have hsub := qhDist_image_le_of_local_bound hqX hqY hD hD' hr₀ zero_le_one hloc x y
      rw [mul_one] at hsub
      have hfloor : ((Nat.floor (2 * s / r₀) + 1 : ℕ) : ℝ) ≤ 2 * s / r₀ + 1 := by
        push_cast
        have hle := Nat.floor_le
          (div_nonneg (mul_nonneg zero_le_two (qhDist_nonneg D x.1 y.1)) hr₀.le)
        linarith
      have hlin : 2 * s / r₀ + 1 ≤ (r₀ + 3) + (2 / r₀) * (s - r₀) := by
        have : (r₀ + 3) + (2 / r₀) * (s - r₀) = 2 * s / r₀ + 1 + r₀ := by
          field_simp; ring
        linarith
      have heq_phi : hlPhi c H s = (r₀ + 3) + (2 / r₀) * (s - r₀) := by
        dsimp [hlPhi, r₀]; split_ifs with h0 hle <;> [linarith; linarith; rfl]
      rw [heq_phi]
      exact hsub.trans (hfloor.trans hlin)

/-- Huang–Liu (`[HL]` Theorem 1.6): if `X` and `Y` are complete `c`-quasiconvex metric spaces,
`D ⊆ X` and `D' ⊆ Y` are proper domains, and `g : D ≃ₜ D'` and `g.symm` are both weakly
`H`-quasisymmetric, then `g` is `(hlPhi c H)`-solid. -/
theorem isSolidMap_of_weaklyQuasisymmetric {c H : ℝ} [CompleteSpace X] [CompleteSpace Y]
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c) {D : Set X} {D' : Set Y}
    (hD : IsProperDomain D) (hD' : IsProperDomain D') (g : D ≃ₜ D')
    (hg : IsWeaklyQuasisymmetricWith H (fun x : D ↦ (g x : Y)))
    (hgi : IsWeaklyQuasisymmetricWith H (fun y : D' ↦ (g.symm y : X))) :
    IsSolidMap (hlPhi c H) g :=
  ⟨isSemisolid_of_weaklyQuasisymmetric hqX hqY hD hD' g hg hgi,
    isSemisolid_of_weaklyQuasisymmetric hqY hqX hD' hD g.symm hgi hg⟩

/-- `[HWZ]` Theorem 1: every freely `φ`-quasiconformal homeomorphism `f : G ≃ₜ G'` between proper
domains of quasiconvex spaces is fully `(max 1 (2 * φ 1), φ 1)`-coarsely quasihyperbolic. -/
theorem isFullyCoarselyQH_of_isFreelyQuasiconformal {c c' : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c') {G : Set X} {G' : Set Y}
    (hG : IsProperDomain G) (hG' : IsProperDomain G') {f : G ≃ₜ G'}
    (hf : IsFreelyQuasiconformal φ f) :
    IsFullyCoarselyQH (max 1 (2 * φ 1)) (φ 1) f := by
  have hφ1 : 0 ≤ φ 1 := hf.1.1.nonneg zero_le_one
  refine isFullyCoarselyQH_iff.mpr ⟨le_max_left _ _, hφ1, fun D hDG hDom ↦ ?_⟩
  have hD_prop : IsProperDomain D :=
    ⟨hDom, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩
  have hD'_prop : IsProperDomain (homeoImage f D) := isProperDomain_homeoImage f hG' hDG hDom
  have hsol := hf.2 D hDG hDom
  have hM_pos : 0 < max 1 (2 * φ 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hloc_fwd : ∀ a b : D, qhDist D a.1 b.1 ≤ 1 →
      qhDist (homeoImage f D) ((restrictHomeo f hDG a : homeoImage f D) : Y)
        ((restrictHomeo f hDG b : homeoImage f D) : Y) ≤ φ 1 := fun a b hab ↦
    (hsol.1.2 a b).trans (hf.1.1.2.1.monotoneOn (qhDist_nonneg D _ _) zero_le_one hab)
  have hloc_bwd : ∀ a' b' : homeoImage f D, qhDist (homeoImage f D) a'.1 b'.1 ≤ 1 →
      qhDist D (((restrictHomeo f hDG).symm a' : D) : X)
        (((restrictHomeo f hDG).symm b' : D) : X) ≤ φ 1 := fun a' b' hab' ↦
    (hsol.2.2 a' b').trans (hf.1.1.2.1.monotoneOn (qhDist_nonneg (homeoImage f D) _ _)
      zero_le_one hab')
  refine isCoarselyQH_iff.mpr ⟨le_max_left _ _, hφ1, fun x y ↦ ?_⟩
  have hupp := qhDist_image_le_of_local_bound hqX hqY hD_prop hD'_prop zero_lt_one hφ1 hloc_fwd x y
  have hfloor_fwd : ((Nat.floor (2 * qhDist D x.1 y.1 / 1) + 1 : ℕ) : ℝ) * φ 1 ≤
      max 1 (2 * φ 1) * qhDist D x.1 y.1 + φ 1 := by
    have hfl : ((Nat.floor (2 * qhDist D x.1 y.1 / 1) : ℕ) : ℝ) ≤ 2 * qhDist D x.1 y.1 := by
      simpa only [div_one] using Nat.floor_le (mul_nonneg zero_le_two (qhDist_nonneg D _ _))
    push_cast
    have h1 : (↑⌊2 * qhDist D x.1 y.1 / 1⌋₊ + 1 : ℝ) * φ 1 ≤ (2 * qhDist D x.1 y.1 + 1) * φ 1 :=
      mul_le_mul_of_nonneg_right (by linarith) hφ1
    have h2 : 2 * φ 1 * qhDist D x.1 y.1 ≤ max 1 (2 * φ 1) * qhDist D x.1 y.1 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (qhDist_nonneg D _ _)
    linarith
  have hlow_raw := qhDist_image_le_of_local_bound hqY hqX hD'_prop hD_prop zero_lt_one hφ1 hloc_bwd
    (restrictHomeo f hDG x) (restrictHomeo f hDG y)
  simp only [Homeomorph.symm_apply_apply] at hlow_raw
  have hfloor_bwd : ((Nat.floor (2 * qhDist (homeoImage f D)
      ((restrictHomeo f hDG x : homeoImage f D) : Y)
      ((restrictHomeo f hDG y : homeoImage f D) : Y) / 1) + 1 : ℕ) : ℝ) * φ 1 ≤
      max 1 (2 * φ 1) * qhDist (homeoImage f D)
        ((restrictHomeo f hDG x : homeoImage f D) : Y)
        ((restrictHomeo f hDG y : homeoImage f D) : Y) + φ 1 := by
    have hfl : ((Nat.floor (2 * qhDist (homeoImage f D)
        ((restrictHomeo f hDG x : homeoImage f D) : Y)
        ((restrictHomeo f hDG y : homeoImage f D) : Y) / 1) : ℕ) : ℝ) ≤
        2 * qhDist (homeoImage f D) ((restrictHomeo f hDG x : homeoImage f D) : Y)
          ((restrictHomeo f hDG y : homeoImage f D) : Y) := by
      simpa only [div_one] using Nat.floor_le (mul_nonneg zero_le_two
        (qhDist_nonneg (homeoImage f D) _ _))
    push_cast
    have h1 : (↑⌊2 * qhDist (homeoImage f D)
        ((restrictHomeo f hDG x : homeoImage f D) : Y)
        ((restrictHomeo f hDG y : homeoImage f D) : Y) / 1⌋₊ + 1 : ℝ) * φ 1 ≤
        (2 * qhDist (homeoImage f D) ((restrictHomeo f hDG x : homeoImage f D) : Y)
          ((restrictHomeo f hDG y : homeoImage f D) : Y) + 1) * φ 1 :=
      mul_le_mul_of_nonneg_right (by linarith) hφ1
    have h2 : 2 * φ 1 * qhDist (homeoImage f D)
        ((restrictHomeo f hDG x : homeoImage f D) : Y)
        ((restrictHomeo f hDG y : homeoImage f D) : Y) ≤
        max 1 (2 * φ 1) * qhDist (homeoImage f D)
          ((restrictHomeo f hDG x : homeoImage f D) : Y)
          ((restrictHomeo f hDG y : homeoImage f D) : Y) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (qhDist_nonneg (homeoImage f D) _ _)
    linarith
  exact ⟨(div_le_iff₀ hM_pos).mpr (by linarith [hlow_raw.trans hfloor_bwd]), hupp.trans hfloor_fwd⟩

/-- Lemma `\label{ll-000}` (`main.tex:802-812`): if `X` and `Y` are complete `c`-quasiconvex
metric spaces, `G ⊊ X` and `G' ⊊ Y` are proper domains, and both `f : G ≃ₜ G'` and `f.symm` are
weakly `H`-quasisymmetric, then `f` is `(hlPhi c H)`-FQC and fully `(M, C)`-coarsely
quasihyperbolic with `M = max 1 (2 * hlPhi c H 1)` and `C = hlPhi c H 1`. -/
theorem ll_000 {c H : ℝ} [CompleteSpace X] [CompleteSpace Y] (hqX : IsQuasiconvexSpace X c)
    (hqY : IsQuasiconvexSpace Y c) {G : Set X} {G' : Set Y} (hG : IsProperDomain G)
    (hG' : IsProperDomain G') (f : G ≃ₜ G')
    (hf : IsWeaklyQuasisymmetricWith H (fun x : G ↦ (f x : Y)))
    (hfi : IsWeaklyQuasisymmetricWith H (fun y : G' ↦ (f.symm y : X))) :
    IsFreelyQuasiconformal (hlPhi c H) f ∧
      IsFullyCoarselyQH (max 1 (2 * hlPhi c H 1)) (hlPhi c H 1) f := by
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hH : 1 ≤ H := hf.1
  have hfqc : IsFreelyQuasiconformal (hlPhi c H) f := by
    refine ⟨isDistortionHomeo_hlPhi hc hH, fun D hDG hDom ↦ ?_⟩
    have hD_prop : IsProperDomain D :=
      ⟨hDom, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩
    have hD'_prop : IsProperDomain (homeoImage f D) := isProperDomain_homeoImage f hG' hDG hDom
    have hg : IsWeaklyQuasisymmetricWith H
        (fun x : D ↦ ((restrictHomeo f hDG x : homeoImage f D) : Y)) := by
      simpa only [restrictHomeo_coe_apply] using IsWeaklyQuasisymmetricWith.restrict_subset hf hDG
    have hD'_sub : homeoImage f D ⊆ G' := homeoImage_subset f D
    have hgi : IsWeaklyQuasisymmetricWith H
        (fun y : homeoImage f D ↦ (((restrictHomeo f hDG).symm y : D) : X)) := by
      simpa only [restrictHomeo_symm_coe_apply] using
        IsWeaklyQuasisymmetricWith.restrict_subset hfi hD'_sub
    exact isSolidMap_of_weaklyQuasisymmetric hqX hqY hD_prop hD'_prop (restrictHomeo f hDG) hg hgi
  exact ⟨hfqc, isFullyCoarselyQH_of_isFreelyQuasiconformal hqX hqY hG hG' hfqc⟩

end WeakQsToFqcAndCqh

end Papers.arxiv_1501_07375
