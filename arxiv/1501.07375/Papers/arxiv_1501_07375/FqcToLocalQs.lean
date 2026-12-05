module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.QuasisymmetricBridge

/-!
# Local Quasisymmetry of Freely Quasiconformal Mappings (`[HWZ]` Thm 2 and `\label{LHWZ-lem2}`)

Local quasisymmetry on frontier-distance balls for freely quasiconformal homeomorphisms between
proper domains of quasiconvex spaces (`[HWZ]` Theorem 2) and Lemma `\label{LHWZ-lem2}` from
Section 4.1 (`main.tex:1060-1090`) of Y. Li, M. Huang, X. Wang, and Q. Zhou, *On the subinvariance
of uniform domains in metric spaces* (`arXiv:1501.07375`).

## Main declarations

- **Constants & distortion function**: `hwzDelta0`, `hwzK0`, `hwzA1`, `hwzH1`, `hwzAlpha`,
  `hwzEta`, `isDistortionFun_hwzEta`.
- **Local quasisymmetry & Section 4.1 auxiliary result**:
  `isQuasisymmetricWith_ball_of_isFreelyQuasiconformal`, `LHWZ_lem2`.

## Source correspondence

Read against `main.tex`:

- `\label{LHWZ-lem2}`, `\label{mon-2}` (`main.tex:1060-1090`, citing `[HWZ]`
  Thms 1 and 2): `hwzDelta0`, `hwzK0`, `hwzA1`, `hwzH1`, `hwzAlpha`, `hwzEta`,
  `isDistortionFun_hwzEta`, `isQuasisymmetricWith_ball_of_isFreelyQuasiconformal`, `LHWZ_lem2`
  (generalized by omitting the redundant completeness, non-point-cut, locally John, and `G'`
  uniformity hypotheses).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### `[HWZ]` Theorem 2 and Lemma `\label{LHWZ-lem2}` -/

section FqcToLocalQs

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Positive parameter `δ₀(c, φ)` satisfying `φ(δ₀) = log (1 + 1 / (4 * c^2))` when `φ` is a
distortion homeomorphism and `1 ≤ c`. -/
noncomputable def hwzDelta0 (c : ℝ) (φ : ℝ → ℝ) : ℝ :=
  sInf {s ∈ Ici (0 : ℝ) | Real.log (1 + 1 / (4 * c ^ 2)) ≤ φ s}

private lemma hwzDelta0_spec {c : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hφ : IsDistortionHomeo φ) :
    0 < hwzDelta0 c φ ∧ φ (hwzDelta0 c φ) = Real.log (1 + 1 / (4 * c ^ 2)) := by
  set L := Real.log (1 + 1 / (4 * c ^ 2))
  have hL_pos : 0 < L := Real.log_pos <| by
    have : 0 < 1 / (4 * c ^ 2) := by positivity
    linarith
  set S := {s ∈ Ici (0 : ℝ) | L ≤ φ s}
  have hS_ne : S.Nonempty := ⟨L, hL_pos.le, hφ.2 L hL_pos.le⟩
  have hS_closed : IsClosed S := hφ.1.1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hmem : hwzDelta0 c φ ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ hs ↦ hs.1⟩
  have hpos : 0 < hwzDelta0 c φ := by
    refine lt_of_le_of_ne hmem.1 ?_
    intro h0
    have h1 := hmem.2
    rw [← h0, hφ.1.2.2.1] at h1
    linarith
  obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hL_pos.le (hφ.1.1.mono Icc_subset_Ici_self)
    (show L ∈ Icc (φ 0) (φ L) by rw [hφ.1.2.2.1]; exact ⟨hL_pos.le, hφ.2 L hL_pos.le⟩)
  have hu_le : hwzDelta0 c φ ≤ u := csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨hu.1, hu_eq.ge⟩
  have hle : φ (hwzDelta0 c φ) ≤ L :=
    hu_eq ▸ hφ.1.2.1.monotoneOn hmem.1 hu.1 hu_le
  exact ⟨hpos, le_antisymm hle hmem.2⟩

/-- Frontier-distance control factor `K₀(c, φ) = max (3 * c) (3 * c / hwzDelta0 c φ)`. -/
noncomputable def hwzK0 (c : ℝ) (φ : ℝ → ℝ) : ℝ := max (3 * c) (3 * c / hwzDelta0 c φ)

/-- Auxiliary constant `A₁(c, φ) = K₀(c, φ) * (exp (φ (3 / 4)) - 1)`. -/
noncomputable def hwzA1 (c : ℝ) (φ : ℝ → ℝ) : ℝ := hwzK0 c φ * (Real.exp (φ (3 / 4)) - 1)

/-- Local weak-quasisymmetry constant `H₁(c, φ) = max 1 (A₁(c, φ))`. -/
noncomputable def hwzH1 (c : ℝ) (φ : ℝ → ℝ) : ℝ := max 1 (hwzA1 c φ)

/-- Scaling factor `α(c, φ) = weakQsTheta 1 (H₁(c, φ)) c / A₁(c, φ) > 1` gluing the `[0, 1]` and
`[1, ∞)` pieces of `hwzEta`. -/
noncomputable def hwzAlpha (c : ℝ) (φ : ℝ → ℝ) : ℝ :=
  weakQsTheta 1 (hwzH1 c φ) c / hwzA1 c φ

/-- Explicit quasisymmetry distortion function `hwzEta c φ : ℝ → ℝ` for `[HWZ]` Thm 2 and
`\label{LHWZ-lem2}`. -/
noncomputable def hwzEta (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then hwzAlpha c φ * hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1)
  else weakQsTheta 1 (hwzH1 c φ) (c * t)

private lemma hwzK0_pos {c : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) : 0 < hwzK0 c φ :=
  lt_max_of_lt_left (by linarith)

private lemma hwzA1_pos {c : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hφ : IsDistortionHomeo φ) :
    0 < hwzA1 c φ := by
  have hK := hwzK0_pos (φ := φ) hc
  have hφ34 : 0 < φ (3 / 4) := lt_of_lt_of_le (by norm_num) (hφ.2 (3 / 4) (by norm_num))
  have hexp : 0 < Real.exp (φ (3 / 4)) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hφ34)
  exact mul_pos hK hexp

private lemma hwzOne_lt_alpha {c : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hφ : IsDistortionHomeo φ) :
    1 < hwzAlpha c φ := by
  have hA := hwzA1_pos hc hφ
  have hH1 : 1 ≤ hwzH1 c φ := le_max_left _ _
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hth : 2 * hwzH1 c φ ≤ weakQsTheta 1 (hwzH1 c φ) c := by
    rw [weakQsTheta_of_nonneg hc0, one_mul]
    have h2 : 2 ≤ c + 1 := by linarith
    have hp : hwzH1 c φ ≤ hwzH1 c φ ^ (c + 1) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hH1 (by linarith : 1 ≤ c + 1)
    nlinarith [Real.rpow_nonneg (zero_le_one.trans hH1) (c + 1)]
  have hA_le : hwzA1 c φ ≤ hwzH1 c φ := le_max_right _ _
  exact (one_lt_div hA).mpr (by linarith)

/-- `hwzEta c φ` is a distortion function (`IsDistortionFun`) when `1 ≤ c` and
`IsDistortionHomeo φ`. -/
theorem isDistortionFun_hwzEta {c : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hφ : IsDistortionHomeo φ) :
    IsDistortionFun (hwzEta c φ) := by
  have hK := hwzK0_pos (φ := φ) hc
  have hA := hwzA1_pos hc hφ
  have hα := hwzOne_lt_alpha hc hφ
  have hH1 : 1 ≤ hwzH1 c φ := le_max_left _ _
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  let f₁ : ℝ → ℝ := fun t ↦ hwzAlpha c φ * hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1)
  let f₂ : ℝ → ℝ := fun t ↦ weakQsTheta 1 (hwzH1 c φ) (c * t)
  have hf₁_eq : EqOn (hwzEta c φ) f₁ (Icc 0 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [hwzEta, f₁, hφ.1.2.2.1]
    · dsimp [hwzEta, f₁]; split_ifs <;> [linarith; rfl; linarith [ht.2]]
  have hf₂_eq : EqOn (hwzEta c φ) f₂ (Ici 1) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_gt
    · have h1 : hwzEta c φ 1 = hwzAlpha c φ * hwzA1 c φ := by
        rw [hwzEta, ite_eq_right (by norm_num), ite_eq_left le_rfl, mul_one, hwzA1, mul_assoc]
      rw [h1, hwzAlpha, div_mul_cancel₀ _ hA.ne']
      dsimp [f₂]
      rw [mul_one]
    · rw [hwzEta, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hf₁_cont : ContinuousOn f₁ (Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ continuousOn_const)
    refine Real.continuous_exp.continuousOn.comp (hφ.1.1.comp
      (continuous_const.mul continuous_id).continuousOn fun t ht ↦
        mul_nonneg (by norm_num) ht.1) (fun _ _ ↦ mem_univ _)
  have hf₂_cont : ContinuousOn f₂ (Ici 1) :=
    ((continuous_weakQsTheta (zero_lt_one.trans_le hH1)).comp
      (continuous_const.mul continuous_id)).continuousOn
  have hcont : ContinuousOn (hwzEta c φ) (Ici 0) := by
    rw [← Icc_union_Ici_eq_Ici (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (hf₁_cont.congr hf₁_eq).union_of_isClosed (hf₂_cont.congr hf₂_eq)
      isClosed_Icc isClosed_Ici
  have hf₁_mono : StrictMonoOn f₁ (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    dsimp [f₁]
    have hmul : (3 / 4 : ℝ) * t₁ < (3 / 4 : ℝ) * t₂ := mul_lt_mul_of_pos_left hlt (by norm_num)
    have hφ_lt : φ ((3 / 4) * t₁) < φ ((3 / 4) * t₂) :=
      hφ.1.2.1 (mul_nonneg (by norm_num) ht₁.1) (mul_nonneg (by norm_num) ht₂.1) hmul
    have hexp_lt : Real.exp (φ ((3 / 4) * t₁)) - 1 < Real.exp (φ ((3 / 4) * t₂)) - 1 :=
      sub_lt_sub_right (Real.exp_lt_exp.mpr hφ_lt) 1
    exact mul_lt_mul_of_pos_left hexp_lt (mul_pos (zero_lt_one.trans hα) hK)
  have hf₂_mono : StrictMonoOn f₂ (Ici 1) := fun t₁ ht₁ t₂ ht₂ hlt ↦
    weakQsTheta_strictMonoOn le_rfl hH1 (mul_nonneg hc_pos.le (zero_le_one.trans ht₁))
      (mul_nonneg hc_pos.le (zero_le_one.trans ht₂)) (mul_lt_mul_of_pos_left hlt hc_pos)
  have hmono : StrictMonoOn (hwzEta c φ) (Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    by_cases h1 : t₁ ≤ 1 <;> by_cases h2 : t₂ ≤ 1
    · rw [hf₁_eq ⟨ht₁, h1⟩, hf₁_eq ⟨ht₂, h2⟩]; exact hf₁_mono ⟨ht₁, h1⟩ ⟨ht₂, h2⟩ hlt
    · push Not at h2
      have hle1 : hwzEta c φ t₁ ≤ hwzEta c φ 1 := by
        rcases h1.eq_or_lt with rfl | h1_lt
        · exact le_rfl
        · rw [hf₁_eq ⟨ht₁, h1⟩, hf₁_eq ⟨zero_le_one, le_rfl⟩]
          exact (hf₁_mono ⟨ht₁, h1⟩ ⟨zero_le_one, le_rfl⟩ h1_lt).le
      have hgt1 : hwzEta c φ 1 < hwzEta c φ t₂ := by
        rw [hf₂_eq (le_rfl : (1 : ℝ) ∈ Ici 1), hf₂_eq h2.le]
        exact hf₂_mono le_rfl h2.le h2
      exact hle1.trans_lt hgt1
    · exact absurd (hlt.trans_le h2).le h1
    · push Not at h1 h2
      rw [hf₂_eq h1.le, hf₂_eq h2.le]; exact hf₂_mono h1.le h2.le hlt
  have hzero : hwzEta c φ 0 = 0 := by simp [hwzEta]
  have htend : Filter.Tendsto (hwzEta c φ) Filter.atTop Filter.atTop := by
    have hev : hwzEta c φ =ᶠ[Filter.atTop] f₂ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact hf₂_eq ht
    rw [tendsto_congr' hev]
    exact (tendsto_weakQsTheta_atTop le_rfl hH1).comp (tendsto_id.const_mul_atTop hc_pos)
  exact ⟨hcont, hmono, hzero, htend⟩

/-- `[HWZ]` Theorem 2 (local quasisymmetry from free quasiconformality): if `X` and `Y` are
`c`-quasiconvex metric spaces, `G ⊊ X` and `G' ⊊ Y` are proper domains, and `f : G ≃ₜ G'` is
`φ`-FQC, then for `q = 1 / (48 * c^4)` and every `x₀ : G`, the restriction of `f` to
`ball x₀.1 (q * frontierDist G x₀.1)` is `(hwzEta c φ)`-quasisymmetric. -/
theorem isQuasisymmetricWith_ball_of_isFreelyQuasiconformal {c : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c) {G : Set X} {G' : Set Y}
    (hG : IsProperDomain G) (hG' : IsProperDomain G') {f : G ≃ₜ G'}
    (hf : IsFreelyQuasiconformal φ f) (x₀ : G)
    (hsub : ball x₀.1 (1 / (48 * c ^ 4) * frontierDist G x₀.1) ⊆ G) :
    IsQuasisymmetricWith (hwzEta c φ)
      (fun z : ball x₀.1 (1 / (48 * c ^ 4) * frontierDist G x₀.1) ↦ (f ⟨z.1, hsub z.2⟩ : Y)) := by
  have : Nonempty X := ⟨x₀.1⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨(f x₀).1⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  set q : ℝ := 1 / (48 * c ^ 4)
  have hq_pos : 0 < q := by positivity
  set δ₀ := frontierDist G x₀.1
  have hδ₀ : 0 < δ₀ := frontierDist_pos_of_isProperDomain hG x₀.2
  set B₀ := ball x₀.1 (q * δ₀)
  set B₁ := ball x₀.1 (3 * c * q * δ₀)
  have h3cq_le : 3 * c * q * δ₀ ≤ δ₀ / c := by
    have hc2 : 1 ≤ 16 * c ^ 2 := by nlinarith
    calc 3 * c * (1 / (48 * c ^ 4)) * δ₀
        = δ₀ / (16 * c ^ 3) := by field_simp; ring
      _ ≤ δ₀ / c := div_le_div_of_nonneg_left hδ₀.le hc_pos (by nlinarith [hc2])
  have hB₁_sub : B₁ ⊆ G := ball_div_subset_of_isQuasiconvexSpace hqX hG x₀.2 h3cq_le
  have hB₀_B₁ : B₀ ⊆ B₁ := ball_subset_ball (by
    have h13c : 1 ≤ 3 * c := by linarith
    nlinarith [mul_pos hq_pos hδ₀])
  have hemb : Topology.IsEmbedding
      (fun z : B₀ ↦ (f ⟨z.1, hsub z.2⟩ : Y)) :=
    Topology.IsEmbedding.subtypeVal.comp
      (f.isEmbedding.comp (Topology.IsEmbedding.of_comp (continuous_inclusion hsub)
        continuous_subtype_val Topology.IsEmbedding.subtypeVal))
  have hlocal_B₁ : ∀ (x : X) (hx : x ∈ B₁) (a : X) (ha : a ∈ B₁) (b : X) (hb : b ∈ B₁),
      ∀ t : ℝ, 0 < t → t ≤ 1 → x ≠ b → dist x a ≤ t * dist x b →
      dist (f ⟨x, hB₁_sub hx⟩ : Y) (f ⟨a, hB₁_sub ha⟩ : Y) ≤
        hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1) *
          dist (f ⟨x, hB₁_sub hx⟩ : Y) (f ⟨b, hB₁_sub hb⟩ : Y) := by
    intro x hxB₁ a haB₁ b hbB₁ t ht0 ht1 hxb hdist
    have hxG := hB₁_sub hxB₁
    have haG := hB₁_sub haB₁
    have hbG := hB₁_sub hbB₁
    set r := dist x b
    have hr : 0 < r := dist_pos.mpr hxb
    set R := 4 * c ^ 2 * r
    have hR : 0 < R := by positivity
    have hx_dist : dist x x₀.1 < 3 * c * q * δ₀ := hxB₁
    have hb_dist : dist b x₀.1 < 3 * c * q * δ₀ := hbB₁
    have hxb_lt : r < 6 * c * q * δ₀ := by
      have := dist_triangle x x₀.1 b
      rw [dist_comm x₀.1 b] at this
      linarith
    have hδx_ge : (15 / 16 : ℝ) * δ₀ < frontierDist G x := by
      have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le G x₀.1 x)
      rw [dist_comm x₀.1 x] at hlip
      have hc3 : 1 ≤ c ^ 3 := one_le_pow₀ hc
      have h3cq : 3 * c * q * δ₀ ≤ (1 / 16 : ℝ) * δ₀ := by
        calc 3 * c * (1 / (48 * c ^ 4)) * δ₀
            = δ₀ / (16 * c ^ 3) := by field_simp; ring
          _ ≤ δ₀ / 16 := div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
          _ = (1 / 16 : ℝ) * δ₀ := by ring
      linarith
    have hR_lt_div : R < frontierDist G x / c := by
      rw [lt_div_iff₀ hc_pos]
      have hcR : R * c = 4 * c ^ 3 * r := by dsimp [R]; ring
      have h6cq : 4 * c ^ 3 * (6 * c * q * δ₀) = (1 / 2 : ℝ) * δ₀ := by
        dsimp [q]; field_simp; ring
      have h1 : 4 * c ^ 3 * r < 4 * c ^ 3 * (6 * c * q * δ₀) :=
        mul_lt_mul_of_pos_left hxb_lt (by positivity)
      linarith
    have hR_lt_δ : R < frontierDist G x :=
      hR_lt_div.trans_le (div_le_self (frontierDist_nonneg G x) hc)
    obtain ⟨hD_dom, hxD, hD_sub, hD_inner⟩ := isDomain_joinedIn_ball hqX x hR
    set D : Set X := {z ∈ ball x R | JoinedIn (ball x R) x z}
    have hDG : D ⊆ G := lem_J hG.isOpen hD_sub hD_dom.isConnected hxD hxG hR_lt_δ.le
    have hD_prop : IsProperDomain D :=
      ⟨hD_dom, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩
    set D' := homeoImage f D
    have hD'_prop : IsProperDomain D' := isProperDomain_homeoImage f hG' hDG hD_dom
    have hinner_eq : R / c = 4 * c * r := by dsimp [R]; field_simp
    rw [hinner_eq] at hD_inner
    have hδD_ge : 4 * c * r ≤ frontierDist D x := by
      rw [frontierDist_def, le_infDist hD_prop.frontier_nonempty]
      intro w hw
      have hwD : w ∉ D := by rw [frontier, hD_dom.isOpen.interior_eq] at hw; exact hw.2
      have hwB : w ∉ ball x (4 * c * r) := fun h ↦ hwD (hD_inner h)
      rwa [mem_ball, dist_comm, not_lt] at hwB
    have hδD_le : frontierDist D x ≤ 4 * c ^ 2 * r := by
      obtain ⟨w, hw⟩ := hD_prop.frontier_nonempty
      have hw_cb : w ∈ closedBall x R :=
        closure_minimal (hD_sub.trans ball_subset_closedBall) isClosed_closedBall hw.1
      rw [mem_closedBall, dist_comm] at hw_cb
      exact (frontierDist_le_dist_of_mem_frontier hw).trans hw_cb
    have haD : a ∈ D := hD_inner (by
      rw [mem_ball, dist_comm]
      calc dist x a ≤ t * r := hdist
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right ht1 hr.le
        _ < 4 * c * r := by nlinarith)
    have hbD : b ∈ D := hD_inner (by
      rw [mem_ball, dist_comm]
      change r < 4 * c * r
      nlinarith)
    have hdist_a : dist x a ≤ frontierDist D x / (3 * c) := by
      have hda : dist x a ≤ r := hdist.trans (mul_le_of_le_one_left hr.le ht1)
      have hmul : dist x a * (3 * c) ≤ frontierDist D x := by nlinarith
      exact (le_div_iff₀ (by positivity : 0 < 3 * c)).mpr hmul
    have hk_xa : qhDist D x a ≤ (3 / 4) * t := by
      have hll := (ll_11_le hqX hD_prop hxD haD (Or.inl hdist_a)).2
      have hdiv : dist x a / frontierDist D x ≤ (t * r) / (4 * c * r) :=
        div_le_div₀ (by positivity) hdist (by positivity) hδD_ge
      have heq : 3 * c * ((t * r) / (4 * c * r)) = (3 / 4) * t := by
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have hr_ne : r ≠ 0 := hr.ne'
        field_simp
      exact hll.trans ((mul_le_mul_of_nonneg_left hdiv (by linarith)).trans_eq heq)
    have hsol := hf.2 D hDG hD_dom
    have hk'_xa : qhDist D' (f ⟨x, hxG⟩ : Y) (f ⟨a, haG⟩ : Y) ≤ φ ((3 / 4) * t) := by
      have h1 := hsol.1.2 ⟨x, hxD⟩ ⟨a, haD⟩
      rw [restrictHomeo_coe_apply, restrictHomeo_coe_apply] at h1
      exact h1.trans (hf.1.1.2.1.monotoneOn (qhDist_nonneg D _ _)
        (mul_nonneg (by norm_num) ht0.le) hk_xa)
    have hfin'_xa : qhEDist D' (f ⟨x, hxG⟩ : Y) (f ⟨a, haG⟩ : Y) ≠ ⊤ :=
      qhEDist_ne_top_of_isQuasiconvexSpace hqY hD'_prop ⟨⟨x, hxG⟩, hxD, rfl⟩ ⟨⟨a, haG⟩, haD, rfl⟩
    have hd'_xa : dist (f ⟨x, hxG⟩ : Y) (f ⟨a, haG⟩ : Y) ≤
        (Real.exp (φ ((3 / 4) * t)) - 1) * frontierDist D' (f ⟨x, hxG⟩ : Y) := by
      have hexp := dist_le_exp_qhDist_sub_one_mul hD'_prop hfin'_xa
      have hle_exp : Real.exp (qhDist D' (f ⟨x, hxG⟩ : Y) (f ⟨a, haG⟩ : Y)) - 1 ≤
          Real.exp (φ ((3 / 4) * t)) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hk'_xa) 1
      exact hexp.trans (mul_le_mul_of_nonneg_right hle_exp (frontierDist_nonneg D' _))
    have hk_xb_ge : Real.log (1 + 1 / (4 * c ^ 2)) ≤ qhDist D x b := by
      have hfin_xb := qhEDist_ne_top_of_isQuasiconvexSpace hqX hD_prop hxD hbD
      have hlog := log_one_add_dist_div_le_qhDist hD_prop hfin_xb
      have hmin_pos : 0 < min (frontierDist D x) (frontierDist D b) :=
        lt_min (frontierDist_pos_of_isProperDomain hD_prop hxD)
          (frontierDist_pos_of_isProperDomain hD_prop hbD)
      have hmin_le : min (frontierDist D x) (frontierDist D b) ≤ 4 * c ^ 2 * r :=
        (min_le_left _ _).trans hδD_le
      have hdiv_ge : 1 / (4 * c ^ 2) ≤ dist x b / min (frontierDist D x) (frontierDist D b) := by
        calc 1 / (4 * c ^ 2) = r / (4 * c ^ 2 * r) := by
              have hr_ne : r ≠ 0 := hr.ne'
              field_simp
          _ ≤ r / min (frontierDist D x) (frontierDist D b) :=
              div_le_div_of_nonneg_left hr.le hmin_pos hmin_le
      exact (Real.log_le_log (by positivity) (add_le_add_right hdiv_ge 1)).trans hlog
    obtain ⟨hδ0_pos, hδ0_eq⟩ := hwzDelta0_spec hc hf.1
    have hk'_xb_ge : hwzDelta0 c φ ≤ qhDist D' (f ⟨x, hxG⟩ : Y) (f ⟨b, hbG⟩ : Y) := by
      have h2 := hsol.2.2 (restrictHomeo f hDG ⟨x, hxD⟩) (restrictHomeo f hDG ⟨b, hbD⟩)
      simp only [Homeomorph.symm_apply_apply, restrictHomeo_coe_apply] at h2
      change qhDist D x b ≤ φ (qhDist D' (f ⟨x, hxG⟩ : Y) (f ⟨b, hbG⟩ : Y)) at h2
      have hφ_le : φ (hwzDelta0 c φ) ≤ φ (qhDist D' (f ⟨x, hxG⟩ : Y) (f ⟨b, hbG⟩ : Y)) :=
        hδ0_eq ▸ hk_xb_ge.trans h2
      by_contra! hlt
      exact hφ_le.not_gt (hf.1.1.2.1 (qhDist_nonneg D' _ _) hδ0_pos.le hlt)
    have hδ'_le : frontierDist D' (f ⟨x, hxG⟩ : Y) ≤
        hwzK0 c φ * dist (f ⟨x, hxG⟩ : Y) (f ⟨b, hbG⟩ : Y) := by
      set d' := dist (f ⟨x, hxG⟩ : Y) (f ⟨b, hbG⟩ : Y)
      set δ' := frontierDist D' (f ⟨x, hxG⟩ : Y)
      have hδ'_pos : 0 < δ' := frontierDist_pos_of_isProperDomain hD'_prop ⟨⟨x, hxG⟩, hxD, rfl⟩
      by_cases hsmall : d' ≤ δ' / (3 * c)
      · have hll' := (ll_11_le hqY hD'_prop ⟨⟨x, hxG⟩, hxD, rfl⟩ ⟨⟨b, hbG⟩, hbD, rfl⟩
          (Or.inl hsmall)).2
        have h1 : hwzDelta0 c φ ≤ 3 * c * (d' / δ') := hk'_xb_ge.trans hll'
        have h2 : δ' ≤ (3 * c / hwzDelta0 c φ) * d' := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ0_pos]
          have h1' := (le_div_iff₀ hδ'_pos).mp
            (by linarith [show 3 * c * (d' / δ') = (3 * c * d') / δ' by ring] :
              hwzDelta0 c φ ≤ (3 * c * d') / δ')
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
      · push Not at hsmall
        have h1 : δ' ≤ (3 * c) * d' :=
          ((div_le_iff₀ (by positivity : 0 < 3 * c)).mp hsmall.le).trans_eq (by ring)
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    calc dist (f ⟨x, hxG⟩ : Y) (f ⟨a, haG⟩ : Y)
        ≤ (Real.exp (φ ((3 / 4) * t)) - 1) * frontierDist D' (f ⟨x, hxG⟩ : Y) := hd'_xa
      _ ≤ (Real.exp (φ ((3 / 4) * t)) - 1) *
            (hwzK0 c φ * dist (f ⟨x, hxG⟩ : Y) (f ⟨b, hbG⟩ : Y)) :=
          mul_le_mul_of_nonneg_left hδ'_le (sub_nonneg.mpr (Real.one_le_exp
            (hf.1.1.nonneg (mul_nonneg (by norm_num) ht0.le))))
      _ = hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1) *
            dist (f ⟨x, hxG⟩ : Y) (f ⟨b, hbG⟩ : Y) := by ring
  have hweak_B₁ : IsWeaklyQuasisymmetricWith (hwzH1 c φ)
      (fun z : B₁ ↦ (f ⟨z.1, hB₁_sub z.2⟩ : Y)) := by
    have hemb₁ : Topology.IsEmbedding (fun z : B₁ ↦ (f ⟨z.1, hB₁_sub z.2⟩ : Y)) :=
      Topology.IsEmbedding.subtypeVal.comp
        (f.isEmbedding.comp (Topology.IsEmbedding.of_comp (continuous_inclusion hB₁_sub)
          continuous_subtype_val Topology.IsEmbedding.subtypeVal))
    refine ⟨le_max_left _ _, hemb₁, fun x a b hab ↦ ?_⟩
    change dist x.1 a.1 ≤ dist x.1 b.1 at hab
    rcases eq_or_ne x b with rfl | hxb
    · have hxa : x = a := Subtype.ext (dist_le_zero.mp (by simpa using hab))
      subst hxa; simp
    · have h1 := hlocal_B₁ x.1 x.2 a.1 a.2 b.1 b.2 1 zero_lt_one le_rfl
        (Subtype.coe_ne_coe.mpr hxb) (by simpa using hab)
      have hA_le : hwzK0 c φ * (Real.exp (φ ((3 / 4) * 1)) - 1) ≤ hwzH1 c φ := by
        rw [mul_one]; exact le_max_right _ _
      exact h1.trans (mul_le_mul_of_nonneg_right hA_le dist_nonneg)
  refine ⟨isDistortionFun_hwzEta hc hf.1, hemb, fun x a b t ht0 hxb hab ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have h1 := hlocal_B₁ x.1 (hB₀_B₁ x.2) a.1 (hB₀_B₁ a.2) b.1 (hB₀_B₁ b.2) t ht0 ht1
      (Subtype.coe_ne_coe.mpr hxb) hab
    have hα := hwzOne_lt_alpha hc hf.1
    have heta_eq : hwzEta c φ t =
        hwzAlpha c φ * hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1) := by
      dsimp [hwzEta]; split_ifs
      · linarith
      · rfl
    rw [heta_eq]
    have hle_α : hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1) ≤
        hwzAlpha c φ * hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1) := by
      have hnn : 0 ≤ hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1) :=
        mul_nonneg (hwzK0_pos hc).le (sub_nonneg.mpr (Real.one_le_exp
          (hf.1.1.nonneg (mul_nonneg (by norm_num) ht0.le))))
      calc hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1)
          ≤ hwzAlpha c φ * (hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1)) :=
            le_mul_of_one_le_left hnn hα.le
        _ = hwzAlpha c φ * hwzK0 c φ * (Real.exp (φ ((3 / 4) * t)) - 1) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hle_α dist_nonneg)
  · push Not at ht1
    obtain ⟨γ, hγ, hlen⟩ := (isQuasiconvexSpace_iff.mp hqX).2 x.1 trivial a.1 trivial
    have hL : (eVariationOn γ (Icc 0 1)).toReal ≤ c * dist x.1 a.1 :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc_pos.le dist_nonneg) hlen
    have hmaps_B₁ : MapsTo γ (Icc 0 1) B₁ := fun u hu ↦ by
      have hed : edist (γ 0) (γ u) ≤ eVariationOn γ (Icc 0 1) :=
        (hγ.subcurve ⟨le_rfl, zero_le_one⟩ hu).isCurveJoining.edist_le.trans <| by
          rw [eVariationOn_affineSubcurve_eq]
          exact eVariationOn.mono γ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hu)
      rw [hγ.isCurveJoining.source, edist_dist, dist_comm x.1 (γ u)] at hed
      have hd := (ENNReal.ofReal_le_iff_le_toReal hγ.boundedVariationOn).mp hed
      have hxa_lt : dist x.1 a.1 < 2 * q * δ₀ := by
        have hx0 : dist x.1 x₀.1 < q * δ₀ := x.2
        have ha0 : dist a.1 x₀.1 < q * δ₀ := a.2
        linarith [dist_triangle x.1 x₀.1 a.1, dist_comm x₀.1 a.1]
      have hx0 : dist x.1 x₀.1 < q * δ₀ := x.2
      rw [mem_ball]
      have htri := dist_triangle (γ u) x.1 x₀.1
      have hle_c : (2 * c + 1) * (q * δ₀) ≤ 3 * c * q * δ₀ := by
        have : 2 * c + 1 ≤ 3 * c := by linarith
        nlinarith [mul_pos hq_pos hδ₀]
      nlinarith
    have hγ_B₁ : IsRectifiableCurveIn B₁ γ x.1 a.1 :=
      ⟨hγ.isCurveJoining, hγ.boundedVariationOn, hmaps_B₁⟩
    have hlen_ct : (eVariationOn γ (Icc 0 1)).toReal ≤ (c * t) * dist x.1 b.1 := by
      have h1 : c * dist x.1 a.1 ≤ c * (t * dist x.1 b.1) := mul_le_mul_of_nonneg_left hab hc_pos.le
      linarith
    have hcurve := dist_le_weakQsTheta_along_curve hweak_B₁
      (x := ⟨x.1, hB₀_B₁ x.2⟩) (y := ⟨a.1, hB₀_B₁ a.2⟩) (z := ⟨b.1, hB₀_B₁ b.2⟩)
      hγ_B₁ hlen_ct
    have heta_eq : hwzEta c φ t = weakQsTheta 1 (hwzH1 c φ) (c * t) := by
      dsimp [hwzEta]; split_ifs
      · linarith
      · linarith
      · rfl
    rw [heta_eq]
    rw [dist_comm (f ⟨x.1, hsub x.2⟩ : Y), dist_comm (f ⟨x.1, hsub x.2⟩ : Y)]
    exact hcurve

/-- Lemma `\label{LHWZ-lem2}` (`main.tex:1060-1068`): for proper domains `G ⊊ X` and `G' ⊊ Y` in
`c`-quasiconvex metric spaces and a freely `φ`-quasiconformal homeomorphism `f : G ≃ₜ G'`:
1. Both `f` and `f.symm` are fully `(M, C)`-coarsely quasihyperbolic with
   `M = max 1 (2 * φ 1)` and `C = φ 1`.
2. For `q = 1 / (48 * c^4) ∈ (0, 1)` and `η = hwzEta c φ`, `f` is `η`-quasisymmetric on
   `ball x (q * frontierDist G x)` for every `x ∈ G`, and `f.symm` is `η`-quasisymmetric on
   `ball x' (q * frontierDist G' x')` for every `x' ∈ G'`. -/
theorem LHWZ_lem2 {c : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (f : G ≃ₜ G') (hf : IsFreelyQuasiconformal φ f) :
    (IsFullyCoarselyQH (max 1 (2 * φ 1)) (φ 1) f ∧
        IsFullyCoarselyQH (max 1 (2 * φ 1)) (φ 1) f.symm) ∧
      (0 < (1 / (48 * c ^ 4) : ℝ) ∧ (1 / (48 * c ^ 4) : ℝ) < 1) ∧
      IsDistortionFun (hwzEta c φ) ∧
      (∀ (x : G) (hsub : ball x.1 (1 / (48 * c ^ 4) * frontierDist G x.1) ⊆ G),
        IsQuasisymmetricWith (hwzEta c φ)
          (fun z : ball x.1 (1 / (48 * c ^ 4) * frontierDist G x.1) ↦ (f ⟨z.1, hsub z.2⟩ : Y))) ∧
      (∀ (x' : G') (hsub' : ball x'.1 (1 / (48 * c ^ 4) * frontierDist G' x'.1) ⊆ G'),
        IsQuasisymmetricWith (hwzEta c φ)
          (fun z : ball x'.1 (1 / (48 * c ^ 4) * frontierDist G' x'.1) ↦
            (f.symm ⟨z.1, hsub' z.2⟩ : X))) := by
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hfsymm : IsFreelyQuasiconformal φ f.symm := hf.symm hG.isOpen
  refine ⟨⟨isFullyCoarselyQH_of_isFreelyQuasiconformal hqX hqY hG hG' hf,
      isFullyCoarselyQH_of_isFreelyQuasiconformal hqY hqX hG' hG hfsymm⟩,
    ⟨by positivity, ?_⟩, isDistortionFun_hwzEta hc hf.1,
    fun x hsub ↦ isQuasisymmetricWith_ball_of_isFreelyQuasiconformal hqX hqY hG hG' hf x hsub,
    fun x' hsub' ↦ isQuasisymmetricWith_ball_of_isFreelyQuasiconformal hqY hqX hG' hG hfsymm x'
      hsub'⟩
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ hc
  rw [div_lt_one (by positivity)]
  linarith

end FqcToLocalQs

end Papers.arxiv_1501_07375
