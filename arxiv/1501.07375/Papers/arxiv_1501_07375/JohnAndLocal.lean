module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.Defs

/-!
# Locally John Domains, Bonk–Heinonen–Koskela Bound, and Quasiconvex Weak Quasisymmetry

Metric and quasihyperbolic estimates from Section 2 of Y. Li, M. Huang, X. Wang, and Q. Zhou,
*On the subinvariance of uniform domains in metric spaces* (`arXiv:1501.07375`): connected
subdomain containment inside frontier-distance balls, ball inclusion and boundary-distance
coincidence for locally John domains, the local quasihyperbolic upper bound in locally John
domains, the Bonk–Heinonen–Koskela logarithmic quasihyperbolic bound in frontier-uniform domains,
and Väisälä's quantitative distortion theorem for weakly quasisymmetric embeddings along
rectifiable curves and on quasiconvex sets and spaces.

## Main declarations

- **Connected ball containment & locally John domains**: `lem_J`,
  `lem_J_of_isRectifiablyConnectedSet`, `lem_LHWZ1`,
  `boundaryDist_eq_frontierDist_of_isLocallyJohnDomain`.
- **Locally John quasihyperbolic estimate**: `LHWZ_lem1_edist`, `LHWZ_lem1`.
- **Bonk–Heinonen–Koskela quasihyperbolic bound**: `BHK_lem_edist`, `BHK_lem`,
  `qhEDist_ne_top_of_isFrontierUniformDomain`.
- **Weak quasisymmetry distortion on quasiconvex sets and spaces**: `weakQsTheta`,
  `weakQsTheta_pos`, `weakQsTheta_one_le`, `weakQsTheta_monotone`, `weakQsTheta_strictMonoOn`,
  `continuous_weakQsTheta`, `tendsto_weakQsTheta_atTop`,
  `IsWeaklyQuasisymmetricWith.restrict_subset`, `dist_le_weakQsTheta_along_curve`, `lem_ll_0_set`,
  `lem_ll_0`.

## Source correspondence

Read against `main.tex`:

- `\label{Lem-J}` (`main.tex:640-642`): `lem_J`, `lem_J_of_isRectifiablyConnectedSet`.
- `\label{lem-LHWZ1}` (`main.tex:646-649`): `lem_LHWZ1`,
  `boundaryDist_eq_frontierDist_of_isLocallyJohnDomain`.
- `\label{LHWZ-lem1}` (`main.tex:653-659`): `LHWZ_lem1_edist`, `LHWZ_lem1`.
- `\label{BHK-lem}` (`main.tex:664-665`): `BHK_lem_edist`, `BHK_lem`,
  `qhEDist_ne_top_of_isFrontierUniformDomain`.
- `\label{lem-ll-0}` (`main.tex:815-816`): `weakQsTheta`, `weakQsTheta_pos`,
  `weakQsTheta_monotone`, `weakQsTheta_strictMonoOn`, `dist_le_weakQsTheta_along_curve`,
  `lem_ll_0_set`, `lem_ll_0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Connected Ball Containment and Locally John Domains -/

section BallContainmentAndLocalJohn

variable {X : Type*} [PseudoMetricSpace X]

/-- If `G` is open, `D ⊆ ball x r` is connected with `x ∈ D`, `x ∈ G`, and `r ≤ frontierDist G x`,
then `D ⊆ G`. -/
theorem lem_J {G D : Set X} {x : X} {r : ℝ} (hG : IsOpen G) (hD : D ⊆ ball x r)
    (hD_conn : IsConnected D) (hxD : x ∈ D) (hxG : x ∈ G) (hr : r ≤ frontierDist G x) :
    D ⊆ G := by
  intro y hyD
  by_contra hyG
  have hcov : D ⊆ G ∪ (closure G)ᶜ := fun z hzD ↦ by
    by_cases hz_cl : z ∈ closure G
    · left
      by_contra hz_notG
      have hz_fr : z ∈ frontier G := by
        rw [frontier, hG.interior_eq]
        exact ⟨hz_cl, hz_notG⟩
      have hlt : dist x z < r := by simpa only [mem_ball, dist_comm] using hD hzD
      exact (hlt.trans_le hr).not_ge (frontierDist_le_dist_of_mem_frontier hz_fr)
    · exact Or.inr hz_cl
  have hy_compl : y ∈ (closure G)ᶜ :=
    (hcov hyD).resolve_left hyG
  obtain ⟨w, -, hwG, hw_compl⟩ := hD_conn.isPreconnected G (closure G)ᶜ hG
    isClosed_closure.isOpen_compl hcov ⟨x, hxD, hxG⟩ ⟨y, hyD, hy_compl⟩
  exact hw_compl (subset_closure hwG)

/-- Rectifiably connected specialization of `lem_J`: if `G` is open, `D ⊆ ball x r` is
rectifiably connected with `x ∈ D`, `x ∈ G`, and `r ≤ frontierDist G x`, then `D ⊆ G`. -/
theorem lem_J_of_isRectifiablyConnectedSet {G D : Set X} {x : X} {r : ℝ} (hG : IsOpen G)
    (hD : D ⊆ ball x r) (hD_rect : IsRectifiablyConnectedSet D) (hxD : x ∈ D) (hxG : x ∈ G)
    (hr : r ≤ frontierDist G x) : D ⊆ G :=
  lem_J hG hD (hD_rect.isConnected ⟨x, hxD⟩) hxD hxG hr

/-- In an open locally `a`-John domain `G`, every open metric ball `ball x r` centered at `x ∈ G`
with `0 < r ≤ frontierDist G x` is contained in `G`. -/
theorem lem_LHWZ1 {G : Set X} {a : ℝ} {x : X} {r : ℝ} (hG : IsOpen G)
    (hJohn : IsLocallyJohnDomain G a) (hx : x ∈ G) (hr0 : 0 < r)
    (hr : r ≤ frontierDist G x) : ball x r ⊆ G :=
  have hx_ball : x ∈ ball x r := mem_ball_self hr0
  lem_J hG Subset.rfl ((isLocallyJohnDomain_iff.mp hJohn).2 x hx r hr0 hr |>.isConnected
    ⟨x, hx_ball⟩) hx_ball hx hr

/-- In a connected space, the complement distance `boundaryDist G x` and the frontier distance
`frontierDist G x` coincide at every point `x` of a proper locally `a`-John domain `G`. -/
theorem boundaryDist_eq_frontierDist_of_isLocallyJohnDomain [ConnectedSpace X] {G : Set X}
    {a : ℝ} (hG : IsProperDomain G) (hJohn : IsLocallyJohnDomain G a) {x : X} (hx : x ∈ G) :
    boundaryDist G x = frontierDist G x := by
  refine le_antisymm (boundaryDist_le_frontierDist hG.isOpen hG.frontier_nonempty x) ?_
  have hpos : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  have hsub : ball x (frontierDist G x) ⊆ G := lem_LHWZ1 hG.isOpen hJohn hx hpos le_rfl
  rw [boundaryDist_def, le_infDist hG.compl_nonempty]
  intro z hz
  have hz_not_ball : z ∉ ball x (frontierDist G x) := fun hzb ↦ hz (hsub hzb)
  rw [mem_ball, not_lt, dist_comm] at hz_not_ball
  exact hz_not_ball

end BallContainmentAndLocalJohn

/-! ### 2. Quasihyperbolic Bounds on Locally John and Frontier-Uniform Domains -/

section QuasihyperbolicBounds

variable {X : Type*} [MetricSpace X]

private lemma isConeCurve_naturalParameterization_bounds {G : Set X} {b : ℝ} {γ : ℝ → X} {x y : X}
    (hcone : IsConeCurve G b γ x y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal) :
    naturalParameterization γ (Icc 0 1) 0 s ∈ G ∧
      min s ((eVariationOn γ (Icc 0 1)).toReal - s) ≤
        b * frontierDist G (naturalParameterization γ (Icc 0 1) 0 s) := by
  obtain ⟨hb, hγ_in, hcigar⟩ := isConeCurve_iff.mp hcone
  have hrect : IsRectifiableCurve γ := hγ_in.toIsRectifiableCurve
  set L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  obtain ⟨u, hu, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 :=
    hrect.image_variationOnFromTo_Icc.symm ▸ hs
  set s₀ : ℝ := variationOnFromTo γ (Icc 0 1) 0 u
  have hnp : naturalParameterization γ (Icc 0 1) 0 s₀ = γ u :=
    hrect.naturalParameterization_variationOnFromTo hu
  refine ⟨hnp ▸ hγ_in.mapsTo hu, ?_⟩
  have h0u_inter : Icc (0 : ℝ) 1 ∩ Icc 0 u = Icc 0 u :=
    inter_eq_self_of_subset_right (Icc_subset_Icc_right hu.2)
  have hu1_inter : Icc (0 : ℝ) 1 ∩ Icc u 1 = Icc u 1 :=
    inter_eq_self_of_subset_right (Icc_subset_Icc_left hu.1)
  have hfin0u : eVariationOn γ (Icc 0 u) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ_in.boundedVariationOn (eVariationOn.mono γ (Icc_subset_Icc_right hu.2))
  have hfinu1 : eVariationOn γ (Icc u 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ_in.boundedVariationOn (eVariationOn.mono γ (Icc_subset_Icc_left hu.1))
  have hs₀_eq : s₀ = (eVariationOn γ (Icc 0 u)).toReal := by
    dsimp only [s₀]
    rw [variationOnFromTo.eq_of_le _ _ hu.1, h0u_inter]
  have hvar0u : eVariationOn γ (Icc 0 u) = ENNReal.ofReal s₀ := by
    rw [hs₀_eq, ENNReal.ofReal_toReal hfin0u]
  have hsplit := eVariationOn.Icc_add_Icc γ (s := Icc (0 : ℝ) 1) (a := 0) (b := u) (c := 1)
    hu.1 hu.2 hu
  rw [h0u_inter, hu1_inter, inter_self] at hsplit
  have hLs₀_nonneg : 0 ≤ L - s₀ := sub_nonneg.mpr hs.2
  have hvaru1 : eVariationOn γ (Icc u 1) = ENNReal.ofReal (L - s₀) := by
    have htot : eVariationOn γ (Icc 0 1) = ENNReal.ofReal s₀ + ENNReal.ofReal (L - s₀) := by
      rw [← ENNReal.ofReal_add hs.1 hLs₀_nonneg, add_sub_cancel,
        ENNReal.ofReal_toReal hγ_in.boundedVariationOn]
    rw [hvar0u, htot] at hsplit
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsplit
  have hmin_eq : min (eVariationOn γ (Icc 0 u)) (eVariationOn γ (Icc u 1)) =
      ENNReal.ofReal (min s₀ (L - s₀)) := by
    rw [hvar0u, hvaru1]
    rcases le_total s₀ (L - s₀) with hle | hge
    · rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hle)]
    · rw [min_eq_right hge, min_eq_right (ENNReal.ofReal_le_ofReal hge)]
  have hcigar_u := hcigar u hu
  rw [hmin_eq, ← hnp] at hcigar_u
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (zero_le_one.trans hb) (frontierDist_nonneg G _))).mp hcigar_u

/-- Extended-real quasihyperbolic upper bound in a proper locally `a`-John domain `G`: if `x ∈ G`,
`t < 1`, and `dist x y ≤ t * frontierDist G x`, then
`qhEDist G x y ≤ ENNReal.ofReal (2 * a * ((3 + t) / (1 - t)))`. -/
theorem LHWZ_lem1_edist [ConnectedSpace X] {G : Set X} {a t : ℝ} (hG : IsProperDomain G)
    (hJohn : IsLocallyJohnDomain G a) {x y : X} (hx : x ∈ G) (ht1 : t < 1)
    (hxy : dist x y ≤ t * frontierDist G x) :
    qhEDist G x y ≤ ENNReal.ofReal (2 * a * ((3 + t) / (1 - t))) := by
  obtain ⟨ha, hball_john⟩ := isLocallyJohnDomain_iff.mp hJohn
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hδx : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (dist_nonneg.trans hxy) hδx
  set r : ℝ := (1 + t) / 2 * frontierDist G x
  have hr_pos : 0 < r := mul_pos (by linarith) hδx
  have hr_lt : r < frontierDist G x := by dsimp only [r]; nlinarith
  have hB_sub : ball x r ⊆ G := lem_LHWZ1 hG.isOpen hJohn hx hr_pos hr_lt.le
  have hxB : x ∈ ball x r := mem_ball_self hr_pos
  have hyB : y ∈ ball x r := by
    rw [mem_ball, dist_comm]
    dsimp only [r]
    nlinarith
  have hB_ne_univ : ball x r ≠ Set.univ := by
    obtain ⟨p, hp⟩ := hG.frontier_nonempty
    intro huniv
    have hpB : p ∈ ball x r := huniv ▸ mem_univ p
    rw [mem_ball, dist_comm] at hpB
    exact (hpB.trans hr_lt).not_ge (frontierDist_le_dist_of_mem_frontier hp)
  have hfrB : (frontier (ball x r)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨x, hxB⟩, hB_ne_univ⟩
  obtain ⟨q, hq⟩ := hfrB
  have hq_cb : q ∈ closedBall x r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall hq.1
  have hfrDistB_le : ∀ w ∈ ball x r, frontierDist (ball x r) w ≤ (1 + t) * frontierDist G x := by
    intro w hw
    have hw_lt : dist w x < r := mem_ball.mp hw
    have hqx_le : dist x q ≤ r := by simpa only [mem_closedBall, dist_comm] using hq_cb
    refine (frontierDist_le_dist_of_mem_frontier hq).trans ?_
    have htri := dist_triangle w x q
    dsimp only [r] at hw_lt hqx_le
    linarith
  obtain ⟨γ, hcone⟩ := (isCigarJohnDomain_iff.mp (hball_john x hx r hr_pos hr_lt.le)).2 x hxB y hyB
  have hγB : IsRectifiableCurveIn (ball x r) γ x y := (isConeCurve_iff.mp hcone).2.1
  have hγG : IsRectifiableCurveIn G γ x y := hγB.mono hB_sub
  have hrect : IsRectifiableCurve γ := hγG.toIsRectifiableCurve
  set L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  obtain ⟨hmid_mem, hmid_cigar⟩ := isConeCurve_naturalParameterization_bounds hcone
    (s := L / 2) ⟨by linarith, by linarith⟩
  have hL_le : L ≤ a * (3 + t) * frontierDist G x := by
    have hmin_half : min (L / 2) (L - L / 2) = L / 2 := by rw [sub_half, min_self]
    rw [hmin_half] at hmid_cigar
    have h1 : L / 2 ≤ a * ((1 + t) * frontierDist G x) :=
      hmid_cigar.trans (mul_le_mul_of_nonneg_left (hfrDistB_le _ hmid_mem) ha0)
    nlinarith
  have hden_pos : 0 < (1 - t) * frontierDist G x := mul_pos (sub_pos.mpr ht1) hδx
  have hpw : ∀ s ∈ Icc (0 : ℝ) L,
      qhDensity G (naturalParameterization γ (Icc 0 1) 0 s) ≤
        ENNReal.ofReal (2 / ((1 - t) * frontierDist G x)) := by
    intro s hs
    obtain ⟨hwB, -⟩ := isConeCurve_naturalParameterization_bounds hcone hs
    set w := naturalParameterization γ (Icc 0 1) 0 s
    have hwx : dist x w < r := by simpa only [mem_ball, dist_comm] using hwB
    have hδw : (1 - t) / 2 * frontierDist G x ≤ frontierDist G w := by
      have hlip := (le_abs_self _).trans (abs_frontierDist_sub_le G x w)
      dsimp only [r] at hwx
      linarith
    rw [qhDensity_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlb_pos : 0 < (1 - t) / 2 * frontierDist G x := mul_pos (by linarith) hδx
    refine (inv_anti₀ hlb_pos hδw).trans_eq ?_
    field_simp
  calc qhEDist G x y
      ≤ qhLength G γ := qhEDist_le_qhLength hγG
    _ = ∫⁻ s in Icc (0 : ℝ) L, qhDensity G (naturalParameterization γ (Icc 0 1) 0 s) := by
        rw [qhLength_def, hrect.curveELIntegral_eq]
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) L, ENNReal.ofReal (2 / ((1 - t) * frontierDist G x)) :=
        setLIntegral_mono' measurableSet_Icc hpw
    _ = ENNReal.ofReal (2 * L / ((1 - t) * frontierDist G x)) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul (div_nonneg zero_le_two hden_pos.le)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (2 * a * ((3 + t) / (1 - t))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 2 * L / ((1 - t) * frontierDist G x)
            ≤ 2 * (a * (3 + t) * frontierDist G x) / ((1 - t) * frontierDist G x) :=
              div_le_div_of_nonneg_right (by linarith) hden_pos.le
          _ = 2 * a * ((3 + t) / (1 - t)) := by
              have hδx_ne : frontierDist G x ≠ 0 := hδx.ne'
              have h1t_ne : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
              field_simp

/-- Quasihyperbolic upper bound in a proper locally `a`-John domain `G`: if `x ∈ G`, `t < 1`, and
`dist x y ≤ t * frontierDist G x`, then `qhDist G x y ≤ 2 * a * ((3 + t) / (1 - t))`. -/
theorem LHWZ_lem1 [ConnectedSpace X] {G : Set X} {a t : ℝ} (hG : IsProperDomain G)
    (hJohn : IsLocallyJohnDomain G a) {x y : X} (hx : x ∈ G) (ht1 : t < 1)
    (hxy : dist x y ≤ t * frontierDist G x) :
    qhDist G x y ≤ 2 * a * ((3 + t) / (1 - t)) := by
  have hδx : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (dist_nonneg.trans hxy) hδx
  have ha0 : 0 ≤ a := zero_le_one.trans (isLocallyJohnDomain_iff.mp hJohn).1
  rw [qhDist_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg zero_le_two ha0) (div_nonneg (by linarith) (sub_pos.mpr ht1).le))
    (LHWZ_lem1_edist hG hJohn hx ht1 hxy)

private lemma inv_frontierDist_le_rational {b δ₀ r δ : ℝ} (hb : 1 ≤ b) (hδ₀ : 0 < δ₀)
    (hr : 0 ≤ r) (hδ_nonneg : 0 ≤ δ) (hlip : δ₀ - r ≤ δ) (hcigar : r ≤ b * δ) :
    δ⁻¹ ≤ 4 * b ^ 2 / (b * δ₀ + 2 * r) := by
  have hden_pos : 0 < b * δ₀ + 2 * r := by nlinarith
  have hcomb : b * δ₀ + 2 * r ≤ 4 * b ^ 2 * δ := by
    have h1 : b * (δ₀ - r) ≤ b * δ := mul_le_mul_of_nonneg_left hlip (zero_le_one.trans hb)
    have h2 : (b + 2) * r ≤ (b + 2) * (b * δ) := mul_le_mul_of_nonneg_left hcigar (by linarith)
    have h3 : (b ^ 2 + 3 * b) * δ ≤ 4 * b ^ 2 * δ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hδ_nonneg
    linarith
  have hδ_pos : 0 < δ := pos_of_mul_pos_right (hden_pos.trans_le hcomb) (by positivity)
  rw [inv_eq_one_div, div_le_div_iff₀ hδ_pos hden_pos]
  linarith

/-- Extended-real Bonk–Heinonen–Koskela quasihyperbolic bound in a proper frontier `b`-uniform
domain `G`: for any `x, y ∈ G`, `qhEDist G x y` is at most
`ENNReal.ofReal (4 * b ^ 2 * Real.log (1 + dist x y / min (frontierDist G x) (frontierDist G y)))`.
-/
theorem BHK_lem_edist [ConnectedSpace X] {G : Set X} {b : ℝ} (hG : IsProperDomain G)
    (hunif : IsFrontierUniformDomain G b) {x y : X} (hx : x ∈ G) (hy : y ∈ G) :
    qhEDist G x y ≤ ENNReal.ofReal
      (4 * b ^ 2 * Real.log (1 + dist x y / min (frontierDist G x) (frontierDist G y))) := by
  obtain ⟨hb, hex⟩ := isFrontierUniformDomain_iff.mp hunif
  obtain ⟨γ, hdbl⟩ := hex x hx y hy
  obtain ⟨hcone, hturn⟩ := isDoubleConeCurve_iff.mp hdbl
  have hγG : IsRectifiableCurveIn G γ x y := (isConeCurve_iff.mp hcone).2.1
  have hrect : IsRectifiableCurve γ := hγG.toIsRectifiableCurve
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hδx : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  have hδy : 0 < frontierDist G y := frontierDist_pos_of_isProperDomain hG hy
  set δ₀ : ℝ := min (frontierDist G x) (frontierDist G y)
  have hδ₀ : 0 < δ₀ := lt_min hδx hδy
  set L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_le : L ≤ b * dist x y :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hb_pos.le dist_nonneg) hturn
  set γ₀ : ℝ → X := naturalParameterization γ (Icc 0 1) 0
  have hγ₀_zero : γ₀ 0 = x := by
    have h0 := hrect.naturalParameterization_variationOnFromTo (t := 0) ⟨le_rfl, zero_le_one⟩
    rw [variationOnFromTo.self, hγG.isCurveJoining.source] at h0
    exact h0
  have hγ₀_L : γ₀ L = y := by
    have h1 := hrect.naturalParameterization_variationOnFromTo (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self, hγG.isCurveJoining.target] at h1
    exact h1
  have hlip_γ₀ : LipschitzOnWith 1 γ₀ (Icc 0 L) := hrect.lipschitzOnWith_naturalParameterization
  have hL2_nonneg : 0 ≤ L / 2 := by positivity
  set g : ℝ → ℝ := fun r ↦ 4 * b ^ 2 / (b * δ₀ + 2 * r)
  have hleft_pw : ∀ s ∈ Icc (0 : ℝ) (L / 2), qhDensity G (γ₀ s) ≤ ENNReal.ofReal (g s) := by
    intro s hs
    have hsL : s ∈ Icc (0 : ℝ) L := ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨-, hcigar_s⟩ := isConeCurve_naturalParameterization_bounds hcone hsL
    rw [min_eq_left (by linarith [hs.2] : s ≤ L - s)] at hcigar_s
    have hdist_x : dist x (γ₀ s) ≤ s := by
      have hd := hlip_γ₀.dist_le_mul 0 ⟨le_rfl, hL0⟩ s hsL
      simpa only [hγ₀_zero, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg hs.1] using hd
    have hlip_s : δ₀ - s ≤ frontierDist G (γ₀ s) := by
      have h1 := (le_abs_self _).trans (abs_frontierDist_sub_le G x (γ₀ s))
      have h2 : δ₀ ≤ frontierDist G x := min_le_left _ _
      linarith
    rw [qhDensity_def]
    exact ENNReal.ofReal_le_ofReal
      (inv_frontierDist_le_rational hb hδ₀ hs.1 (frontierDist_nonneg G _) hlip_s hcigar_s)
  have hright_pw : ∀ s ∈ Icc (L / 2) L, qhDensity G (γ₀ s) ≤ ENNReal.ofReal (g (L - s)) := by
    intro s hs
    have hsL : s ∈ Icc (0 : ℝ) L := ⟨by linarith [hs.1], hs.2⟩
    obtain ⟨-, hcigar_s⟩ := isConeCurve_naturalParameterization_bounds hcone hsL
    rw [min_eq_right (by linarith [hs.1] : L - s ≤ s)] at hcigar_s
    have hdist_y : dist y (γ₀ s) ≤ L - s := by
      have hd := hlip_γ₀.dist_le_mul L ⟨hL0, le_rfl⟩ s hsL
      simpa only [hγ₀_L, NNReal.coe_one, one_mul, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hs.2)] using hd
    have hlip_s : δ₀ - (L - s) ≤ frontierDist G (γ₀ s) := by
      have h1 := (le_abs_self _).trans (abs_frontierDist_sub_le G y (γ₀ s))
      have h2 : δ₀ ≤ frontierDist G y := min_le_right _ _
      linarith
    rw [qhDensity_def]
    exact ENNReal.ofReal_le_ofReal (inv_frontierDist_le_rational hb hδ₀
      (sub_nonneg.mpr hs.2) (frontierDist_nonneg G _) hlip_s hcigar_s)
  have hsplit_len : qhLength G γ ≤
      2 * ∫⁻ r in Icc (0 : ℝ) (L / 2), ENNReal.ofReal (g r) := by
    rw [qhLength_def, hrect.curveELIntegral_eq]
    have hdisj : Disjoint (Icc (0 : ℝ) (L / 2)) (Ioc (L / 2) L) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
    rw [← Icc_union_Ioc_eq_Icc hL2_nonneg (half_le_self hL0),
      lintegral_union measurableSet_Ioc hdisj, restrict_Ioc_eq_restrict_Icc, two_mul]
    refine add_le_add (setLIntegral_mono' measurableSet_Icc hleft_pw) ?_
    refine (setLIntegral_mono' measurableSet_Icc hright_pw).trans_eq ?_
    have hpre : (fun s : ℝ ↦ L - s) ⁻¹' Icc 0 (L / 2) = Icc (L / 2) L := by
      rw [preimage_const_sub_Icc, sub_half, sub_zero]
    rw [← hpre]
    exact (volume.measurePreserving_sub_left L).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subLeft L) (fun r ↦ ENNReal.ofReal (g r)) (Icc 0 (L / 2))
  have hg_cont : ContinuousOn g (Icc 0 (L / 2)) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun r hr ↦ (by nlinarith [hr.1] : 0 < b * δ₀ + 2 * r).ne'
  have hg_nonneg : ∀ r ∈ Icc (0 : ℝ) (L / 2), 0 ≤ g r := fun r hr ↦
    div_nonneg (by positivity) (by nlinarith [hr.1])
  have hg_int : IntegrableOn g (Icc 0 (L / 2)) volume :=
    hg_cont.integrableOn_Icc
  have hlint_eq : ∫⁻ r in Icc (0 : ℝ) (L / 2), ENNReal.ofReal (g r) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..(L / 2), g r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hg_nonneg)),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hL2_nonneg]
  set F : ℝ → ℝ := fun r ↦ 2 * b ^ 2 * Real.log (b * δ₀ + 2 * r)
  have hF_deriv : ∀ r ∈ uIcc (0 : ℝ) (L / 2), HasDerivAt F (g r) r := by
    intro r hr
    rw [uIcc_of_le hL2_nonneg] at hr
    have hpos : 0 < b * δ₀ + 2 * r := by nlinarith [hr.1]
    have hlin : HasDerivAt (fun t : ℝ ↦ b * δ₀ + 2 * t) 2 r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul 2).const_add (b * δ₀)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (b * δ₀ + 2 * t)) (2 / (b * δ₀ + 2 * r)) r :=
      hlin.log hpos.ne'
    refine (hlog.const_mul (2 * b ^ 2)).congr_deriv ?_
    dsimp only [g]
    ring
  have hint_val : ∫ r in (0 : ℝ)..(L / 2), g r = 2 * b ^ 2 * Real.log (1 + L / (b * δ₀)) := by
    have hint_ivl : IntervalIntegrable g volume 0 (L / 2) :=
      (uIcc_of_le hL2_nonneg ▸ hg_cont).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_ivl]
    dsimp only [F]
    have hbδ_pos : 0 < b * δ₀ := mul_pos hb_pos hδ₀
    have hbδL_pos : 0 < b * δ₀ + 2 * (L / 2) := by linarith
    rw [mul_zero, add_zero, ← mul_sub, ← Real.log_div hbδL_pos.ne' hbδ_pos.ne']
    congr 2
    have hbδ_ne : b * δ₀ ≠ 0 := hbδ_pos.ne'
    field_simp
  have hlog_le : Real.log (1 + L / (b * δ₀)) ≤ Real.log (1 + dist x y / δ₀) := by
    refine Real.log_le_log (by positivity) (add_le_add_right ?_ 1)
    calc L / (b * δ₀)
        ≤ (b * dist x y) / (b * δ₀) :=
          div_le_div_of_nonneg_right hL_le (mul_pos hb_pos hδ₀).le
      _ = dist x y / δ₀ := mul_div_mul_left (dist x y) δ₀ hb_pos.ne'
  calc qhEDist G x y
      ≤ qhLength G γ := qhEDist_le_qhLength hγG
    _ ≤ 2 * ∫⁻ r in Icc (0 : ℝ) (L / 2), ENNReal.ofReal (g r) := hsplit_len
    _ = ENNReal.ofReal (4 * b ^ 2 * Real.log (1 + L / (b * δ₀))) := by
        rw [hlint_eq, hint_val, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (4 * b ^ 2 * Real.log (1 + dist x y / δ₀)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlog_le (by positivity))

/-- Bonk–Heinonen–Koskela quasihyperbolic bound in a proper frontier `b`-uniform domain `G`:
for any `x, y ∈ G`, `qhDist G x y` is at most
`4 * b ^ 2 * Real.log (1 + dist x y / min (frontierDist G x) (frontierDist G y))`. -/
theorem BHK_lem [ConnectedSpace X] {G : Set X} {b : ℝ} (hG : IsProperDomain G)
    (hunif : IsFrontierUniformDomain G b) {x y : X} (hx : x ∈ G) (hy : y ∈ G) :
    qhDist G x y ≤
      4 * b ^ 2 * Real.log (1 + dist x y / min (frontierDist G x) (frontierDist G y)) := by
  have hδx : 0 < frontierDist G x := frontierDist_pos_of_isProperDomain hG hx
  have hδy : 0 < frontierDist G y := frontierDist_pos_of_isProperDomain hG hy
  have hlog_nonneg :
      0 ≤ Real.log (1 + dist x y / min (frontierDist G x) (frontierDist G y)) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg dist_nonneg (lt_min hδx hδy).le))
  rw [qhDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hlog_nonneg)
    (BHK_lem_edist hG hunif hx hy)

/-- In a connected metric space, `qhEDist G x y` is finite for every pair of points `x, y` in a
proper frontier `b`-uniform domain `G`. -/
theorem qhEDist_ne_top_of_isFrontierUniformDomain [ConnectedSpace X] {G : Set X} {b : ℝ}
    (hG : IsProperDomain G) (hunif : IsFrontierUniformDomain G b) {x y : X} (hx : x ∈ G)
    (hy : y ∈ G) : qhEDist G x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (BHK_lem_edist hG hunif hx hy)

end QuasihyperbolicBounds

/-! ### 3. Weak Quasisymmetry Distortion Along Curves and on Quasiconvex Spaces -/

section WeakQsTheta

/-- Distortion control function `θ_{c, H}(t) = (c * max t 0 + 1) * H ^ (c * max t 0 + 1)` for
weakly `H`-quasisymmetric maps on `c`-quasiconvex domains and spaces. -/
noncomputable def weakQsTheta (c H t : ℝ) : ℝ :=
  (c * max t 0 + 1) * H ^ (c * max t 0 + 1)

lemma weakQsTheta_def (c H t : ℝ) :
    weakQsTheta c H t = (c * max t 0 + 1) * H ^ (c * max t 0 + 1) := rfl

lemma weakQsTheta_of_nonneg {c H t : ℝ} (ht : 0 ≤ t) :
    weakQsTheta c H t = (c * t + 1) * H ^ (c * t + 1) := by
  rw [weakQsTheta_def, max_eq_left ht]

@[simp, grind =] lemma weakQsTheta_zero (c H : ℝ) : weakQsTheta c H 0 = H := by
  simp [weakQsTheta_def]

/-- For `1 ≤ c` and `1 ≤ H`, `weakQsTheta c H t` is strictly positive for all `t : ℝ`. -/
theorem weakQsTheta_pos {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) (t : ℝ) : 0 < weakQsTheta c H t := by
  rw [weakQsTheta_def]
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hH_pos : 0 < H := zero_lt_one.trans_le hH
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos hH_pos _)

/-- For `1 ≤ c` and `1 ≤ H`, `1 ≤ weakQsTheta c H t` for all `t : ℝ`. -/
theorem weakQsTheta_one_le {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) (t : ℝ) :
    1 ≤ weakQsTheta c H t := by
  rw [weakQsTheta_def]
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hu : 1 ≤ c * max t 0 + 1 := le_add_of_nonneg_left (mul_nonneg hc0 (le_max_right t 0))
  exact one_le_mul_of_one_le_of_one_le hu (Real.one_le_rpow hH (zero_le_one.trans hu))

/-- For `1 ≤ c` and `1 ≤ H`, `weakQsTheta c H` is monotone nondecreasing on `ℝ`. -/
theorem weakQsTheta_monotone {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) : Monotone (weakQsTheta c H) := by
  intro t₁ t₂ ht
  rw [weakQsTheta_def, weakQsTheta_def]
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hu : c * max t₁ 0 + 1 ≤ c * max t₂ 0 + 1 :=
    add_le_add_left (mul_le_mul_of_nonneg_left (max_le_max_right 0 ht) hc0) 1
  exact mul_le_mul hu (Real.rpow_le_rpow_of_exponent_le hH hu)
    (Real.rpow_nonneg (zero_le_one.trans hH) _) (by positivity)

/-- For `1 ≤ c` and `1 ≤ H`, `weakQsTheta c H` is strictly increasing on `[0, ∞)`. -/
theorem weakQsTheta_strictMonoOn {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) :
    StrictMonoOn (weakQsTheta c H) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have ht₁0 : 0 ≤ t₁ := ht₁
  rw [weakQsTheta_of_nonneg ht₁, weakQsTheta_of_nonneg ht₂]
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hH_pos : 0 < H := zero_lt_one.trans_le hH
  have hu : c * t₁ + 1 < c * t₂ + 1 := add_lt_add_left (mul_lt_mul_of_pos_left ht hc_pos) 1
  have hu2_nonneg : 0 ≤ c * t₂ + 1 := by nlinarith
  calc (c * t₁ + 1) * H ^ (c * t₁ + 1)
      < (c * t₂ + 1) * H ^ (c * t₁ + 1) :=
        mul_lt_mul_of_pos_right hu (Real.rpow_pos_of_pos hH_pos _)
    _ ≤ (c * t₂ + 1) * H ^ (c * t₂ + 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hu.le) hu2_nonneg

/-- Continuity of `weakQsTheta c H` for `0 < H`. -/
@[continuity, fun_prop]
theorem continuous_weakQsTheta {c H : ℝ} (hH : 0 < H) : Continuous (weakQsTheta c H) := by
  have hu : Continuous (fun t : ℝ ↦ c * max t 0 + 1) :=
    (continuous_const.mul (continuous_id.max continuous_const)).add continuous_const
  exact hu.mul (continuous_const.rpow hu fun _ ↦ Or.inl hH.ne')

/-- For `1 ≤ c` and `1 ≤ H`, `weakQsTheta c H t → ∞` as `t → ∞`. -/
theorem tendsto_weakQsTheta_atTop {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) :
    Tendsto (weakQsTheta c H) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ c * t + 1) atTop atTop :=
    (tendsto_id.const_mul_atTop (zero_lt_one.trans_le hc)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun t ↦ ?_) hlin
  rw [weakQsTheta_def]
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hu0 : 0 ≤ c * max t 0 + 1 := by positivity
  calc c * t + 1
      ≤ c * max t 0 + 1 := add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left t 0) hc0) 1
    _ ≤ (c * max t 0 + 1) * H ^ (c * max t 0 + 1) :=
        le_mul_of_one_le_right hu0 (Real.one_le_rpow hH hu0)

end WeakQsTheta

section WeakQsQuasiconvex

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Restricting a weakly `H`-quasisymmetric map `f : G → Y` to a subset `D ⊆ G` yields a weakly
`H`-quasisymmetric map on `D`. -/
theorem IsWeaklyQuasisymmetricWith.restrict_subset {G D : Set X} {H : ℝ} {f : G → Y}
    (hf : IsWeaklyQuasisymmetricWith H f) (hDG : D ⊆ G) :
    IsWeaklyQuasisymmetricWith H (fun x : D ↦ f ⟨x.1, hDG x.2⟩) := by
  obtain ⟨hH, hemb, hqs⟩ := isWeaklyQuasisymmetricWith_iff.mp hf
  have hinc : Topology.IsEmbedding (Set.inclusion hDG) :=
    Topology.IsEmbedding.of_comp (continuous_inclusion hDG) continuous_subtype_val
      Topology.IsEmbedding.subtypeVal
  exact isWeaklyQuasisymmetricWith_iff.mpr ⟨hH, hemb.comp hinc,
    fun x a b hab ↦ hqs ⟨x.1, hDG x.2⟩ ⟨a.1, hDG a.2⟩ ⟨b.1, hDG b.2⟩ hab⟩

private lemma dist_le_step_along_unitSpeed {s : Set X} {H r L : ℝ} {f : s → Y}
    (hH : 1 ≤ H) (hqs : ∀ p a b : s, dist p a ≤ dist p b → dist (f p) (f a) ≤ H * dist (f p) (f b))
    (hr : 0 < r) {y : s} {γ₀ : ℝ → X} (hγ₀_L : γ₀ L = (y : X))
    (hlip : LipschitzOnWith 1 γ₀ (Icc 0 L)) (hmem : ∀ u ∈ Icc (0 : ℝ) L, γ₀ u ∈ s) :
    ∀ (k : ℕ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) L), L - a ≤ (k + 1 : ℝ) * r →
      ∀ (w : s), dist (γ₀ a) (w : X) = r →
        dist (f y) (f ⟨γ₀ a, hmem a ha⟩) ≤
          (k + 1 : ℝ) * H ^ (k + 1) * dist (f w) (f ⟨γ₀ a, hmem a ha⟩) := by
  intro k
  induction k with
  | zero =>
    intro a ha hLa w hw
    set p : s := ⟨γ₀ a, hmem a ha⟩
    have hpy : dist (p : X) (y : X) ≤ dist (p : X) (w : X) := by
      have hd := hlip.dist_le_mul a ha L ⟨ha.1.trans ha.2, le_rfl⟩
      rw [hγ₀_L, NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ha.2)] at hd
      change dist (γ₀ a) (y : X) ≤ dist (γ₀ a) (w : X)
      rw [hw]
      exact hd.trans (by simpa only [Nat.cast_zero, zero_add, one_mul] using hLa)
    have hstep := hqs p y w hpy
    simpa only [dist_comm (f p), Nat.cast_zero, zero_add, pow_one, one_mul] using hstep
  | succ k ih =>
    intro a ha hLa w hw
    set p : s := ⟨γ₀ a, hmem a ha⟩
    have hH0 : 0 ≤ H := zero_le_one.trans hH
    by_cases hpy : dist (p : X) (y : X) ≤ r
    · have hstep : dist (f y) (f p) ≤ H * dist (f w) (f p) := by
        simpa only [dist_comm (f p)] using hqs p y w (hpy.trans_eq hw.symm)
      refine hstep.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      have hpow : H ≤ H ^ (k + 2) := by
        simpa only [pow_one] using pow_le_pow_right₀ hH (by omega : 1 ≤ k + 2)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      simpa only [Nat.cast_add, Nat.cast_one] using
        (le_mul_of_one_le_left hH0 hk1).trans (mul_le_mul_of_nonneg_left hpow (by linarith))
    · push Not at hpy
      have hcont : ContinuousOn (fun u : ℝ ↦ dist (γ₀ a) (γ₀ u)) (Icc a L) :=
        continuous_dist.comp_continuousOn
          (continuousOn_const.prodMk (hlip.continuousOn.mono (Icc_subset_Icc_left ha.1)))
      obtain ⟨a', ha', hdist_a'⟩ := intermediate_value_Icc ha.2 hcont
        (show r ∈ Icc (dist (γ₀ a) (γ₀ a)) (dist (γ₀ a) (γ₀ L)) by
          rw [dist_self, hγ₀_L]
          exact ⟨hr.le, hpy.le⟩)
      dsimp only at hdist_a'
      have ha'0L : a' ∈ Icc (0 : ℝ) L := ⟨ha.1.trans ha'.1, ha'.2⟩
      have hstep_len : r ≤ a' - a := by
        have hd := hlip.dist_le_mul a ha a' ha'0L
        rw [hdist_a', NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr ha'.1)] at hd
        exact hd
      have hLa' : L - a' ≤ (k + 1 : ℝ) * r := by
        push_cast at hLa ⊢
        linarith
      set p' : s := ⟨γ₀ a', hmem a' ha'0L⟩
      have hp'p : dist (γ₀ a') (p : X) = r := by rw [dist_comm]; exact hdist_a'
      have htail := ih ha'0L hLa' p hp'p
      have hhead : dist (f p') (f p) ≤ H * dist (f w) (f p) := by
        have hp_le : dist p p' ≤ dist p w := by
          change dist (γ₀ a) (γ₀ a') ≤ dist (γ₀ a) (w : X)
          rw [hdist_a', hw]
        simpa only [dist_comm (f p)] using hqs p p' w hp_le
      have hpow : H ≤ H ^ (k + 2) := by
        simpa only [pow_one] using pow_le_pow_right₀ hH (by omega : 1 ≤ k + 2)
      calc dist (f y) (f p)
          ≤ dist (f y) (f p') + dist (f p') (f p) := dist_triangle (f y) (f p') (f p)
        _ ≤ (k + 1 : ℝ) * H ^ (k + 1) * dist (f p) (f p') + H * dist (f w) (f p) :=
            add_le_add htail hhead
        _ ≤ (k + 1 : ℝ) * H ^ (k + 1) * (H * dist (f w) (f p)) +
              H ^ (k + 2) * dist (f w) (f p) := by
            rw [dist_comm (f p) (f p')]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hhead (by positivity))
              (mul_le_mul_of_nonneg_right hpow dist_nonneg)
        _ = ((k + 1 : ℕ) + 1 : ℝ) * H ^ (k + 1 + 1) * dist (f w) (f p) := by
            push_cast
            ring

/-- Curve version of Väisälä's distortion lemma: if `f : s → Y` is weakly
`H`-quasisymmetric and `γ` is a rectifiable curve in `s` joining `x` to `y` with
`(eVariationOn γ (Icc 0 1)).toReal ≤ t * dist (x : X) (z : X)`, then
`dist (f y) (f x) ≤ weakQsTheta 1 H t * dist (f z) (f x)`. -/
theorem dist_le_weakQsTheta_along_curve {s : Set X} {H t : ℝ} {f : s → Y}
    (hf : IsWeaklyQuasisymmetricWith H f) {x y z : s} {γ : ℝ → X}
    (hγ : IsRectifiableCurveIn s γ (x : X) (y : X))
    (hlen : (eVariationOn γ (Icc 0 1)).toReal ≤ t * dist (x : X) (z : X)) :
    dist (f y) (f x) ≤ weakQsTheta 1 H t * dist (f z) (f x) := by
  obtain ⟨hH, -, hqs⟩ := isWeaklyQuasisymmetricWith_iff.mp hf
  have hrect : IsRectifiableCurve γ := hγ.toIsRectifiableCurve
  set L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  rcases eq_or_ne x z with rfl | hxz
  · have hL_eq : L = 0 := le_antisymm (by simpa only [dist_self, mul_zero] using hlen) hL0
    have hxy_dist : dist (x : X) (y : X) ≤ L := by
      have hed := hγ.isCurveJoining.edist_le
      rw [edist_dist] at hed
      exact ENNReal.toReal_ofReal (dist_nonneg (x := (x : X)) (y := (y : X))) ▸
        ENNReal.toReal_mono hγ.boundedVariationOn hed
    have hxy : y = x := Subtype.ext (dist_le_zero.mp (by rw [dist_comm]; linarith))
    subst hxy
    simp
  · set r : ℝ := dist (x : X) (z : X)
    have hr : 0 < r := dist_pos.mpr (Subtype.coe_ne_coe.mpr hxz)
    have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (hL0.trans hlen) hr
    set γ₀ : ℝ → X := naturalParameterization γ (Icc 0 1) 0
    have hγ₀_zero : γ₀ 0 = (x : X) := by
      have h0 := hrect.naturalParameterization_variationOnFromTo (t := 0) ⟨le_rfl, zero_le_one⟩
      rw [variationOnFromTo.self, hγ.isCurveJoining.source] at h0
      exact h0
    have hγ₀_L : γ₀ L = (y : X) := by
      have h1 := hrect.naturalParameterization_variationOnFromTo (t := 1) ⟨zero_le_one, le_rfl⟩
      rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self, hγ.isCurveJoining.target] at h1
      exact h1
    have hmem : ∀ u ∈ Icc (0 : ℝ) L, γ₀ u ∈ s := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ : u ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 :=
        hrect.image_variationOnFromTo_Icc.symm ▸ hu
      change naturalParameterization γ (Icc 0 1) 0 (variationOnFromTo γ (Icc 0 1) 0 v) ∈ s
      rw [hrect.naturalParameterization_variationOnFromTo hv]
      exact hγ.mapsTo hv
    set k : ℕ := Nat.floor (L / r)
    have hLk : L - 0 ≤ (k + 1 : ℝ) * r := by
      rw [sub_zero, ← div_le_iff₀ hr]
      exact (Nat.lt_floor_add_one (L / r)).le
    have hp0 : (⟨γ₀ 0, hmem 0 ⟨le_rfl, hL0⟩⟩ : s) = x := Subtype.ext hγ₀_zero
    have hstep := dist_le_step_along_unitSpeed hH hqs hr hγ₀_L
      hrect.lipschitzOnWith_naturalParameterization hmem k ⟨le_rfl, hL0⟩ hLk z
      (by rw [hγ₀_zero])
    rw [hp0] at hstep
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [weakQsTheta_of_nonneg ht0, one_mul]
    have hk_le_t : (k : ℝ) ≤ t :=
      (Nat.floor_le (div_nonneg hL0 hr.le)).trans ((div_le_iff₀ hr).mpr hlen)
    have hk1_le : (k + 1 : ℝ) ≤ t + 1 := by linarith
    have hpow_eq : H ^ (k + 1) = H ^ ((k + 1 : ℕ) : ℝ) := (Real.rpow_natCast H (k + 1)).symm
    rw [hpow_eq, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul hk1_le (Real.rpow_le_rpow_of_exponent_le hH hk1_le)
      (Real.rpow_nonneg (zero_le_one.trans hH) _) (by positivity)

/-- Subset version of Väisälä's Lemma 6.5: if `s ⊆ X` is `c`-quasiconvex and
`f : s → Y` is weakly `H`-quasisymmetric, then `dist (y : X) (x : X) ≤ t * dist (z : X) (x : X)`
implies `dist (f y) (f x) ≤ weakQsTheta c H t * dist (f z) (f x)`. -/
theorem lem_ll_0_set {s : Set X} {c H t : ℝ} (hs : IsQuasiconvexSet s c) {f : s → Y}
    (hf : IsWeaklyQuasisymmetricWith H f) {x y z : s}
    (hdist : dist (y : X) (x : X) ≤ t * dist (z : X) (x : X)) :
    dist (f y) (f x) ≤ weakQsTheta c H t * dist (f z) (f x) := by
  obtain ⟨hc, hqc⟩ := isQuasiconvexSet_iff.mp hs
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨γ, hγ, hvar⟩ := hqc (x : X) x.2 (y : X) y.2
  have hlen : (eVariationOn γ (Icc 0 1)).toReal ≤ (c * max t 0) * dist (x : X) (z : X) := by
    have h1 : (eVariationOn γ (Icc 0 1)).toReal ≤ c * dist (x : X) (y : X) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc0 dist_nonneg) hvar
    have h2 : dist (x : X) (y : X) ≤ max t 0 * dist (x : X) (z : X) := by
      rw [dist_comm (x : X) (y : X), dist_comm (x : X) (z : X)]
      exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left t 0) dist_nonneg)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hc0).trans_eq (mul_assoc _ _ _).symm)
  have hcurve := dist_le_weakQsTheta_along_curve hf hγ hlen
  have htheta : weakQsTheta 1 H (c * max t 0) = weakQsTheta c H t := by
    rw [weakQsTheta_of_nonneg (mul_nonneg hc0 (le_max_right t 0)), one_mul, weakQsTheta_def]
  rwa [htheta] at hcurve

/-- Väisälä's Lemma 6.5 (`\label{lem-ll-0}`, `main.tex:815-816`): if `X` is `c`-quasiconvex and
`f : X → Y` is weakly `H`-quasisymmetric, then `dist y x ≤ t * dist z x` implies
`dist (f y) (f x) ≤ weakQsTheta c H t * dist (f z) (f x)`. -/
theorem lem_ll_0 {c H t : ℝ} (hX : IsQuasiconvexSpace X c) {f : X → Y}
    (hf : IsWeaklyQuasisymmetricWith H f) {x y z : X}
    (hdist : dist y x ≤ t * dist z x) :
    dist (f y) (f x) ≤ weakQsTheta c H t * dist (f z) (f x) := by
  obtain ⟨hH, hemb, hqs⟩ := isWeaklyQuasisymmetricWith_iff.mp hf
  let f_univ (p : (Set.univ : Set X)) : Y := f p.1
  have hf_univ : IsWeaklyQuasisymmetricWith H f_univ :=
    isWeaklyQuasisymmetricWith_iff.mpr ⟨hH, hemb.comp Topology.IsEmbedding.subtypeVal,
      fun p a b hab ↦ hqs p.1 a.1 b.1 hab⟩
  exact lem_ll_0_set (isQuasiconvexSpace_iff.mp hX) hf_univ
    (x := ⟨x, mem_univ x⟩) (y := ⟨y, mem_univ y⟩) (z := ⟨z, mem_univ z⟩) hdist

end WeakQsQuasiconvex

end Papers.arxiv_1501_07375
