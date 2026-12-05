module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xifeng Su, Rafael de la Llave, "A
   continuous family of equilibria in ferromagnetic media are ground states", arXiv:1506.03582
   (v1), https://arxiv.org/abs/1506.03582. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1506_03582.GraphContact
public import Papers.arxiv_1506_03582.LocalVariational

/-!
# Foliations of Equilibria in Ferromagnetic Media Are Ground States

This module proves the main theorem of Xifeng Su and Rafael de la Llave (`arXiv:1506.03582v1`,
Section 2.1.7) under standard Lean axioms: every leaf `u β` of a foliation of equilibria for a
ferromagnetic, ferromagnetically transitive, summable lattice interaction on an infinite site
space `Λ` with finite metric balls is a ground state (class-A minimizer).

To avoid any gap from coordinate-axis vs. multi-site coercivity on finite clusters of cardinality
at least two, we minimize `localEnergy H (u β₀) S` on the compact coordinate box bounded below and
above by sufficiently extreme foliation leaves `u βLo` and `u βHi` on the connected hull
`S = connectedHull hFerro hTrans (Function.support φ).toFinset`. Sliding the foliation leaves
`u β` from above (`Case A`) or from below (`Case B`) until first contact with the constrained
minimizer `w = u β₀ + φStar`, the one-sided obstacle Euler–Lagrange inequality holds automatically
at every contact point inside `S`, allowing `eq_on_distToSet_le_one_of_contact_obstacle` to
propagate equality across `S` and onto an external neighbor `jStar ∉ S` provided by
`exists_notMem_distToSet_le_one`. Comparing `u β₀` with the touching leaf then forces the two
leaves to coincide everywhere by `eq_or_forall_lt_of_le_equilibria` (or directly by injectivity
at `jStar` when the foliation is strict), contradicting strict energy decrease.

## Main declarations

* `Papers.arxiv_1506_03582.isGroundState_of_isFoliation_of_compactSupportSummable`: every leaf
  of a foliation of equilibria under `IsFerromagnetic`, `IsFerromagneticTransitive`, and
  `IsCompactSupportSummable` is a ground state (requiring neither coercivity nor leaf-difference
  tail decay).
* `Papers.arxiv_1506_03582.isGroundState_of_isFoliation`: main general ground-state theorem
  (Theorem 10) under `IsSummableInteraction`.
* `Papers.arxiv_1506_03582.isGroundState_of_isStrictFoliation`: direct strict-foliation ground
  state theorem under `IsStrictFoliation` and `IsCompactSupportSummable`, bypassing the global
  equilibrium comparison step via strict coordinate monotonicity at the external neighbor `jStar`.
* `Papers.arxiv_1506_03582.exists_maximizer_of_isFoliation`: for any foliation satisfying the
  main-theorem hypotheses, `φStar = 0` attains the finite-set supremum of `energyDiff` and solves
  the local equilibrium equations on every finite subset `S : Finset Λ`.

## Source correspondence

* `paper5.tex`, lines 657–856 (Theorem 10, Eq. (18), Eq. (22)).
* `paper5.tex`, lines 598–599 and 848 (strict-foliation `(A2)'` variant dispensing with case `b)`
  of Eq. (13) and the second comparison step).

## Formalization notes

Making the standing discrete-geometry assumptions `[Infinite Λ]` and `HasFiniteMetricBalls Λ`
explicit, our proof of Theorem 10 via foliation-box obstacle minimization dispenses with the
single-site coercivity assumption (Eq. (12)). See `README.md` (`## Formalization Notes`) for
notes on Theorem 10 and the intermediate propositions.
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set SimpleGraph

section Helpers

variable {Λ : Type*}

private theorem finset_eventually_all_main {α β : Type*} {l : Filter α} (s : Finset β)
    {P : α → β → Prop} (h : ∀ b ∈ s, ∀ᶠ a in l, P a b) :
    ∀ᶠ a in l, ∀ b ∈ s, P a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    filter_upwards [h k (Finset.mem_insert_self k t),
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)] with a hak hat b hb
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact hak
    · exact hat b hbt

/-- Choosing upper and lower foliation parameters `βLo < β₀ < βHi` whose leaves strictly bracket
both `u β₀` and `u β₀ + φ` on a finite set `S`. -/
private theorem exists_foliation_bracket_leaves {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) (β₀ : ℝ) (S : Finset Λ) (φ : Λ → ℝ) :
    ∃ βLo βHi : ℝ,
      βLo < β₀ ∧ β₀ < βHi ∧
      (∀ j ∈ S, u βLo j < min (u β₀ j) (u β₀ j + φ j)) ∧
      (∀ j ∈ S, max (u β₀ j) (u β₀ j + φ j) < u βHi j) := by
  have hEvHi : ∀ᶠ β : ℝ in atTop, β₀ < β ∧
      ∀ j ∈ S, max (u β₀ j) (u β₀ j + φ j) < u β j :=
    (Filter.eventually_gt_atTop β₀).and
      (finset_eventually_all_main S fun j _ ↦
        (hFol.tendsto_atTop j).eventually_gt_atTop (max (u β₀ j) (u β₀ j + φ j)))
  obtain ⟨βHi, hβHi₀, hβHi⟩ := hEvHi.exists
  have hEvLo : ∀ᶠ β : ℝ in atBot, β < β₀ ∧
      ∀ j ∈ S, u β j < min (u β₀ j) (u β₀ j + φ j) :=
    (Filter.eventually_lt_atBot β₀).and
      (finset_eventually_all_main S fun j _ ↦
        (hFol.tendsto_atBot j).eventually_lt_atBot (min (u β₀ j) (u β₀ j + φ j)))
  obtain ⟨βLo, hβLo₀, hβLo⟩ := hEvLo.exists
  exact ⟨βLo, βHi, hβLo₀, hβHi₀, hβLo, hβHi⟩

/-- Infimal upper-touching leaf `βPlus = sInf {β | w ≤ u β}` when `w` agrees with `u β₀` outside
`S`, is bounded above on `S` by `u βHi` (`β₀ ≤ βHi`), and strictly exceeds `u β₀` at `i₀ ∈ S`. -/
private theorem exists_upper_touching_leaf {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) {β₀ βHi : ℝ} (hβHi₀ : β₀ ≤ βHi) {S : Finset Λ}
    {w : Λ → ℝ} (hw_out : ∀ k : Λ, k ∉ S → w k = u β₀ k)
    (hw_hi : ∀ j ∈ S, w j ≤ u βHi j) {i₀ : Λ} (hw_gt : u β₀ i₀ < w i₀) :
    ∃ βPlus : ℝ,
      β₀ < βPlus ∧ (∀ k : Λ, w k ≤ u βPlus k) ∧ ∃ iStar ∈ S, w iStar = u βPlus iStar := by
  let U : Set ℝ := {β : ℝ | ∀ k : Λ, w k ≤ u β k}
  have hU_closed : IsClosed U := by
    have heq : U = ⋂ k : Λ, {β : ℝ | w k ≤ u β k} := by ext β; simp [U]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (hFol.continuous_coord k)
  have hβHi_mem : βHi ∈ U := fun k ↦ by
    by_cases hkS : k ∈ S
    · exact hw_hi k hkS
    · rw [hw_out k hkS]; exact hFol.mono k hβHi₀
  have hU_ne : U.Nonempty := ⟨βHi, hβHi_mem⟩
  have hβ₀_lt_mem : ∀ β ∈ U, β₀ < β := by
    intro β hβ
    by_contra hle
    push Not at hle
    have hmono : u β i₀ ≤ u β₀ i₀ := hFol.mono i₀ hle
    linarith [hβ i₀]
  have hU_bdd : BddBelow U := ⟨β₀, fun β hβ ↦ le_of_lt (hβ₀_lt_mem β hβ)⟩
  let βPlus : ℝ := sInf U
  have hβPlus_mem : βPlus ∈ U := hU_closed.csInf_mem hU_ne hU_bdd
  have hβ₀_lt : β₀ < βPlus := hβ₀_lt_mem βPlus hβPlus_mem
  refine ⟨βPlus, hβ₀_lt, hβPlus_mem, ?_⟩
  by_contra hNoTouch
  push Not at hNoTouch
  have hlt_S : ∀ j ∈ S, w j < u βPlus j :=
    fun j hj ↦ lt_of_le_of_ne (hβPlus_mem j) (hNoTouch j hj)
  have hev : ∀ᶠ β : ℝ in 𝓝 βPlus, ∀ j ∈ S, w j < u β j := by
    refine finset_eventually_all_main S fun j hj ↦ ?_
    exact ((hFol.continuous_coord j).continuousAt (x := βPlus)).eventually
      (Ioi_mem_nhds (hlt_S j hj))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hev
  let β' : ℝ := max ((β₀ + βPlus) / 2) (βPlus - δ / 2)
  have hβ'_lt : β' < βPlus := max_lt (by linarith) (by linarith)
  have hβ₀_le' : β₀ ≤ β' := (by linarith : β₀ ≤ (β₀ + βPlus) / 2).trans (le_max_left _ _)
  have hdist : dist β' βPlus < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ'_lt), neg_sub]
    have hge : βPlus - δ / 2 ≤ β' := le_max_right _ _
    linarith
  have hβ'_S : ∀ j ∈ S, w j < u β' j := hball hdist
  have hβ'_mem : β' ∈ U := fun k ↦ by
    by_cases hkS : k ∈ S
    · exact le_of_lt (hβ'_S k hkS)
    · rw [hw_out k hkS]; exact hFol.mono k hβ₀_le'
  exact absurd (csInf_le hU_bdd hβ'_mem) (not_le_of_gt hβ'_lt)

/-- Supremal lower-touching leaf `βMinus = sSup {β | u β ≤ w}` when `w` agrees with `u β₀` outside
`S`, is bounded below on `S` by `u βLo` (`βLo ≤ β₀`), and is strictly below `u β₀` at `i₀`. -/
private theorem exists_lower_touching_leaf {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) {βLo β₀ : ℝ} (hβLo₀ : βLo ≤ β₀) {S : Finset Λ}
    {w : Λ → ℝ} (hw_out : ∀ k : Λ, k ∉ S → w k = u β₀ k)
    (hw_lo : ∀ j ∈ S, u βLo j ≤ w j) {i₀ : Λ} (hw_lt : w i₀ < u β₀ i₀) :
    ∃ βMinus : ℝ,
      βMinus < β₀ ∧ (∀ k : Λ, u βMinus k ≤ w k) ∧ ∃ iStar ∈ S, u βMinus iStar = w iStar := by
  let U : Set ℝ := {β : ℝ | ∀ k : Λ, u β k ≤ w k}
  have hU_closed : IsClosed U := by
    have heq : U = ⋂ k : Λ, {β : ℝ | u β k ≤ w k} := by ext β; simp [U]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_le (hFol.continuous_coord k) continuous_const
  have hβLo_mem : βLo ∈ U := fun k ↦ by
    by_cases hkS : k ∈ S
    · exact hw_lo k hkS
    · rw [hw_out k hkS]; exact hFol.mono k hβLo₀
  have hU_ne : U.Nonempty := ⟨βLo, hβLo_mem⟩
  have hlt_β₀_mem : ∀ β ∈ U, β < β₀ := by
    intro β hβ
    by_contra hge
    push Not at hge
    have hmono : u β₀ i₀ ≤ u β i₀ := hFol.mono i₀ hge
    linarith [hβ i₀]
  have hU_bdd : BddAbove U := ⟨β₀, fun β hβ ↦ le_of_lt (hlt_β₀_mem β hβ)⟩
  let βMinus : ℝ := sSup U
  have hβMinus_mem : βMinus ∈ U := hU_closed.csSup_mem hU_ne hU_bdd
  have hlt_β₀ : βMinus < β₀ := hlt_β₀_mem βMinus hβMinus_mem
  refine ⟨βMinus, hlt_β₀, hβMinus_mem, ?_⟩
  by_contra hNoTouch
  push Not at hNoTouch
  have hlt_S : ∀ j ∈ S, u βMinus j < w j :=
    fun j hj ↦ lt_of_le_of_ne (hβMinus_mem j) (hNoTouch j hj)
  have hev : ∀ᶠ β : ℝ in 𝓝 βMinus, ∀ j ∈ S, u β j < w j := by
    refine finset_eventually_all_main S fun j hj ↦ ?_
    exact ((hFol.continuous_coord j).continuousAt (x := βMinus)).eventually
      (Iio_mem_nhds (hlt_S j hj))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hev
  let β' : ℝ := min ((βMinus + β₀) / 2) (βMinus + δ / 2)
  have hβMinus_lt : βMinus < β' := lt_min (by linarith) (by linarith)
  have hle_β₀' : β' ≤ β₀ := (min_le_left _ _).trans (by linarith)
  have hdist : dist β' βMinus < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hβMinus_lt)]
    have hle : β' ≤ βMinus + δ / 2 := min_le_right _ _
    linarith
  have hβ'_S : ∀ j ∈ S, u β' j < w j := hball hdist
  have hβ'_mem : β' ∈ U := fun k ↦ by
    by_cases hkS : k ∈ S
    · exact le_of_lt (hβ'_S k hkS)
    · rw [hw_out k hkS]; exact hFol.mono k hle_β₀'
  exact absurd (le_csSup hU_bdd hβ'_mem) (not_le_of_gt hβMinus_lt)

end Helpers

section MainResults

variable {Λ : Type*} [PseudoMetricSpace Λ] [Infinite Λ]

/-- Shared local-obstacle core step: given any leaf comparison rule showing that two ordered
foliation leaves `u β₁ ≤ u β₂` agreeing at an external site `jStar` must also agree at `i₀`,
every leaf `u β₀` of `u` is a ground state under `IsCompactSupportSummable`. -/
private theorem isGroundState_of_leaf_eq_at_site (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) (hTrans : IsFerromagneticTransitive H u)
    (hComp : IsCompactSupportSummable H u)
    (hLeafEq : ∀ {β₁ β₂ : ℝ}, β₁ ≤ β₂ → (∃ jStar : Λ, u β₁ jStar = u β₂ jStar) →
      ∀ i₀ : Λ, u β₁ i₀ = u β₂ i₀)
    (β₀ : ℝ) :
    IsGroundState H (u β₀) := by
  classical
  rw [isGroundState_iff]
  intro φ hφ_fin
  have hSumDiff : SummableEnergyDiff H φ (u β₀) (Function.support φ) :=
    summableEnergyDiff_of_finite_support hBalls hFerro hFol.mono hFol.tendsto_atTop
      hFol.tendsto_atBot hComp β₀ hφ_fin
  refine ⟨hSumDiff, ?_⟩
  by_contra hpos
  push Not at hpos
  have hsupp_ne : (Function.support φ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hφ0 : φ = 0 := by
      ext k
      by_contra hne
      exact Set.notMem_empty k (hempty ▸ hne)
    subst hφ0
    simp at hpos
  let B₀ : Finset Λ := hφ_fin.toFinset
  have hB₀_ne : B₀.Nonempty := by
    obtain ⟨k, hk⟩ := hsupp_ne
    exact ⟨k, hφ_fin.mem_toFinset.mpr hk⟩
  let S : Finset Λ := connectedHull hFerro hTrans B₀
  have hS_ne : S.Nonempty := connectedHull_nonempty hFerro hTrans hB₀_ne
  have hS_conn : IsGraphConnectedSet (ferromagneticGraph H u) (S : Set Λ) :=
    isGraphConnectedSet_connectedHull hFerro hTrans hB₀_ne
  have hsupp_sub_S : Function.support φ ⊆ (S : Set Λ) := by
    intro k hk
    have hkB₀ : k ∈ B₀ := hφ_fin.mem_toFinset.mpr hk
    exact Finset.mem_coe.mpr (subset_connectedHull hFerro hTrans B₀ hkB₀)
  have hloc_φ_neg : localEnergy H (u β₀) S (S.restrict φ) < 0 := by
    rw [localEnergy_restrict_eq H (u β₀) hsupp_sub_S, energyDiff_eq_support H hsupp_sub_S]
    linarith
  obtain ⟨βLo, βHi, hβLo₀, hβHi₀, hLo_lt, hHi_gt⟩ :=
    exists_foliation_bracket_leaves hFol β₀ S φ
  let a : S → ℝ := fun j ↦ u βLo j.1 - u β₀ j.1
  let b : S → ℝ := fun j ↦ u βHi j.1 - u β₀ j.1
  have ha_neg : ∀ j : S, a j < 0 := fun j ↦ by
    have h := (lt_min_iff.mp (hLo_lt j.1 j.2)).1
    dsimp [a]; linarith
  have hb_pos : ∀ j : S, 0 < b j := fun j ↦ by
    have h := (max_lt_iff.mp (hHi_gt j.1 j.2)).1
    dsimp [b]; linarith
  have hab : ∀ j : S, a j ≤ b j := fun j ↦ le_of_lt ((ha_neg j).trans (hb_pos j))
  obtain ⟨xStar, hxStar_box, hxStar_min, hlow, hhigh, _⟩ :=
    exists_box_minimizer_localEnergy hBalls hFerro hFol.mono hFol.tendsto_atTop
      hFol.tendsto_atBot hComp β₀ S hab
  have hφ_in_box : ∀ j : S, a j ≤ (S.restrict φ) j ∧ (S.restrict φ) j ≤ b j := by
    intro j
    have hlo := (lt_min_iff.mp (hLo_lt j.1 j.2)).2
    have hhi := (max_lt_iff.mp (hHi_gt j.1 j.2)).2
    dsimp [a, b, Finset.restrict]
    exact ⟨by linarith, by linarith⟩
  have hxStar_neg : localEnergy H (u β₀) S xStar < 0 :=
    lt_of_le_of_lt (hxStar_min (S.restrict φ) hφ_in_box) hloc_φ_neg
  have hxStar_ne_zero : xStar ≠ 0 := by
    intro h0
    rw [h0, localEnergy_zero] at hxStar_neg
    exact lt_irrefl 0 hxStar_neg
  let φStar : Λ → ℝ := extendFromFinset S xStar
  let w : Λ → ℝ := u β₀ + φStar
  have hw_fin : (Function.support φStar).Finite := finite_support_extendFromFinset S xStar
  have hw_sum : ∀ i : Λ, SummableEulerLagrange H i w := fun i ↦
    summableEulerLagrange_add_finite_support hFerro hFol.mono hFol.tendsto_atTop
      hFol.tendsto_atBot hComp β₀ hw_fin i
  have hw_out : ∀ k : Λ, k ∉ S → w k = u β₀ k := fun k hk ↦ by
    simp [w, φStar, extendFromFinset_notMem _ hk]
  have hw_mem : ∀ (j : Λ) (hj : j ∈ S), w j = u β₀ j + xStar ⟨j, hj⟩ := fun j hj ↦ by
    simp [w, φStar, extendFromFinset_mem _ hj]
  obtain ⟨jStar, hjStar_notMem, hjStar_dist⟩ :=
    exists_notMem_distToSet_le_one hFerro hTrans hS_ne
  by_cases hCaseA : ∃ j : S, 0 < xStar j
  · -- Case A: `xStar` is strictly positive at some site `i₀ ∈ S`
    obtain ⟨⟨i₀, hi₀S⟩, hi₀_pos⟩ := hCaseA
    have hw_hi : ∀ j ∈ S, w j ≤ u βHi j := fun j hj ↦ by
      have h := (hxStar_box ⟨j, hj⟩).2
      rw [hw_mem j hj]; dsimp [b] at h; linarith
    have hw_gt : u β₀ i₀ < w i₀ := by rw [hw_mem i₀ hi₀S]; linarith
    obtain ⟨βPlus, hβ₀_lt, hw_le_plus, hTouch⟩ :=
      exists_upper_touching_leaf hFol (le_of_lt hβHi₀) hw_out hw_hi hw_gt
    have hOnContact : ∀ i ∈ (S : Set Λ), w i = u βPlus i →
        SummableEulerLagrange H i w ∧ SummableEulerLagrange H i (u βPlus) ∧
          eulerLagrangeOp H i w ≤ eulerLagrangeOp H i (u βPlus) := by
      intro i hiS hwi_eq
      have hiS' : i ∈ S := Finset.mem_coe.mp hiS
      obtain ⟨hSumPlus, hELPlus⟩ := isEquilibrium_iff.mp (hFol.equilibrium βPlus) i
      have hx_nonneg : 0 ≤ xStar ⟨i, hiS'⟩ := by
        have hmono : u β₀ i ≤ u βPlus i := hFol.mono i (le_of_lt hβ₀_lt)
        have hm := hw_mem i hiS'
        linarith
      have ha_lt_x : a ⟨i, hiS'⟩ < xStar ⟨i, hiS'⟩ :=
        lt_of_lt_of_le (ha_neg ⟨i, hiS'⟩) hx_nonneg
      have hEL_w : eulerLagrangeOp H i w ≤ 0 := hlow ⟨i, hiS'⟩ ha_lt_x
      exact ⟨hw_sum i, hSumPlus, by linarith⟩
    have hTouch' : ∃ iStar ∈ (S : Set Λ), w iStar = u βPlus iStar := by
      obtain ⟨iStar, hiStar, heq⟩ := hTouch
      exact ⟨iStar, Finset.mem_coe.mpr hiStar, heq⟩
    have hEqDist := (eq_on_distToSet_le_one_of_contact_obstacle hFerro hTrans hS_conn
      hw_le_plus hOnContact hTouch').2
    have hjStar_eq : u β₀ jStar = u βPlus jStar := by
      rw [← hw_out jStar hjStar_notMem]
      exact hEqDist jStar hjStar_dist
    have hi₀_eq : u β₀ i₀ = u βPlus i₀ :=
      hLeafEq (le_of_lt hβ₀_lt) ⟨jStar, hjStar_eq⟩ i₀
    linarith [hw_le_plus i₀]
  · -- Case B: `xStar ≤ 0` on `S`, and strictly negative at some site `i₀ ∈ S`
    push Not at hCaseA
    have hExistsNeg : ∃ j : S, xStar j < 0 := by
      by_contra hall_ge
      push Not at hall_ge
      apply hxStar_ne_zero
      ext j
      exact le_antisymm (hCaseA j) (hall_ge j)
    obtain ⟨⟨i₀, hi₀S⟩, hi₀_neg⟩ := hExistsNeg
    have hw_lo : ∀ j ∈ S, u βLo j ≤ w j := fun j hj ↦ by
      have h := (hxStar_box ⟨j, hj⟩).1
      rw [hw_mem j hj]; dsimp [a] at h; linarith
    have hw_lt : w i₀ < u β₀ i₀ := by rw [hw_mem i₀ hi₀S]; linarith
    obtain ⟨βMinus, hβMinus_lt, hminus_le_w, hTouch⟩ :=
      exists_lower_touching_leaf hFol (le_of_lt hβLo₀) hw_out hw_lo hw_lt
    have hOnContact : ∀ i ∈ (S : Set Λ), u βMinus i = w i →
        SummableEulerLagrange H i (u βMinus) ∧ SummableEulerLagrange H i w ∧
          eulerLagrangeOp H i (u βMinus) ≤ eulerLagrangeOp H i w := by
      intro i hiS hwi_eq
      have hiS' : i ∈ S := Finset.mem_coe.mp hiS
      obtain ⟨hSumMinus, hELMinus⟩ := isEquilibrium_iff.mp (hFol.equilibrium βMinus) i
      have hx_lt_b : xStar ⟨i, hiS'⟩ < b ⟨i, hiS'⟩ :=
        lt_of_le_of_lt (hCaseA ⟨i, hiS'⟩) (hb_pos ⟨i, hiS'⟩)
      have hEL_w : 0 ≤ eulerLagrangeOp H i w := hhigh ⟨i, hiS'⟩ hx_lt_b
      exact ⟨hSumMinus, hw_sum i, by linarith⟩
    have hTouch' : ∃ iStar ∈ (S : Set Λ), u βMinus iStar = w iStar := by
      obtain ⟨iStar, hiStar, heq⟩ := hTouch
      exact ⟨iStar, Finset.mem_coe.mpr hiStar, heq⟩
    have hEqDist := (eq_on_distToSet_le_one_of_contact_obstacle hFerro hTrans hS_conn
      hminus_le_w hOnContact hTouch').2
    have hjStar_eq : u βMinus jStar = u β₀ jStar := by
      rw [← hw_out jStar hjStar_notMem]
      exact hEqDist jStar hjStar_dist
    have hi₀_eq : u βMinus i₀ = u β₀ i₀ :=
      hLeafEq (le_of_lt hβMinus_lt) ⟨jStar, hjStar_eq⟩ i₀
    linarith [hminus_le_w i₀]

/-- Generalized main theorem under compact-support summability: on an infinite site space `Λ` with
finite metric balls, if `H` is ferromagnetic, `u` is a foliation of equilibria (`(A1)`–`(A4)`),
and `H` is ferromagnetically transitive and compact-support summable with respect to `u`, then
every leaf `u β₀` is a ground state. -/
theorem isGroundState_of_isFoliation_of_compactSupportSummable (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) (hTrans : IsFerromagneticTransitive H u)
    (hComp : IsCompactSupportSummable H u) (β₀ : ℝ) :
    IsGroundState H (u β₀) := by
  refine isGroundState_of_leaf_eq_at_site hBalls hFerro hFol hTrans hComp ?_ β₀
  intro β₁ β₂ hle ⟨jStar, hjStar_eq⟩ i₀
  have hDich := eq_or_forall_lt_of_le_equilibria hFerro hTrans (hFol.equilibrium β₁)
    (hFol.equilibrium β₂) (fun k ↦ hFol.mono k hle)
  rcases hDich with heq | hlt
  · exact congrFun heq i₀
  · exact False.elim ((ne_of_lt (hlt jStar)) hjStar_eq)

/-- Main general ground-state theorem: on an infinite site space `Λ` with finite metric balls, if
`H` is a `C²` ferromagnetic interaction potential, `u : ℝ → Λ → ℝ` is a foliation of equilibria
(`(A1)`–`(A4)`), and `H` is ferromagnetically transitive and `u^β`-summable with respect to `u`,
then for every `β : ℝ` the equilibrium `u β` is a ground state. -/
theorem isGroundState_of_isFoliation (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) (hTrans : IsFerromagneticTransitive H u)
    (hSummable : IsSummableInteraction H u) (β : ℝ) :
    IsGroundState H (u β) :=
  isGroundState_of_isFoliation_of_compactSupportSummable hBalls hFerro hFol hTrans
    hSummable.compactSupport β

/-- Strict-foliation ground-state theorem: when `u` is a strict foliation (`(A2)'`), compact-support
summability alone suffices and equality at the external neighbor `jStar` directly implies equality
of the leaf parameters `β₁ = β₂` by strict coordinate monotonicity, without invoking global
equilibrium comparison. -/
theorem isGroundState_of_isStrictFoliation (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hStrict : IsStrictFoliation H u) (hTrans : IsFerromagneticTransitive H u)
    (hComp : IsCompactSupportSummable H u) (β : ℝ) :
    IsGroundState H (u β) := by
  refine isGroundState_of_leaf_eq_at_site hBalls hFerro hStrict.toIsFoliation hTrans hComp ?_ β
  intro β₁ β₂ _ ⟨jStar, hjStar_eq⟩ i₀
  have hβ_eq : β₁ = β₂ := (hStrict.strictMono jStar).injective hjStar_eq
  rw [hβ_eq]

/-- Finite-volume maximization corollary for foliations: under the hypotheses of
`isGroundState_of_isFoliation_of_compactSupportSummable`, on every finite cluster `S : Finset Λ`
the trivial perturbation `φStar = 0` is supported in `S`, attains the supremum of
`energyDiff H · (u β) S` over perturbations supported in `S`, and satisfies
`eulerLagrangeOp H i (u β + φStar) = 0` for all `i ∈ S`. -/
theorem exists_maximizer_of_isFoliation (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) (hTrans : IsFerromagneticTransitive H u)
    (hComp : IsCompactSupportSummable H u) (β : ℝ) (S : Finset Λ) :
    ∃ φStar : Λ → ℝ,
      Function.support φStar ⊆ (S : Set Λ) ∧
      (∀ φ : Λ → ℝ, Function.support φ ⊆ (S : Set Λ) →
        energyDiff H φ (u β) (S : Set Λ) ≤ energyDiff H φStar (u β) (S : Set Λ)) ∧
      energyDiff H φStar (u β) (S : Set Λ) =
        sSup {energyDiff H φ (u β) (S : Set Λ) |
          (φ : Λ → ℝ) (_ : Function.support φ ⊆ (S : Set Λ))} ∧
      ∀ i ∈ S, eulerLagrangeOp H i (u β + φStar) = 0 := by
  have hGS : IsGroundState H (u β) :=
    isGroundState_of_isFoliation_of_compactSupportSummable hBalls hFerro hFol hTrans hComp β
  have hsupp0 : Function.support (0 : Λ → ℝ) ⊆ (S : Set Λ) := by simp
  have hmax : ∀ φ : Λ → ℝ, Function.support φ ⊆ (S : Set Λ) →
      energyDiff H φ (u β) (S : Set Λ) ≤ energyDiff H 0 (u β) (S : Set Λ) := by
    intro φ hsupp
    have hfin : (Function.support φ).Finite := S.finite_toSet.subset hsupp
    rw [energyDiff_zero, energyDiff_eq_support H hsupp]
    exact (isGroundState_iff.mp hGS φ hfin).2
  have hgr : IsGreatest
      {energyDiff H φ (u β) (S : Set Λ) | (φ : Λ → ℝ) (_ : Function.support φ ⊆ (S : Set Λ))}
      (energyDiff H 0 (u β) (S : Set Λ)) :=
    ⟨⟨0, hsupp0, rfl⟩, fun _ ⟨φ, hsupp, hval⟩ ↦ hval ▸ hmax φ hsupp⟩
  refine ⟨0, hsupp0, hmax, hgr.csSup_eq.symm, fun i _ ↦ ?_⟩
  rw [add_zero]
  exact (isEquilibrium_iff.mp (hFol.equilibrium β) i).2

end MainResults

end Papers.arxiv_1506_03582
