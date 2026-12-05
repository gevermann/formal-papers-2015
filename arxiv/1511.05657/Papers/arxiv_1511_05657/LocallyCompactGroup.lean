module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Anh Tuan, "A short proof of the
   converse to a theorem of Steinhaus", arXiv:1511.05657 (v1), https://arxiv.org/abs/1511.05657v1.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.Algebra.Star.Unitary
public import Papers.arxiv_1511_05657.ConverseSteinhaus

/-!
# Converse Steinhaus Theorem on Locally Compact Groups

This module formalizes the characterization of measures with the Steinhaus property on arbitrary
locally compact Hausdorff Borel groups under standard Lean axioms, without any metrizability,
first-countability, second-countability, $\sigma$-compactness, or commutativity assumption on the
group.

Given a locally compact Hausdorff topological group $G$ equipped with its Borel $\sigma$-algebra,
a regular left Haar measure $m$, and an inner regular locally finite Borel measure $\mu$, the
measure $\mu$ satisfies the group Steinhaus property—meaning that $1 \in \mathrm{int}(A / A)$ for
every $\mu$-null-measurable set $A \subseteq G$ with $\mu(A) > 0$—if and only if $\mu$ is
absolutely continuous with respect to $m$. The proof reduces from a compact subset $K$ inside an
open $\sigma$-compact subgroup $H \le G$ to a second-countable locally compact quotient group
$H / N$ via a Kakutani–Kodaira compact normal subgroup construction, and applies Tonelli's theorem
to left translates in the second-countable quotient.

## Main declarations

* `Papers.arxiv_1511_05657.HasGroupSteinhausProperty` /
  `Papers.arxiv_1511_05657.HasAddGroupSteinhausProperty`: the multiplicative and additive group
  Steinhaus properties for a measure $\mu$ on a topological group.
* `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_def`,
  `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_iff`,
  `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_iff_div_mem_nhds_one`,
  `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_iff_measurableSet`,
  `Papers.arxiv_1511_05657.hasAddGroupSteinhausProperty_real_iff`: unfolding, characterization,
  and real-line consistency equivalences (together with additive counterparts).
* `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_of_absolutelyContinuous` /
  `Papers.arxiv_1511_05657.hasAddGroupSteinhausProperty_of_absolutelyContinuous`: every measure
  absolutely continuous with respect to an inner regular Haar measure has the Steinhaus property.
* `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_iff_absolutelyContinuous` /
  `Papers.arxiv_1511_05657.hasAddGroupSteinhausProperty_iff_absolutelyContinuous`: Simmons's
  converse Steinhaus theorem on arbitrary locally compact Hausdorff Borel groups.
* `Papers.arxiv_1511_05657.hasAddGroupSteinhausProperty_haarAddCircle`,
  `Papers.arxiv_1511_05657.not_hasAddGroupSteinhausProperty_dirac_addCircle`,
  `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_haar_circle`,
  `Papers.arxiv_1511_05657.not_hasGroupSteinhausProperty_dirac_circle`,
  `Papers.arxiv_1511_05657.exists_mul_ne_comm_circle_prod_unitaryTwoInt`,
  `Papers.arxiv_1511_05657.hasGroupSteinhausProperty_haar_circle_prod_unitaryTwoInt`,
  `Papers.arxiv_1511_05657.not_hasGroupSteinhausProperty_dirac_circle_prod_unitaryTwoInt`:
  concrete abelian and non-abelian locally compact Lie group witnesses on `AddCircle (1 : ℝ)`,
  `Circle`, and `Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)`.

## Source correspondence

* `main.tex`, lines 116–118 (`arXiv:1511.05657v1`), Remark 2, citing S. M. Simmons,
  *"A converse Steinhaus theorem for locally compact groups"*, Proc. Amer. Math. Soc. 49 (1975),
  383–386: `hasGroupSteinhausProperty_iff_absolutelyContinuous` and
  `hasAddGroupSteinhausProperty_iff_absolutelyContinuous`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_1511_05657

/-! ### 1. Group Steinhaus Property and Basic Equivalences -/

section Defs

/-- A measure `μ` on a topological group `G` has the group Steinhaus property if for every
`μ`-null-measurable set `A ⊆ G` with `0 < μ A`, the identity `1` belongs to `interior (A / A)`. -/
@[to_additive
/-- A measure `μ` on a topological additive group `G` has the additive group Steinhaus property if
for every `μ`-null-measurable set `A ⊆ G` with `0 < μ A`, `0` belongs to `interior (A - A)`. -/]
def HasGroupSteinhausProperty {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) : Prop :=
  ∀ A : Set G, NullMeasurableSet A μ → 0 < μ A → (1 : G) ∈ interior (A / A)

/-- Unfolding equivalence for `HasGroupSteinhausProperty`. -/
@[to_additive /-- Unfolding equivalence for `HasAddGroupSteinhausProperty`. -/]
theorem hasGroupSteinhausProperty_def {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) :
    HasGroupSteinhausProperty μ ↔
      ∀ A : Set G, NullMeasurableSet A μ → 0 < μ A → (1 : G) ∈ interior (A / A) :=
  Iff.rfl

@[to_additive (attr := simp, grind =)]
theorem hasGroupSteinhausProperty_iff {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) :
    HasGroupSteinhausProperty μ ↔
      ∀ A : Set G, NullMeasurableSet A μ → 0 < μ A → (1 : G) ∈ interior (A / A) :=
  Iff.rfl

/-- Characterization of `HasGroupSteinhausProperty` in terms of neighborhoods of `1`: `A / A` lies
in `𝓝 1` for every `μ`-null-measurable set `A` of positive `μ`-measure. -/
@[to_additive
/-- Characterization of `HasAddGroupSteinhausProperty` in terms of neighborhoods of `0`: `A - A`
lies in `𝓝 0` for every `μ`-null-measurable set `A` of positive `μ`-measure. -/]
theorem hasGroupSteinhausProperty_iff_div_mem_nhds_one {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G) :
    HasGroupSteinhausProperty μ ↔
      ∀ A : Set G, NullMeasurableSet A μ → 0 < μ A → A / A ∈ 𝓝 (1 : G) := by
  simp_rw [hasGroupSteinhausProperty_def, mem_interior_iff_mem_nhds]

/-- Characterization of `HasGroupSteinhausProperty` using genuinely measurable sets rather than
`μ`-null-measurable sets. -/
@[to_additive
/-- Characterization of `HasAddGroupSteinhausProperty` using genuinely measurable sets rather than
`μ`-null-measurable sets. -/]
theorem hasGroupSteinhausProperty_iff_measurableSet {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G) :
    HasGroupSteinhausProperty μ ↔
      ∀ A : Set G, MeasurableSet A → 0 < μ A → (1 : G) ∈ interior (A / A) := by
  refine ⟨fun h A hA hμA ↦ h A hA.nullMeasurableSet hμA, fun h A hA hμA ↦ ?_⟩
  obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have hμB : 0 < μ B := by rwa [measure_congr hBae]
  exact interior_mono (div_subset_div hBA hBA) (h B hBm hμB)

/-- On `ℝ`, the additive group Steinhaus property `HasAddGroupSteinhausProperty μ` coincides with
the open-interval Steinhaus property `HasSteinhausProperty μ`. -/
theorem hasAddGroupSteinhausProperty_real_iff (μ : Measure ℝ) :
    HasAddGroupSteinhausProperty μ ↔ HasSteinhausProperty μ :=
  (hasAddGroupSteinhausProperty_def μ).trans (hasSteinhausProperty_iff_zero_mem_interior μ).symm

end Defs

/-! ### 2. Sufficiency of Absolute Continuity -/

section Sufficiency

/-- Any measure `μ` on a locally compact Borel group `G` that is absolutely continuous with respect
to an inner regular left Haar measure `m` satisfies `HasGroupSteinhausProperty μ`. -/
@[to_additive
/-- Any measure `μ` on a locally compact Borel additive group `G` that is absolutely continuous
with respect to an inner regular left additive Haar measure `m` satisfies
`HasAddGroupSteinhausProperty μ`. -/]
theorem hasGroupSteinhausProperty_of_absolutelyContinuous {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ m : Measure G} [m.IsHaarMeasure]
    [m.InnerRegular] (hμ : μ ≪ m) :
    HasGroupSteinhausProperty μ := by
  rw [hasGroupSteinhausProperty_iff_measurableSet]
  intro A hA hμA
  have hmA : 0 < m A := pos_iff_ne_zero.mpr fun hm0 ↦ hμA.ne' (hμ hm0)
  exact mem_interior_iff_mem_nhds.mpr (Measure.div_mem_nhds_one_of_haar_pos m A hA hmA)

@[to_additive]
private lemma hasGroupSteinhausProperty_of_ac_regular {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ m : Measure G} [μ.InnerRegular]
    [m.IsHaarMeasure] [m.Regular] (hμ : μ ≪ m) :
    HasGroupSteinhausProperty μ := by
  rw [hasGroupSteinhausProperty_iff_measurableSet]
  intro A hA hμA
  obtain ⟨K, hKA, hKc, hμK⟩ := hA.exists_lt_isCompact hμA
  have hmK : 0 < m K := pos_iff_ne_zero.mpr fun hm0 ↦ hμK.ne' (hμ hm0)
  have hKK : K / K ∈ 𝓝 (1 : G) :=
    Measure.div_mem_nhds_one_of_haar_pos_ne_top m K hKc.measurableSet hmK hKc.measure_lt_top.ne
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hKK (div_subset_div hKA hKA))

end Sufficiency

/-! ### 3. Second-Countable Quotient Case and Kakutani–Kodaira Helpers -/

section Helpers

@[to_additive]
private lemma exists_borel_subset_notMem_interior_div_of_secondCountable
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (lamQ ν : Measure Q) [lamQ.IsHaarMeasure] [IsFiniteMeasure ν]
    {KQ : Set Q} (hKQ : IsCompact KQ) (hνK : 0 < ν KQ) (hlamK : lamQ KQ = 0) :
    ∃ B ⊆ KQ, MeasurableSet B ∧ 0 < ν B ∧ (1 : Q) ∉ interior (B / B) := by
  have hKQm : MeasurableSet KQ := hKQ.measurableSet
  let F : Q × Q → ℝ≥0∞ := fun p ↦ KQ.indicator 1 (p.1⁻¹ * p.2)
  have hFm : Measurable F :=
    (measurable_const.indicator hKQm).comp (measurable_fst.inv.mul measurable_snd)
  have h_left (q : Q) : (fun y ↦ F (q, y)) = (q • KQ).indicator 1 := by
    ext y
    by_cases hy : q⁻¹ * y ∈ KQ
    · have hy' : y ∈ q • KQ := by rwa [mem_smul_set_iff_inv_smul_mem]
      simp [F, hy, hy']
    · have hy' : y ∉ q • KQ := by rwa [mem_smul_set_iff_inv_smul_mem]
      simp [F, hy, hy']
  have h_right (y : Q) : (fun q ↦ F (q, y)) = (y • KQ⁻¹).indicator 1 := by
    ext q
    have hiff : q⁻¹ * y ∈ KQ ↔ q ∈ y • KQ⁻¹ := by
      rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Set.mem_inv, mul_inv_rev, inv_inv]
    by_cases hq : q⁻¹ * y ∈ KQ
    · simp [F, hq, hiff.mp hq]
    · simp [F, hq, mt hiff.mpr hq]
  have h_nu (q : Q) : (∫⁻ y, F (q, y) ∂ν) = ν (q • KQ) := by
    rw [h_left, lintegral_indicator_one (hKQm.const_smul q)]
  have h_lam (y : Q) : (∫⁻ q, F (q, y) ∂lamQ) = 0 := by
    rw [h_right, lintegral_indicator_one (hKQm.inv.const_smul y), measure_smul,
      (measure_inv_null lamQ).mpr hlamK]
  have h_tonelli : (∫⁻ q, ν (q • KQ) ∂lamQ) = 0 := by
    simp_rw [← h_nu]
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    simp_rw [h_lam, lintegral_zero]
  have h_meas_nu : Measurable fun q : Q ↦ ν (q • KQ) := by
    simpa only [h_nu] using hFm.lintegral_prod_right' (ν := ν)
  have hae : ∀ᵐ q ∂lamQ, ν (q • KQ) = 0 := (lintegral_eq_zero_iff h_meas_nu).mp h_tonelli
  obtain ⟨U, hU_basis⟩ := (𝓝 (1 : Q)).exists_antitone_basis
  have h_ex (k : ℕ) : ∃ q ∈ U k, ν (q • KQ) = 0 := by
    have hUk_pos : 0 < lamQ (U k) := Measure.measure_pos_of_mem_nhds lamQ (hU_basis.mem k)
    by_contra! h_none
    have h_sub : U k ⊆ {q : Q | ¬ ν (q • KQ) = 0} := fun q hq ↦ h_none q hq
    exact hUk_pos.ne' (measure_mono_null h_sub hae)
  choose q hqU hq0 using h_ex
  have hq_lim : Tendsto q atTop (𝓝 (1 : Q)) :=
    hU_basis.tendsto_right_iff.mpr fun k _ ↦
      eventually_atTop.mpr ⟨k, fun m hm ↦ hU_basis.2 hm (hqU m)⟩
  let B : Set Q := KQ \ ⋃ k : ℕ, q k • KQ
  have hBm : MeasurableSet B := hKQm.diff (MeasurableSet.iUnion fun k ↦ hKQm.const_smul (q k))
  have hνB : 0 < ν B := by
    rw [measure_sdiff_null (measure_iUnion_null hq0)]
    exact hνK
  refine ⟨B, sdiff_subset, hBm, hνB, fun h1 ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hq_lim.eventually (mem_interior_iff_mem_nhds.mp h1)).exists
  rcases mem_div.mp hk with ⟨x, hxB, y, hyB, hxy⟩
  have hx_eq : x = q k • y := by
    rw [smul_eq_mul, ← hxy, div_mul_cancel]
  exact hxB.2 (mem_iUnion.mpr ⟨k, hx_eq ▸ smul_mem_smul_set hyB.1⟩)

@[to_additive]
private lemma pow_inv_subset_of_symm {G : Type*} [Group G] {U : Set G} (hU : U⁻¹ = U) :
    ∀ k : ℕ, (U ^ k)⁻¹ ⊆ U ^ k
  | 0 => by simp
  | k + 1 => by
      rintro x hx
      rw [Set.mem_inv, pow_succ] at hx
      rcases mem_mul.mp hx with ⟨y, hy, z, hz, hyz⟩
      have hx_eq : x = z⁻¹ * y⁻¹ := by
        rw [← mul_inv_rev, hyz, inv_inv]
      rw [hx_eq, pow_succ']
      exact mul_mem_mul (hU ▸ Set.inv_mem_inv.mpr hz)
        (pow_inv_subset_of_symm hU k (Set.inv_mem_inv.mpr hy))

@[to_additive]
private lemma exists_conj_nhds_one_subset {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {K U : Set H} (hK : IsCompact K) (hU : U ∈ 𝓝 (1 : H)) :
    ∃ V ∈ 𝓝 (1 : H), ∀ x ∈ K, ∀ v ∈ V, x * v * x⁻¹ ∈ U := by
  refine hK.induction_on ⟨univ, univ_mem, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨V, hV, hsub⟩
    exact ⟨V, hV, fun x hx v hv ↦ hsub x (hst hx) v hv⟩
  · rintro s t ⟨V₁, hV₁, h₁⟩ ⟨V₂, hV₂, h₂⟩
    refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, fun x hx v hv ↦ ?_⟩
    rcases hx with hx | hx
    · exact h₁ x hx v hv.1
    · exact h₂ x hx v hv.2
  · intro x _
    have hcont : Continuous fun p : H × H ↦ p.1 * p.2 * p.1⁻¹ :=
      (continuous_fst.mul continuous_snd).mul continuous_fst.inv
    have hmem : (fun p : H × H ↦ p.1 * p.2 * p.1⁻¹) ⁻¹' U ∈ 𝓝 (x, (1 : H)) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨t, ht, V, hV, htV⟩
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, V, hV, fun y hy v hv ↦ htV (mk_mem_prod hy hv)⟩

@[to_additive]
private lemma exists_compact_symm_nhds_one_subset {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] {W : Set H}
    (hW : W ∈ 𝓝 (1 : H)) :
    ∃ V : Set H, IsCompact V ∧ V ∈ 𝓝 (1 : H) ∧ V⁻¹ = V ∧ V ⊆ W := by
  obtain ⟨C, hCn, hCW, hCc⟩ := local_compact_nhds hW
  have hCinv : C⁻¹ ∈ 𝓝 (1 : H) := by
    have : Inv.inv ⁻¹' C ∈ 𝓝 (1 : H) :=
      continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hCn)
    simpa only [inv_preimage] using this
  refine ⟨C ∩ C⁻¹, hCc.inter_right hCc.inv.isClosed, inter_mem hCn hCinv, ?_,
    inter_subset_left.trans hCW⟩
  ext x
  simp [and_comm]

@[to_additive]
private lemma exists_next_kakutani_nhds_one {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    {Vn W L : Set H} (hVn : Vn ∈ 𝓝 (1 : H)) (hW : W ∈ 𝓝 (1 : H)) (hLc : IsCompact L) :
    ∃ V' : Set H, IsCompact V' ∧ V' ∈ 𝓝 (1 : H) ∧ V'⁻¹ = V' ∧ V' ⊆ W ∧ V' * V' ⊆ Vn ∧
      ∀ x ∈ L, ∀ v ∈ V', x * v * x⁻¹ ∈ Vn := by
  have hmul : (fun p : H × H ↦ p.1 * p.2) ⁻¹' Vn ∈ 𝓝 ((1 : H), (1 : H)) :=
    continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hVn)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul
  rcases hmul with ⟨M₁, hM₁, M₂, hM₂, hM12⟩
  obtain ⟨Cconj, hCconj, hconj_sub⟩ := exists_conj_nhds_one_subset hLc hVn
  obtain ⟨V', hV'c, hV'n, hV's, hV'sub⟩ :=
    exists_compact_symm_nhds_one_subset (inter_mem (inter_mem hW (inter_mem hM₁ hM₂)) hCconj)
  refine ⟨V', hV'c, hV'n, hV's, hV'sub.trans (inter_subset_left.trans inter_subset_left), ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hM12 (mk_mem_prod (hV'sub ha).1.2.1 (hV'sub hb).1.2.2)
  · intro x hx v hv
    exact hconj_sub x hx v (hV'sub hv).2

private lemma eq_zero_of_forall_lt_inv_succ {x : ℝ≥0∞}
    (hx : ∀ n : ℕ, x < ((n : ℝ≥0∞) + 1)⁻¹) : x = 0 := by
  by_contra hx0
  have hinv_ne_top : x⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hx0
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hinv_ne_top
  have hlt : x⁻¹ < (n : ℝ≥0∞) + 1 := hn.trans_le le_self_add
  have hle : ((n : ℝ≥0∞) + 1)⁻¹ ≤ x := by
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hlt.le
  exact (hx n).not_ge hle

@[to_additive]
private lemma exists_measurable_pos_notMem_interior_div_of_exhaustion
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    {L : ℕ → Set H} (hLc : ∀ n : ℕ, IsCompact (L n)) (hL_mono : Monotone L)
    (hL_iUnion : (⋃ n : ℕ, L n) = univ)
    (μH mH : Measure H) [IsFiniteMeasureOnCompacts μH] [mH.IsHaarMeasure] [mH.OuterRegular]
    {KH : Set H} (hKHc : IsCompact KH) (hμH_KH : 0 < μH KH) (hmH_KH : mH KH = 0) :
    ∃ AH : Set H, MeasurableSet AH ∧ 0 < μH AH ∧ (1 : H) ∉ interior (AH / AH) := by
  have hO_ex (n : ℕ) : ∃ O : Set H, KH ⊆ O ∧ IsOpen O ∧ mH O < ((n : ℝ≥0∞) + 1)⁻¹ := by
    have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    obtain ⟨O, hKO, hOo, hmO⟩ := KH.exists_isOpen_lt_of_lt (((n : ℝ≥0∞) + 1)⁻¹) (hmH_KH ▸ hpos)
    exact ⟨O, hKO, hOo, hmO⟩
  choose O hKO hOo hmO using hO_ex
  have hW_ex (n : ℕ) : ∃ W ∈ 𝓝 (1 : H), KH * W ⊆ O n :=
    compact_open_separated_mul_right hKHc (hOo n) (hKO n)
  choose W hWn hKW using hW_ex
  let Vrec : ∀ n : ℕ, { S : Set H // IsCompact S ∧ S ∈ 𝓝 (1 : H) ∧ S⁻¹ = S ∧ S ⊆ W n } :=
    Nat.rec
      (let h0 := exists_compact_symm_nhds_one_subset (hWn 0)
       ⟨h0.choose, h0.choose_spec⟩)
      (fun n prev ↦
        let hstep := exists_next_kakutani_nhds_one prev.2.2.1 (hWn (n + 1)) (hLc n)
        ⟨hstep.choose, hstep.choose_spec.1, hstep.choose_spec.2.1, hstep.choose_spec.2.2.1,
          hstep.choose_spec.2.2.2.1⟩)
  let V : ℕ → Set H := fun n ↦ (Vrec n).1
  have hVc (n : ℕ) : IsCompact (V n) := (Vrec n).2.1
  have hVn (n : ℕ) : V n ∈ 𝓝 (1 : H) := (Vrec n).2.2.1
  have hVs (n : ℕ) : (V n)⁻¹ = V n := (Vrec n).2.2.2.1
  have hVW (n : ℕ) : V n ⊆ W n := (Vrec n).2.2.2.2
  have hVmul (n : ℕ) : V (n + 1) * V (n + 1) ⊆ V n :=
    (exists_next_kakutani_nhds_one (Vrec n).2.2.1 (hWn (n + 1)) (hLc n)).choose_spec.2.2.2.2.1
  have hVconj (n : ℕ) : ∀ x ∈ L n, ∀ v ∈ V (n + 1), x * v * x⁻¹ ∈ V n :=
    (exists_next_kakutani_nhds_one (Vrec n).2.2.1 (hWn (n + 1)) (hLc n)).choose_spec.2.2.2.2.2
  have hV_anti : Antitone V :=
    antitone_nat_of_succ_le fun n x hx ↦
      hVmul n ⟨x, hx, 1, mem_of_mem_nhds (hVn (n + 1)), mul_one x⟩
  let N : Subgroup H :=
    { carrier := ⋂ n : ℕ, V n
      one_mem' := mem_iInter.mpr fun n ↦ mem_of_mem_nhds (hVn n)
      mul_mem' := fun {a b} ha hb ↦
        mem_iInter.mpr fun n ↦
          hVmul n (mul_mem_mul (mem_iInter.mp ha (n + 1)) (mem_iInter.mp hb (n + 1)))
      inv_mem' := fun {a} ha ↦
        mem_iInter.mpr fun n ↦ by
          rw [← hVs n]
          exact Set.inv_mem_inv.mpr (mem_iInter.mp ha n) }
  have hN_normal : N.Normal := by
    refine ⟨fun z hz g ↦ mem_iInter.mpr fun k ↦ ?_⟩
    have hg_univ : g ∈ (⋃ m : ℕ, L m) := hL_iUnion.symm ▸ mem_univ g
    rcases mem_iUnion.mp hg_univ with ⟨m₀, hgm₀⟩
    let M := max k m₀
    exact hV_anti (le_max_left k m₀)
      (hVconj M g (hL_mono (le_max_right k m₀) hgm₀) z (mem_iInter.mp hz (M + 1)))
  have hN_closed : IsClosed (N : Set H) := isClosed_iInter fun n ↦ (hVc n).isClosed
  have hN_compact : IsCompact (N : Set H) :=
    (hVc 0).of_isClosed_subset hN_closed (iInter_subset V 0)
  let π : H →* H ⧸ N := QuotientGroup.mk' N
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hπ_surj : Function.Surjective π := QuotientGroup.mk_surjective
  have hπ_open : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have : SigmaCompactSpace (H ⧸ N) :=
    ⟨⟨fun n ↦ π '' L n, fun n ↦ (hLc n).image hπ_cont, by
      rw [← image_iUnion, hL_iUnion, image_univ, hπ_surj.range_eq]⟩⟩
  have h_nhds_basis : (𝓝 (1 : H ⧸ N)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ π '' V n) := by
    rw [Filter.hasBasis_iff]
    intro U
    refine ⟨fun hU ↦ ?_, ?_⟩
    · rcases mem_nhds_iff.mp hU with ⟨U', hU'U, hU'o, h1U'⟩
      let P : Set H := π ⁻¹' U'
      have hPo : IsOpen P := hU'o.preimage hπ_cont
      have hNP : (N : Set H) ⊆ P := fun z hz ↦ by
        change π z ∈ U'
        have hz1 : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
        rwa [hz1]
      have h_disj : Disjoint (V 0 ∩ Pᶜ) (⋂ n : ℕ, V n) :=
        disjoint_left.mpr fun x hx hxi ↦ hx.2 (hNP hxi)
      obtain ⟨n, hn⟩ :=
        ((hVc 0).inter_right hPo.isClosed_compl).elim_directed_family_closed V
          (fun k ↦ (hVc k).isClosed) h_disj hV_anti.directed_ge
      refine ⟨n, trivial, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      apply hU'U
      by_contra hxP
      exact disjoint_left.mp hn ⟨hV_anti (Nat.zero_le n) hx, hxP⟩ hx
    · rintro ⟨n, -, hnU⟩
      have h_img_nhds : π '' V n ∈ 𝓝 (π 1) := hπ_open.image_mem_nhds (hVn n)
      rw [map_one] at h_img_nhds
      exact mem_of_superset h_img_nhds hnU
  have : (𝓝 (1 : H ⧸ N)).IsCountablyGenerated := h_nhds_basis.isCountablyGenerated
  let uQ : UniformSpace (H ⧸ N) := IsTopologicalGroup.rightUniformSpace (H ⧸ N)
  have : (@uniformity (H ⧸ N) uQ).IsCountablyGenerated := by
    change (Filter.comap (fun p : (H ⧸ N) × (H ⧸ N) ↦ p.2 * p.1⁻¹)
      (𝓝 (1 : H ⧸ N))).IsCountablyGenerated
    infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace (H ⧸ N) :=
    @UniformSpace.pseudoMetrizableSpace (H ⧸ N) uQ _
  have : SecondCountableTopology (H ⧸ N) := inferInstance
  let mQ : MeasurableSpace (H ⧸ N) := borel (H ⧸ N)
  have : BorelSpace (H ⧸ N) := ⟨rfl⟩
  let lamQ : Measure (H ⧸ N) := mH.map π
  have : lamQ.IsMulLeftInvariant := isMulLeftInvariant_map π.toMulHom hπ_cont.measurable hπ_surj
  have : lamQ.IsHaarMeasure := by
    let K₀ : Set (H ⧸ N) := π '' V 1
    have hK₀c : IsCompact K₀ := (hVc 1).image hπ_cont
    have hK₀_nhds : K₀ ∈ 𝓝 (1 : H ⧸ N) := by
      simpa only [map_one] using hπ_open.image_mem_nhds (hVn 1)
    have hK₀_int : (interior K₀).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩
    have hK₀_pos : lamQ K₀ ≠ 0 := by
      have hopen : IsOpen (π ⁻¹' interior K₀) := isOpen_interior.preimage hπ_cont
      have hne : (π ⁻¹' interior K₀).Nonempty :=
        ⟨1, by simpa only [mem_preimage, map_one] using mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩
      have hle : mH (π ⁻¹' interior K₀) ≤ lamQ K₀ := by
        rw [Measure.map_apply hπ_cont.measurable hK₀c.measurableSet]
        exact measure_mono (preimage_mono interior_subset)
      exact ((hopen.measure_pos mH hne).trans_le hle).ne'
    have hK₀_lt_top : lamQ K₀ ≠ ∞ := by
      rw [Measure.map_apply hπ_cont.measurable hK₀c.measurableSet]
      have hsub : π ⁻¹' K₀ ⊆ V 0 := by
        rintro x ⟨v, hv, hvx⟩
        have hv1 : v⁻¹ * x ∈ V 1 := mem_iInter.mp (QuotientGroup.eq.mp hvx) 1
        have hx_eq : x = v * (v⁻¹ * x) := by group
        exact hx_eq ▸ hVmul 0 (mul_mem_mul hv hv1)
      exact ((measure_mono hsub).trans_lt (hVc 0).measure_lt_top).ne
    exact Measure.isHaarMeasure_of_isCompact_nonempty_interior lamQ K₀ hK₀c hK₀_int
      hK₀_pos hK₀_lt_top
  let S : Set H := KH * (N : Set H)
  have hSc : IsCompact S := hKHc.mul hN_compact
  let KQ : Set (H ⧸ N) := π '' KH
  have hKQc : IsCompact KQ := hKHc.image hπ_cont
  have hpre_KQ : π ⁻¹' KQ = S := by
    ext x
    simp only [KQ, S, mem_preimage, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hkx⟩
      exact ⟨k, hk, k⁻¹ * x, QuotientGroup.eq.mp hkx, by group⟩
    · rintro ⟨k, hk, z, hz, rfl⟩
      have hz1 : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
      refine ⟨k, hk, ?_⟩
      rw [map_mul, hz1, mul_one]
  have hmH_S : mH S = 0 := by
    refine eq_zero_of_forall_lt_inv_succ fun n ↦ ?_
    have hS_sub : S ⊆ O n := by
      rintro _ ⟨k, hk, z, hz, rfl⟩
      exact hKW n (mul_mem_mul hk (hVW n (mem_iInter.mp hz n)))
    exact (measure_mono hS_sub).trans_lt (hmO n)
  have hlamQ_KQ : lamQ KQ = 0 := by
    rw [Measure.map_apply hπ_cont.measurable hKQc.measurableSet, hpre_KQ, hmH_S]
  have : Fact (μH S < ∞) := ⟨hSc.measure_lt_top⟩
  let νH : Measure H := μH.restrict S
  let ν : Measure (H ⧸ N) := νH.map π
  have hν_KQ : 0 < ν KQ := by
    rw [Measure.map_apply hπ_cont.measurable hKQc.measurableSet, hpre_KQ,
      Measure.restrict_apply hSc.measurableSet, inter_self]
    have hKH_sub_S : KH ⊆ S := fun k hk ↦ ⟨k, hk, 1, N.one_mem, mul_one k⟩
    exact hμH_KH.trans_le (measure_mono hKH_sub_S)
  obtain ⟨B, _, hBm, hνB, hB_int⟩ :=
    exists_borel_subset_notMem_interior_div_of_secondCountable lamQ ν hKQc hν_KQ hlamQ_KQ
  let AH : Set H := π ⁻¹' B
  have hνB_eq : ν B = νH AH := Measure.map_apply hπ_cont.measurable hBm
  have hμH_AH : 0 < μH AH := hνB.trans_le (hνB_eq ▸ Measure.restrict_apply_le S AH)
  refine ⟨AH, hπ_cont.measurable hBm, hμH_AH, fun h1AH ↦ ?_⟩
  have hπ_img_nhds : π '' (AH / AH) ∈ 𝓝 (1 : H ⧸ N) := by
    simpa only [map_one] using hπ_open.image_mem_nhds (mem_interior_iff_mem_nhds.mp h1AH)
  have hπ_img_sub : π '' (AH / AH) ⊆ B / B := by
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [map_div]
    exact div_mem_div hx hy
  exact hB_int (mem_interior_iff_mem_nhds.mpr (mem_of_superset hπ_img_nhds hπ_img_sub))

end Helpers

/-! ### 4. Simmons's Converse Steinhaus Theorem on Arbitrary Locally Compact Groups -/

section MainTheorem

/-- **Simmons's converse Steinhaus theorem**: on an arbitrary locally compact Hausdorff Borel
group `G` equipped with a regular left Haar measure `m`, an inner regular locally finite Borel
measure `μ` satisfies `HasGroupSteinhausProperty μ` if and only if `μ` is absolutely continuous
with respect to `m`. -/
@[to_additive
/-- **Simmons's converse Steinhaus theorem (additive version)**: on an arbitrary locally compact
Hausdorff Borel additive group `G` equipped with a regular left additive Haar measure `m`, an
inner regular locally finite Borel measure `μ` satisfies `HasAddGroupSteinhausProperty μ` if and
only if `μ` is absolutely continuous with respect to `m`. -/]
theorem hasGroupSteinhausProperty_iff_absolutelyContinuous
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ m : Measure G) [IsLocallyFiniteMeasure μ] [μ.InnerRegular]
    [m.IsHaarMeasure] [m.Regular] :
    HasGroupSteinhausProperty μ ↔ μ ≪ m := by
  refine ⟨fun hSP ↦ Measure.AbsolutelyContinuous.mk fun E hEm hmE ↦ ?_,
    hasGroupSteinhausProperty_of_ac_regular⟩
  by_contra hμE_ne
  have hμE : 0 < μ E := pos_iff_ne_zero.mpr hμE_ne
  obtain ⟨K, hKE, hKc, hμK⟩ := hEm.exists_lt_isCompact hμE
  have hmK : m K = 0 := measure_mono_null hKE hmE
  obtain ⟨C₀, hC₀c, hC₀n, hC₀s, _⟩ :=
    exists_compact_symm_nhds_one_subset (univ_mem : univ ∈ 𝓝 (1 : G))
  let U₀ : Set G := C₀ ∪ (K ∪ K⁻¹)
  have hU₀c : IsCompact U₀ := hC₀c.union (hKc.union hKc.inv)
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := mem_of_superset hC₀n subset_union_left
  have h1U₀ : (1 : G) ∈ U₀ := mem_of_mem_nhds hU₀n
  have hU₀s : U₀⁻¹ = U₀ := by
    ext x
    simp only [U₀, Set.mem_inv, mem_union, inv_inv]
    rw [← Set.mem_inv, hC₀s]
    tauto
  have hKU₀ : K ⊆ U₀ := fun x hx ↦ Or.inr (Or.inl hx)
  let H : Subgroup G :=
    { carrier := ⋃ n : ℕ, U₀ ^ (n + 1)
      one_mem' := mem_iUnion.mpr ⟨0, by simpa only [zero_add, pow_one] using h1U₀⟩
      mul_mem' := by
        rintro a b ha hb
        rcases mem_iUnion.mp ha with ⟨m₁, hm₁⟩
        rcases mem_iUnion.mp hb with ⟨m₂, hm₂⟩
        refine mem_iUnion.mpr ⟨m₁ + m₂ + 1, ?_⟩
        have heq : m₁ + m₂ + 1 + 1 = (m₁ + 1) + (m₂ + 1) := by omega
        rw [heq, pow_add]
        exact mul_mem_mul hm₁ hm₂
      inv_mem' := by
        rintro a ha
        rcases mem_iUnion.mp ha with ⟨n, hn⟩
        exact mem_iUnion.mpr ⟨n, pow_inv_subset_of_symm hU₀s (n + 1) (Set.inv_mem_inv.mpr hn)⟩ }
  have hU₀_sub_H : U₀ ⊆ (H : Set G) := fun x hx ↦
    mem_iUnion.mpr ⟨0, by simpa only [zero_add, pow_one] using hx⟩
  have hH_open : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (mem_of_superset hU₀n hU₀_sub_H)
  have hH_closed : IsClosed (H : Set G) := H.isClosed_of_isOpen hH_open
  have : LocallyCompactSpace H := hH_open.locallyCompactSpace
  have h_openEmb : IsOpenEmbedding (Subtype.val : H → G) := hH_open.isOpenEmbedding_subtypeVal
  have h_closedEmb : IsClosedEmbedding (Subtype.val : H → G) :=
    hH_closed.isClosedEmbedding_subtypeVal
  have h_measEmb : MeasurableEmbedding (Subtype.val : H → G) := h_openEmb.measurableEmbedding
  let UH : Set H := Subtype.val ⁻¹' U₀
  have hUHc : IsCompact UH := h_closedEmb.isCompact_preimage hU₀c
  have h1UH : (1 : H) ∈ UH := h1U₀
  have hUH_img : Subtype.val '' UH = U₀ := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hU₀_sub_H hx⟩, hx, rfl⟩⟩
  let L : ℕ → Set H := fun n ↦ UH ^ (n + 1)
  have hLc : ∀ n : ℕ, IsCompact (L n) := by
    intro n
    induction n with
    | zero => simpa only [L, zero_add, pow_one] using hUHc
    | succ n ih => simpa only [L, pow_succ] using ih.mul hUHc
  have hL_mono : Monotone L :=
    monotone_nat_of_le_succ fun n x hx ↦ by
      simpa only [L, pow_succ, mul_one] using mul_mem_mul hx h1UH
  have hUH_pow_img : ∀ k : ℕ, Subtype.val '' (UH ^ k) = U₀ ^ k := by
    intro k
    induction k with
    | zero =>
        ext x
        simp
    | succ k ih =>
        rw [pow_succ, pow_succ, ← ih, ← hUH_img]
        exact image_mul H.subtype
  have hL_iUnion : (⋃ n : ℕ, L n) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases mem_iUnion.mp x.2 with ⟨n, hn⟩
    rw [← hUH_pow_img (n + 1)] at hn
    rcases hn with ⟨y, hy, hyx⟩
    exact ⟨n, Subtype.ext hyx ▸ hy⟩
  let KH : Set H := Subtype.val ⁻¹' K
  have hKHc : IsCompact KH := h_closedEmb.isCompact_preimage hKc
  have hKH_img : Subtype.val '' KH = K := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hU₀_sub_H (hKU₀ hx)⟩, hx, rfl⟩⟩
  let mH : Measure H := m.comap H.subtype
  have : mH.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) m h_openEmb
  have : mH.Regular := Measure.Regular.comap' m h_openEmb
  let μH : Measure H := μ.comap Subtype.val
  have : IsFiniteMeasureOnCompacts μH :=
    IsFiniteMeasureOnCompacts.comap' μ continuous_subtype_val h_measEmb
  have hμH_KH : 0 < μH KH := by rwa [h_measEmb.comap_apply, hKH_img]
  have hmH_KH : mH KH = 0 := by
    change m.comap Subtype.val KH = 0
    rw [h_measEmb.comap_apply, hKH_img, hmK]
  obtain ⟨AH, hAHm, hμH_AH, hAH_int⟩ :=
    exists_measurable_pos_notMem_interior_div_of_exhaustion hLc hL_mono hL_iUnion μH mH
      hKHc hμH_KH hmH_KH
  let A : Set G := Subtype.val '' AH
  have hAm : MeasurableSet A := h_measEmb.measurableSet_image.mpr hAHm
  have hμA_pos : 0 < μ A := by
    rw [← h_measEmb.comap_apply]
    exact hμH_AH
  have h1A : (1 : G) ∈ interior (A / A) := hSP A hAm.nullMeasurableSet hμA_pos
  have hpre_nhds : Subtype.val ⁻¹' (A / A) ∈ 𝓝 (1 : H) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp h1A)
  have hpre_sub : Subtype.val ⁻¹' (A / A) ⊆ AH / AH := by
    rintro z hz
    rcases mem_div.mp hz with ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, huv⟩
    have hz_eq : z = x / y := Subtype.ext huv.symm
    exact hz_eq ▸ div_mem_div hx hy
  exact hAH_int (mem_interior_iff_mem_nhds.mpr (mem_of_superset hpre_nhds hpre_sub))

end MainTheorem

/-! ### 5. Concrete Compact Lie Group Witnesses -/

section Witnesses

private lemma nhdsWithin_compl_zero_neBot_addCircle :
    (𝓝[≠] (0 : AddCircle (1 : ℝ))).NeBot := by
  let x : ℕ → AddCircle (1 : ℝ) := fun n ↦ (((n : ℝ) + 2)⁻¹ : ℝ)
  have hlim_real : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto x atTop (𝓝 (0 : AddCircle (1 : ℝ))) := by
    have hcomp :=
      (QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (1 : ℝ))).tendsto 0
    simpa only [Function.comp_def, AddCircle.coe_zero] using hcomp.comp hlim_real
  have hne : ∀ n : ℕ, x n ≠ 0 := by
    intro n hn
    let r : ℝ := ((n : ℝ) + 2)⁻¹
    change (r : AddCircle (1 : ℝ)) = 0 at hn
    rw [AddCircle.coe_eq_zero_iff] at hn
    rcases hn with ⟨k, hk⟩
    rw [zsmul_one] at hk
    have hpos : (0 : ℝ) < r := inv_pos.mpr (by positivity)
    have hlt1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk ▸ hpos
    have hk1 : k < (1 : ℤ) := by exact_mod_cast hk ▸ hlt1
    omega
  exact (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hne⟩).neBot

/-- Normalized Haar measure `AddCircle.haarAddCircle` on the compact Lie group `AddCircle (1 : ℝ)`
satisfies the additive group Steinhaus property. -/
theorem hasAddGroupSteinhausProperty_haarAddCircle :
    HasAddGroupSteinhausProperty (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  (hasAddGroupSteinhausProperty_iff_absolutelyContinuous
    (AddCircle.haarAddCircle (T := (1 : ℝ)))
    (AddCircle.haarAddCircle (T := (1 : ℝ)))).mpr Measure.AbsolutelyContinuous.rfl

/-- The Dirac measure at `0` on the compact Lie group `AddCircle (1 : ℝ)` fails the additive group
Steinhaus property. -/
theorem not_hasAddGroupSteinhausProperty_dirac_addCircle :
    ¬ HasAddGroupSteinhausProperty (Measure.dirac (0 : AddCircle (1 : ℝ))) := by
  rw [hasAddGroupSteinhausProperty_iff_absolutelyContinuous
    (Measure.dirac (0 : AddCircle (1 : ℝ))) (AddCircle.haarAddCircle (T := (1 : ℝ)))]
  intro hac
  have : (𝓝[≠] (0 : AddCircle (1 : ℝ))).NeBot := nhdsWithin_compl_zero_neBot_addCircle
  have hhaar0 : AddCircle.haarAddCircle (T := (1 : ℝ)) {(0 : AddCircle (1 : ℝ))} = 0 :=
    measure_singleton 0
  have hdirac0 : Measure.dirac (0 : AddCircle (1 : ℝ)) {(0 : AddCircle (1 : ℝ))} = 0 := hac hhaar0
  simp at hdirac0

private lemma nhdsWithin_compl_one_neBot_circle :
    (𝓝[≠] (1 : Circle)).NeBot := by
  let x : ℕ → Circle := fun n ↦ Circle.exp (((n : ℝ) + 1)⁻¹)
  have hlim_real : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto x atTop (𝓝 (1 : Circle)) := by
    have hcomp := (Circle.exp.continuous.tendsto 0).comp hlim_real
    simpa only [Function.comp_def, Circle.exp_zero] using hcomp
  have hne : ∀ n : ℕ, x n ≠ 1 := by
    intro n hn
    let r : ℝ := ((n : ℝ) + 1)⁻¹
    have harg : Complex.exp ((r : ℂ) * Complex.I) = 1 := by
      simpa only [x, r, Circle.coe_exp, Circle.coe_one] using
        congrArg (fun z : Circle ↦ (z : ℂ)) hn
    rw [Complex.exp_eq_one_iff] at harg
    rcases harg with ⟨k, hk⟩
    have hpos : (0 : ℝ) < r := inv_pos.mpr (by positivity)
    have hlt : r < 2 * Real.pi := by
      have h1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith [Real.two_le_pi]
    have hk_eq : r = k * (2 * Real.pi) := by
      have hc : (r : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        simpa [mul_assoc] using hk
      exact Complex.ofReal_inj.mp hc
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) (by positivity)
      linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hk0
      have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) :=
        le_mul_of_one_le_left (by positivity) hk1
      linarith
  exact (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hne⟩).neBot

/-- Left Haar measure `Measure.haar` on the compact multiplicative Lie group `Circle` satisfies the
group Steinhaus property. -/
theorem hasGroupSteinhausProperty_haar_circle :
    HasGroupSteinhausProperty (Measure.haar : Measure Circle) :=
  (hasGroupSteinhausProperty_iff_absolutelyContinuous
    (Measure.haar : Measure Circle) (Measure.haar : Measure Circle)).mpr
    Measure.AbsolutelyContinuous.rfl

/-- The Dirac measure at `1` on the compact multiplicative Lie group `Circle` fails the group
Steinhaus property. -/
theorem not_hasGroupSteinhausProperty_dirac_circle :
    ¬ HasGroupSteinhausProperty (Measure.dirac (1 : Circle)) := by
  rw [hasGroupSteinhausProperty_iff_absolutelyContinuous
    (Measure.dirac (1 : Circle)) (Measure.haar : Measure Circle)]
  intro hac
  have : (𝓝[≠] (1 : Circle)).NeBot := nhdsWithin_compl_one_neBot_circle
  have hhaar1 : (Measure.haar : Measure Circle) {(1 : Circle)} = 0 := measure_singleton 1
  have hdirac1 : Measure.dirac (1 : Circle) {(1 : Circle)} = 0 := hac hhaar1
  simp at hdirac1

/-- The locally compact Hausdorff Borel group `Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)` is
non-abelian. -/
theorem exists_mul_ne_comm_circle_prod_unitaryTwoInt :
    ∃ g h : Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ), g * h ≠ h * g := by
  let rotMat : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  let reflMat : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = j then 0 else 1
  have hrot : rotMat ∈ unitary (Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Unitary.mem_iff]
    constructor <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hrefl : reflMat ∈ unitary (Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Unitary.mem_iff]
    constructor <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [reflMat, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨(1, ⟨rotMat, hrot⟩), (1, ⟨reflMat, hrefl⟩), fun heq ↦ ?_⟩
  have h00 : (rotMat * reflMat) 0 0 = (reflMat * rotMat) 0 0 :=
    congrArg (fun p : Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ) ↦
      (p.2 : Matrix (Fin 2) (Fin 2) ℤ) 0 0) heq
  simp [rotMat, reflMat, Matrix.mul_apply, Fin.sum_univ_two] at h00

private lemma nhdsWithin_compl_one_neBot_circle_prod_unitaryTwoInt :
    (𝓝[≠] (1 : Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ))).NeBot := by
  let f : Circle → Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ) := fun z ↦ (z, 1)
  have hf_cont : Continuous f := continuous_id.prodMk continuous_const
  have hf_map : Tendsto f (𝓝[≠] (1 : Circle))
      (𝓝[≠] (1 : Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (hf_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro hfz
      exact hz (congrArg Prod.fst hfz)
  have : (𝓝[≠] (1 : Circle)).NeBot := nhdsWithin_compl_one_neBot_circle
  exact hf_map.neBot

/-- Left Haar measure `Measure.haar` on the non-abelian locally compact Hausdorff Borel group
`Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)` satisfies the group Steinhaus property. -/
theorem hasGroupSteinhausProperty_haar_circle_prod_unitaryTwoInt :
    HasGroupSteinhausProperty
      (Measure.haar : Measure (Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ))) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := Matrix.of.symm.injective.countable
  exact (hasGroupSteinhausProperty_iff_absolutelyContinuous
    (Measure.haar : Measure (Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)))
    (Measure.haar : Measure (Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)))).mpr
    Measure.AbsolutelyContinuous.rfl

/-- The Dirac measure at `1` on the non-abelian locally compact Hausdorff Borel group
`Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)` fails the group Steinhaus property. -/
theorem not_hasGroupSteinhausProperty_dirac_circle_prod_unitaryTwoInt :
    ¬ HasGroupSteinhausProperty
      (Measure.dirac (1 : Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ))) := by
  let G := Circle × unitary (Matrix (Fin 2) (Fin 2) ℤ)
  have : (Measure.dirac (1 : G)).InnerRegular :=
    ⟨fun s hs r hr ↦ by
      rw [Measure.dirac_apply' 1 hs] at hr
      have h1s : (1 : G) ∈ s := by
        by_contra h1ns
        simp [h1ns] at hr
      refine ⟨{1}, singleton_subset_iff.mpr h1s, isCompact_singleton, ?_⟩
      simpa [h1s, Measure.dirac_apply' 1 (measurableSet_singleton 1)] using hr⟩
  rw [hasGroupSteinhausProperty_iff_absolutelyContinuous
    (Measure.dirac (1 : G)) (Measure.haar : Measure G)]
  intro hac
  have : (𝓝[≠] (1 : G)).NeBot := nhdsWithin_compl_one_neBot_circle_prod_unitaryTwoInt
  have hhaar1 : (Measure.haar : Measure G) {1} = 0 := measure_singleton 1
  have hdirac1 : Measure.dirac (1 : G) {1} = 0 := hac hhaar1
  simp at hdirac1

end Witnesses

end Papers.arxiv_1511_05657
