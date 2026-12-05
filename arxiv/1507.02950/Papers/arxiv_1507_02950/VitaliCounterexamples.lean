module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Papers.arxiv_1507_02950.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Vitali Measure Space and Counterexamples to Theorems 3.1 and 3.4

This module constructs the complete finite Vitali measure space on $[\frac{1}{3}, \frac{1}{2}]$
and the shared correspondence $\Phi$ on $[0, 1]^2 \subseteq \mathbb{R}^2$ used to construct
explicit counterexamples to the unamended statements of Theorems 3.1 and 3.4 in Monica Patriche,
*Random fixed point theorems for lower semicontinuous condensing random operators*
(`arXiv:1507.02950v1`), together with the non-self-map counterexample on $[0, 1] \subseteq
\mathbb{R}$ for Theorem 3.1.

## Main declarations

- `Papers.arxiv_1507_02950.VitaliSpace`, `Papers.arxiv_1507_02950.vitaliMeasure`,
  `Papers.arxiv_1507_02950.unitSquare`, `Papers.arxiv_1507_02950.phiOp`: shared complete
  finite Vitali measure space and lower semicontinuous condensing self-map correspondence on
  $[0, 1]^2$.
- `Papers.arxiv_1507_02950.exists_non_self_lsc_condensing_closedGraph_no_randomFixedPoint`:
  counterexample to Theorem 3.1 when $T(\omega, E) \subseteq E$ is omitted.
- `Papers.arxiv_1507_02950.exists_self_lsc_condensing_closedSections_no_randomFixedPoint`:
  counterexample to Theorem 3.1 showing closed lower sections are insufficient even for self-maps.
- `exists_condensing_conditionAlpha_closedSections_no_randomFixedPoint`
  (in `Papers.arxiv_1507_02950`): counterexample to Theorem 3.4 showing closed values and closed
  lower sections under Condition $\alpha$ do not ensure a random fixed point.

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Theorem 3.1 (`lines 359–367`):
  `exists_non_self_lsc_condensing_closedGraph_no_randomFixedPoint`,
  `exists_self_lsc_condensing_closedSections_no_randomFixedPoint`.
- Theorem 3.4 (`lines 551–559`):
  `exists_condensing_conditionAlpha_closedSections_no_randomFixedPoint`.

## Formalization notes

- **Theorem 3.1 (`lines 359–367`)**: omits the self-map (or inwardness) hypothesis
  $T(\omega, E) \subseteq E$ and replaces $\mathcal{C}$-almost hemicompactness or a closed graph
  by pointwise closed lower sections $(T(\omega, \cdot))^{-1}(y)$.
- **Theorem 3.4 (`lines 551–559`)**: pointwise closed values of $T(\omega, \cdot)$ and
  $(T(\omega, \cdot))^{-1}$ do not yield $\mathcal{C}$-almost hemicompactness even under
  Condition $\alpha$, allowing non-measurable unique fixed points over complete finite measure
  spaces. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Complete finite Vitali measure space -/

section VitaliCounterexampleSpace

/-- The base interval $[\frac{1}{3}, \frac{1}{2}] \subseteq \mathbb{R}$ for the Vitali space. -/
noncomputable abbrev vitaliI : Set ℝ := Icc (1 / 3 : ℝ) (1 / 2)

private def vitaliRel (x y : vitaliI) : Prop :=
  ∃ q : ℚ, (x : ℝ) - (y : ℝ) = (q : ℝ)

private noncomputable def vitaliSetoid : Setoid vitaliI where
  r := vitaliRel
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩
      trans := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩ }

private noncomputable def vitaliSet : Set ℝ :=
  Subtype.val '' range (@Quotient.out vitaliI vitaliSetoid)

private lemma vitaliSet_subset_I : vitaliSet ⊆ vitaliI := by
  rintro x ⟨y, -, rfl⟩
  exact y.2

private lemma vitaliSet_translates_disjoint {q₁ q₂ : ℚ} (hne : q₁ ≠ q₂) :
    Disjoint ({(q₁ : ℝ)} + vitaliSet) ({(q₂ : ℝ)} + vitaliSet) := by
  rw [Set.disjoint_left]
  simp only [singleton_add, image_add_left, mem_preimage]
  rintro x ⟨y₁, ⟨c₁, rfl⟩, hy₁⟩ ⟨y₂, ⟨c₂, rfl⟩, hy₂⟩
  let _ : Setoid vitaliI := vitaliSetoid
  have hrel : vitaliRel (Quotient.out c₁) (Quotient.out c₂) :=
    ⟨q₂ - q₁, by push_cast; linarith⟩
  have hc : c₁ = c₂ := by
    calc c₁ = ⟦Quotient.out c₁⟧ := (Quotient.out_eq c₁).symm
      _ = ⟦Quotient.out c₂⟧ := Quotient.sound hrel
      _ = c₂ := Quotient.out_eq c₂
  subst hc
  have hq_eq : (q₁ : ℝ) = (q₂ : ℝ) := by linarith
  exact hne (Rat.cast_injective hq_eq)

private lemma vitaliI_subset_rat_translates (x : ℝ) (hx : x ∈ vitaliI) :
    ∃ q : {q : ℚ // |(q : ℝ)| ≤ 1 / 6}, x ∈ ({(q.1 : ℝ)} + vitaliSet) := by
  let a : vitaliI := ⟨x, hx⟩
  let c : Quotient vitaliSetoid := @Quotient.mk vitaliI vitaliSetoid a
  let y : vitaliI := @Quotient.out vitaliI vitaliSetoid c
  have hrel : vitaliRel a y :=
    @Quotient.exact vitaliI vitaliSetoid a y (@Quotient.out_eq vitaliI vitaliSetoid c).symm
  obtain ⟨q, hq⟩ := hrel
  have hyI : (y : ℝ) ∈ vitaliI := y.2
  have hq_abs : |(q : ℝ)| ≤ 1 / 6 := by
    rw [abs_le]
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hyI with ⟨hy₁, hy₂⟩
    constructor <;> linarith
  refine ⟨⟨q, hq_abs⟩, ?_⟩
  simp only [singleton_add, image_add_left, mem_preimage]
  refine ⟨y, ⟨c, rfl⟩, ?_⟩
  change (y : ℝ) = -(q : ℝ) + x
  linarith

private lemma not_nullMeasurableSet_vitaliSet : ¬ NullMeasurableSet vitaliSet volume := by
  intro hV
  obtain ⟨B, hBV, hB_meas, hB_ae⟩ := NullMeasurableSet.exists_measurable_subset_ae_eq hV
  let qseq : ℕ → ℚ := fun n ↦ 1 / ((n : ℚ) + 7)
  let u : ℕ → ℝ := fun n ↦ (qseq n : ℝ)
  have hq_inj : Function.Injective qseq := fun m n h ↦ by
    have hm : (0 : ℚ) < (m : ℚ) + 7 := by positivity
    have hn : (0 : ℚ) < (n : ℚ) + 7 := by positivity
    have hmn : (m : ℚ) + 7 = (n : ℚ) + 7 := by
      dsimp only [qseq] at h
      field_simp at h
      linarith
    exact Nat.cast_injective (by linarith : (m : ℚ) = n)
  have hu_bdd : Bornology.IsBounded (range u) := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg]
    · change ((1 / ((n : ℚ) + 7) : ℚ) : ℝ) ≤ 1
      push_cast
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · change 0 ≤ ((1 / ((n : ℚ) + 7) : ℚ) : ℝ)
      positivity
  have hB_disj : Pairwise (Function.onFun Disjoint fun n ↦ {u n} + B) := fun m n hmn ↦
    (vitaliSet_translates_disjoint (hq_inj.ne hmn)).mono
      (add_subset_add Subset.rfl hBV) (add_subset_add Subset.rfl hBV)
  have hB_zero : volume B = 0 :=
    Measure.addHaar_eq_zero_of_disjoint_translates volume u hu_bdd hB_disj hB_meas
  have hV_zero : volume vitaliSet = 0 := (measure_congr hB_ae.symm).trans hB_zero
  let Q := {q : ℚ // |(q : ℝ)| ≤ 1 / 6}
  have hI_cov : vitaliI ⊆ ⋃ q : Q, ({(q.1 : ℝ)} + vitaliSet) := fun x hx ↦
    let ⟨q, hq⟩ := vitaliI_subset_rat_translates x hx
    mem_iUnion.mpr ⟨q, hq⟩
  have hI_zero : volume vitaliI = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume vitaliI
      _ ≤ volume (⋃ q : Q, ({(q.1 : ℝ)} + vitaliSet)) := measure_mono hI_cov
      _ ≤ ∑' q : Q, volume ({(q.1 : ℝ)} + vitaliSet) := measure_iUnion_le _
      _ = ∑' _ : Q, (0 : ℝ≥0∞) := tsum_congr fun q ↦ by
          rw [singleton_add, image_add_left, measure_preimage_add, hV_zero]
      _ = 0 := tsum_zero
  have hI_pos : 0 < volume vitaliI := by
    rw [vitaliI, Real.volume_Icc]
    norm_num
  exact hI_pos.ne' hI_zero

/-- The completion of Lebesgue measure restricted to $[\frac{1}{3}, \frac{1}{2}]$, viewed as a
complete measurable space. -/
noncomputable abbrev VitaliSpace : Type :=
  NullMeasurableSpace vitaliI (volume.comap (Subtype.val : vitaliI → ℝ))

private noncomputable def toVitaliI (ω : VitaliSpace) : vitaliI := ω

/-- View an element of `vitaliI` as a point in `VitaliSpace`. -/
noncomputable def vitaliFromI (ω : vitaliI) : VitaliSpace := ω

/-- Real coordinate of a point in `VitaliSpace`. -/
noncomputable def vitaliVal (ω : VitaliSpace) : ℝ := (toVitaliI ω : ℝ)

/-- Evaluating `vitaliVal` on a point coming from `vitaliI` yields its real value. -/
lemma vitaliVal_fromI (ω : vitaliI) : vitaliVal (vitaliFromI ω) = (ω : ℝ) :=
  by rfl

/-- Every point in `VitaliSpace` lies in $[\frac{1}{3}, \frac{1}{2}]$. -/
lemma vitaliVal_mem (ω : VitaliSpace) : vitaliVal ω ∈ vitaliI :=
  (toVitaliI ω).2

/-- Every point in `VitaliSpace` lies in $[0, 1]$. -/
lemma vitaliVal_mem_Icc (ω : VitaliSpace) : vitaliVal ω ∈ Icc (0 : ℝ) 1 := by
  rcases vitaliVal_mem ω with ⟨h₁, h₂⟩
  exact ⟨by linarith, by linarith⟩

/-- Any correspondence on `VitaliSpace` whose preimage of every open set is open in `vitaliI` is
lower (Effros) measurable. -/
lemma isEffrosMeasurable_of_vitaliI_isOpen {β : Type*} [TopologicalSpace β]
    {F : VitaliSpace → Set β}
    (hF : ∀ W : Set β, IsOpen W → IsOpen {ω : vitaliI | (F (vitaliFromI ω) ∩ W).Nonempty}) :
    MeasureTheory.IsEffrosMeasurable F := by
  refine MeasureTheory.isEffrosMeasurable_iff.mpr fun W hW ↦ ?_
  exact (hF W hW).measurableSet.nullMeasurableSet

/-- Completed Lebesgue measure on `VitaliSpace`. -/
noncomputable def vitaliMeasure : Measure VitaliSpace :=
  (volume.comap (Subtype.val : vitaliI → ℝ)).completion

/-- `VitaliSpace` is nonempty. -/
lemma vitaliSpace_nonempty : Nonempty VitaliSpace :=
  ⟨vitaliFromI ⟨1 / 3, ⟨le_rfl, by norm_num⟩⟩⟩

/-- `vitaliMeasure` is a finite measure on `VitaliSpace`. -/
lemma isFiniteMeasure_vitaliMeasure : IsFiniteMeasure vitaliMeasure := by
  refine ⟨?_⟩
  have hem : MeasurableEmbedding (Subtype.val : vitaliI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have huniv : vitaliMeasure (univ : Set VitaliSpace) =
      (volume.comap (Subtype.val : vitaliI → ℝ)) (univ : Set vitaliI) :=
    Measure.completion_apply _ _
  rw [huniv,
    Measure.comap_apply _ Subtype.coe_injective hem.measurableSet_image' _ MeasurableSet.univ,
    image_univ, Subtype.range_coe_subtype]
  change volume vitaliI < ⊤
  rw [vitaliI, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- `vitaliMeasure` is a complete measure on `VitaliSpace`. -/
lemma isComplete_vitaliMeasure : vitaliMeasure.IsComplete :=
  Measure.completion.isComplete _

private lemma not_measurableSet_vitaliPreimage :
    ¬ MeasurableSet ((Subtype.val : vitaliI → ℝ) ⁻¹' vitaliSet : Set VitaliSpace) := by
  intro hS
  let μ₀ : Measure vitaliI := volume.comap (Subtype.val : vitaliI → ℝ)
  have hS' : NullMeasurableSet (Subtype.val ⁻¹' vitaliSet) μ₀ := hS
  obtain ⟨A, hAS, hA_meas, hA_ae⟩ := NullMeasurableSet.exists_measurable_subset_ae_eq hS'
  obtain ⟨B, hSB, hB_meas, hB_ae⟩ := NullMeasurableSet.exists_measurable_superset_ae_eq hS'
  have hAB_ae : B =ᵐ[μ₀] A := hB_ae.trans hA_ae.symm
  have hBA_zero : μ₀ (B \ A) = 0 := (ae_eq_set.mp hAB_ae).1
  have hem : MeasurableEmbedding (Subtype.val : vitaliI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hA_real_meas : MeasurableSet (Subtype.val '' A) := hem.measurableSet_image.mpr hA_meas
  have hBA_vol : volume (Subtype.val '' (B \ A)) = 0 := by
    rw [← Measure.comap_apply Subtype.val Subtype.coe_injective hem.measurableSet_image'
      volume (hB_meas.diff hA_meas)]
    exact hBA_zero
  have h_sdiff_sub : vitaliSet \ (Subtype.val '' A) ⊆ Subtype.val '' (B \ A) := by
    rintro x ⟨hxV, hxA⟩
    have hxI : x ∈ vitaliI := vitaliSet_subset_I hxV
    refine ⟨⟨x, hxI⟩, ⟨hSB hxV, fun hmem ↦ hxA ⟨⟨x, hxI⟩, hmem, rfl⟩⟩, rfl⟩
  have h_diff₁ : volume (vitaliSet \ (Subtype.val '' A)) = 0 :=
    measure_mono_null h_sdiff_sub hBA_vol
  have h_diff₂ : volume ((Subtype.val '' A) \ vitaliSet) = 0 := by
    have hempty : (Subtype.val '' A) \ vitaliSet = ∅ := by
      rw [Set.sdiff_eq_empty]
      rintro _ ⟨x, hxA, rfl⟩
      exact hAS hxA
    rw [hempty, measure_empty]
  have h_ae : vitaliSet =ᵐ[volume] (Subtype.val '' A) := ae_eq_set.mpr ⟨h_diff₁, h_diff₂⟩
  exact not_nullMeasurableSet_vitaliSet ⟨Subtype.val '' A, hA_real_meas, h_ae⟩

private noncomputable def vitaliBit (ω : VitaliSpace) : ℝ :=
  @ite ℝ (vitaliVal ω ∈ vitaliSet) (Classical.propDecidable _) 1 0

private lemma vitaliBit_mem_Icc (ω : VitaliSpace) : vitaliBit ω ∈ Icc (0 : ℝ) 1 := by
  classical
  change @ite ℝ (vitaliVal ω ∈ vitaliSet) (Classical.propDecidable _) 1 0 ∈ Icc (0 : ℝ) 1
  by_cases h : vitaliVal ω ∈ vitaliSet
  · simp only [h, ↓reduceIte]; exact ⟨zero_le_one, le_rfl⟩
  · simp only [h, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩

private lemma not_measurable_vitaliBit : ¬ Measurable vitaliBit := by
  intro hm
  classical
  have heq : (Subtype.val : vitaliI → ℝ) ⁻¹' vitaliSet = vitaliBit ⁻¹' {1} := by
    ext ω
    change vitaliVal ω ∈ vitaliSet ↔ vitaliBit ω = 1
    dsimp only [vitaliBit]
    by_cases h : vitaliVal ω ∈ vitaliSet
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, zero_ne_one]
  exact not_measurableSet_vitaliPreimage (heq ▸ hm (measurableSet_singleton 1))

private lemma isEffrosMeasurable_vitali_patch {β : Type*} [TopologicalSpace β]
    {F : VitaliSpace → Set β} {G : vitaliI → Set β} (a : ℝ)
    (h_agree : ∀ ω : VitaliSpace, vitaliVal ω ≠ a → F ω = G (toVitaliI ω))
    (hG_open : ∀ U : Set β, IsOpen U → IsOpen {ω : vitaliI | (G ω ∩ U).Nonempty}) :
    MeasureTheory.IsEffrosMeasurable F := by
  refine MeasureTheory.isEffrosMeasurable_iff.mpr fun U hU ↦ ?_
  let D : Set VitaliSpace := (Subtype.val : vitaliI → ℝ) ⁻¹' {a}
  have hD_meas : MeasurableSet D :=
    (measurable_subtype_coe (measurableSet_singleton a)).nullMeasurableSet
  let preG : Set VitaliSpace := SetValuedMap.preimage (fun ω : VitaliSpace ↦ G (toVitaliI ω)) U
  have hG_meas : MeasurableSet preG :=
    (hG_open U hU).measurableSet.nullMeasurableSet
  let E : Set VitaliSpace := {ω ∈ D | (F ω ∩ U).Nonempty}
  have hE_meas : MeasurableSet E := by
    by_cases hE_ne : E.Nonempty
    · obtain ⟨ω₀, hω₀D, hω₀F⟩ := hE_ne
      have hED : E = D := by
        ext ω
        refine ⟨fun h ↦ h.1, fun hωD ↦ ⟨hωD, ?_⟩⟩
        have hωeq : toVitaliI ω = toVitaliI ω₀ := Subtype.ext (hωD.symm ▸ hω₀D.symm ▸ rfl)
        have hωeq' : ω = ω₀ := hωeq
        exact hωeq' ▸ hω₀F
      rw [hED]
      exact hD_meas
    · rw [not_nonempty_iff_eq_empty] at hE_ne
      rw [hE_ne]
      exact MeasurableSet.empty
  have heq : SetValuedMap.preimage F U = (preG \ D) ∪ E := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, mem_union, Set.mem_sdiff, preG, E]
    by_cases hωa : vitaliVal ω = a
    · have hD : ω ∈ D := hωa
      simp [hD]
    · have hD : ω ∉ D := hωa
      simp [hD, h_agree ω hωa]
  rw [heq]
  exact (hG_meas.diff hD_meas).union hE_meas

end VitaliCounterexampleSpace

/-! ### Shared counterexample correspondence on `[0, 1]^2` -/

section SharedSquareOperator

/-- Ambient Euclidean plane $\mathbb{R}^2$. -/
abbrev R2 : Type := ℝ × ℝ

/-- The closed unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
abbrev unitSquare : Set R2 := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- `unitSquare` is nonempty. -/
lemma unitSquare_nonempty : unitSquare.Nonempty :=
  ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

/-- `unitSquare` is closed in $\mathbb{R}^2$. -/
lemma unitSquare_isClosed : IsClosed unitSquare :=
  isClosed_Icc.prod isClosed_Icc

/-- `unitSquare` is compact in $\mathbb{R}^2$. -/
lemma unitSquare_isCompact : IsCompact unitSquare :=
  isCompact_Icc.prod isCompact_Icc

/-- `unitSquare` is convex in $\mathbb{R}^2$. -/
lemma unitSquare_convex : Convex ℝ unitSquare :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

/-- The Vitali counterexample correspondence $\Phi(\omega, x)$ on $[0, 1]^2$. -/
noncomputable def phiOp (ω : VitaliSpace) (x : unitSquare) : Set R2 :=
  if x.1.1 = vitaliVal ω then {(vitaliVal ω, vitaliBit ω)}
  else {(x.1.1 + vitaliVal ω) / 2} ×ˢ Icc (0 : ℝ) 1

/-- Off the diagonal slice $x_1 = \omega$, `phiOp ω x` is the vertical segment
$\{\frac{x_1 + \omega}{2}\} \times [0, 1]$. -/
lemma phiOp_eq_of_ne {ω : VitaliSpace} {x : unitSquare} (hx : x.1.1 ≠ vitaliVal ω) :
    phiOp ω x = {(x.1.1 + vitaliVal ω) / 2} ×ˢ Icc (0 : ℝ) 1 := by
  dsimp only [phiOp]
  simp [hx]

/-- `phiOp` maps `unitSquare` into itself. -/
lemma phiOp_subset (ω : VitaliSpace) (x : unitSquare) : phiOp ω x ⊆ unitSquare := by
  dsimp only [phiOp]
  split_ifs
  · rintro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨vitaliVal_mem_Icc ω, vitaliBit_mem_Icc ω⟩
  · rintro y ⟨hy₁, hy₂⟩
    rw [mem_singleton_iff] at hy₁
    rcases x.2.1 with ⟨hx₁, hx₂⟩
    rcases vitaliVal_mem_Icc ω with ⟨hω₁, hω₂⟩
    exact ⟨⟨by linarith, by linarith⟩, hy₂⟩

/-- `phiOp ω` has nonempty values. -/
lemma phiOp_nonempty (ω : VitaliSpace) : HasNonemptyValues (phiOp ω) :=
  hasNonemptyValues_iff.mpr fun x ↦ by
    dsimp only [phiOp]
    split_ifs
    · exact singleton_nonempty _
    · exact ⟨((x.1.1 + vitaliVal ω) / 2, 0), ⟨rfl, le_rfl, zero_le_one⟩⟩

/-- `phiOp ω` has closed values. -/
lemma phiOp_closed (ω : VitaliSpace) : HasClosedValues (phiOp ω) :=
  hasClosedValues_iff.mpr fun x ↦ by
    dsimp only [phiOp]
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_singleton.prod isClosed_Icc

/-- `phiOp ω` has convex values. -/
lemma phiOp_convex (ω : VitaliSpace) : HasConvexValues (phiOp ω) :=
  hasConvexValues_iff.mpr fun x ↦ by
    dsimp only [phiOp]
    split_ifs
    · exact convex_singleton _
    · exact (convex_singleton _).prod (convex_Icc (0 : ℝ) 1)

/-- `phiOp ω` is lower hemicontinuous for every $\omega$. -/
lemma phiOp_lsc (ω : VitaliSpace) : LowerHemicontinuous (phiOp ω) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro V hV
  rw [Metric.isOpen_iff]
  rintro x ⟨y, hyT, hyV⟩
  by_cases hxω : x.1.1 = vitaliVal ω
  · simp only [phiOp, hxω, ↓reduceIte, mem_singleton_iff] at hyT
    subst hyT
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (vitaliVal ω, vitaliBit ω) hyV
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hzω : |z.1.1 - vitaliVal ω| < δ := by
      have h1 : dist z.1.1 x.1.1 ≤ dist z x := le_max_left _ _
      rw [hxω, Real.dist_eq] at h1
      exact h1.trans_lt (Metric.mem_ball.mp hz)
    by_cases hz_eq : z.1.1 = vitaliVal ω
    · exact ⟨(vitaliVal ω, vitaliBit ω), by simp only [phiOp, hz_eq, ↓reduceIte, mem_singleton_iff],
        hyV⟩
    · refine ⟨((z.1.1 + vitaliVal ω) / 2, vitaliBit ω), ?_, hball (Metric.mem_ball.mpr ?_)⟩
      · simp only [phiOp, hz_eq, ↓reduceIte]
        exact ⟨rfl, vitaliBit_mem_Icc ω⟩
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        have hhalf : |(z.1.1 + vitaliVal ω) / 2 - vitaliVal ω| < δ := by
          have heq :
              (z.1.1 + vitaliVal ω) / 2 - vitaliVal ω = (z.1.1 - vitaliVal ω) / 2 := by ring
          rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact max_lt hhalf hδ
  · simp only [phiOp, hxω, ↓reduceIte] at hyT
    rcases hyT with ⟨hy₁, hy₂⟩
    rw [mem_singleton_iff] at hy₁
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV y hyV
    have hgap : 0 < |x.1.1 - vitaliVal ω| := abs_pos.mpr (sub_ne_zero.mpr hxω)
    refine ⟨min δ |x.1.1 - vitaliVal ω|, lt_min hδ hgap, fun z hz ↦ ?_⟩
    have hzx : |z.1.1 - x.1.1| < min δ |x.1.1 - vitaliVal ω| := by
      have h1 : dist z.1.1 x.1.1 ≤ dist z x := le_max_left _ _
      rw [Real.dist_eq] at h1
      exact h1.trans_lt (Metric.mem_ball.mp hz)
    have hzω : z.1.1 ≠ vitaliVal ω := fun heq ↦ by
      rw [heq, abs_sub_comm] at hzx
      exact absurd (hzx.trans_le (min_le_right _ _)) (lt_irrefl _)
    refine ⟨((z.1.1 + vitaliVal ω) / 2, y.2), ?_, hball (Metric.mem_ball.mpr ?_)⟩
    · simp only [phiOp, hzω, ↓reduceIte]
      exact ⟨rfl, hy₂⟩
    · rw [Prod.dist_eq, hy₁, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hhalf : |(z.1.1 + vitaliVal ω) / 2 - (x.1.1 + vitaliVal ω) / 2| < δ := by
        have heq :
            (z.1.1 + vitaliVal ω) / 2 - (x.1.1 + vitaliVal ω) / 2 = (z.1.1 - x.1.1) / 2 := by
          ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlt : |z.1.1 - x.1.1| < δ := hzx.trans_le (min_le_left _ _)
        linarith
      exact max_lt hhalf hδ

/-- `phiOp ω` is a condensing correspondence. -/
lemma phiOp_condensing (ω : VitaliSpace) : IsCondensingCorrespondence (phiOp ω) :=
  isCondensingCorrespondence_iff.mpr fun C hpos ↦ by
    have htb : TotallyBounded (((↑) : unitSquare → R2) '' C) :=
      unitSquare_isCompact.totallyBounded.subset (Subtype.coe_image_subset unitSquare C)
    exact False.elim (hpos.ne' (Metric.eKuratowskiMeasure_eq_zero_iff.mpr htb))

/-- `phiOp ω` has closed lower sections `SetValuedMap.inv (phiOp ω) y`. -/
lemma phiOp_closedLowerSections (ω : VitaliSpace) :
    HasClosedValues (SetValuedMap.inv (phiOp ω)) :=
  hasClosedValues_iff.mpr fun y ↦ by
    by_cases hyω : y.1 = vitaliVal ω
    · by_cases hyb : y.2 = vitaliBit ω
      · have heq : SetValuedMap.inv (phiOp ω) y = {x : unitSquare | x.1.1 = vitaliVal ω} := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_ofPred_eq]
          dsimp only [phiOp]
          split_ifs with hxω
          · rw [mem_singleton_iff]
            exact iff_of_true (Prod.ext hyω hyb) hxω
          · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h hxω⟩
            have h1 : (x.1.1 + vitaliVal ω) / 2 = vitaliVal ω := h.1.symm.trans hyω
            exact hxω (by linarith)
        rw [heq]
        exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
      · have heq : SetValuedMap.inv (phiOp ω) y = ∅ := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_empty_iff_false, iff_false]
          dsimp only [phiOp]
          split_ifs with hxω
          · rw [mem_singleton_iff]
            exact fun h ↦ hyb (congrArg Prod.snd h)
          · exact fun h ↦ hxω (by have := h.1.symm.trans hyω; linarith)
        rw [heq]
        exact isClosed_empty
    · by_cases hy2 : y.2 ∈ Icc (0 : ℝ) 1
      · have heq : SetValuedMap.inv (phiOp ω) y =
            {x : unitSquare | x.1.1 = 2 * y.1 - vitaliVal ω} := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_ofPred_eq]
          dsimp only [phiOp]
          split_ifs with hxω
          · rw [mem_singleton_iff]
            exact ⟨fun h ↦ absurd (congrArg Prod.fst h) hyω, fun h ↦ absurd (by linarith) hyω⟩
          · simp only [mem_prod, mem_singleton_iff]
            refine ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, hy2⟩⟩
        rw [heq]
        exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
      · have heq : SetValuedMap.inv (phiOp ω) y = ∅ := by
          ext x
          simp only [SetValuedMap.mem_inv_iff, mem_empty_iff_false, iff_false]
          dsimp only [phiOp]
          split_ifs
          · rw [mem_singleton_iff]
            exact fun h ↦ hyω (congrArg Prod.fst h)
          · exact fun h ↦ hy2 h.2
        rw [heq]
        exact isClosed_empty

/-- `phiOp` is an Effros measurable random operator on `VitaliSpace`. -/
lemma phiOp_isRandomOperator : IsRandomOperator phiOp :=
  isRandomOperator_iff.mpr fun x ↦ by
    refine isEffrosMeasurable_vitali_patch x.1.1 (G := fun ω : vitaliI ↦
        {(x.1.1 + (ω : ℝ)) / 2} ×ˢ Icc (0 : ℝ) 1) (fun ω hω ↦ ?_) (fun U hU ↦ ?_)
    · have hne : x.1.1 ≠ vitaliVal ω := hω.symm
      simp only [phiOp, hne, ↓reduceIte]
      rfl
    · rw [Metric.isOpen_iff]
      rintro ω ⟨y, ⟨hy₁, hy₂⟩, hyU⟩
      rw [mem_singleton_iff] at hy₁
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hyU
      refine ⟨δ, hδ, fun ω' hω' ↦ ⟨((x.1.1 + (ω' : ℝ)) / 2, y.2), ⟨rfl, hy₂⟩,
        hball (Metric.mem_ball.mpr ?_)⟩⟩
      rw [Prod.dist_eq, hy₁, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hlt : |((ω' : ℝ) - (ω : ℝ)) / 2| < δ := by
        have h1 : |(ω' : ℝ) - (ω : ℝ)| < δ := Metric.mem_ball.mp hω'
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have heq : (x.1.1 + (ω' : ℝ)) / 2 - (x.1.1 + (ω : ℝ)) / 2 = ((ω' : ℝ) - (ω : ℝ)) / 2 := by
        ring
      exact max_lt (heq ▸ hlt) hδ

private lemma phiOp_conditionAlpha (ω : VitaliSpace) : SatisfiesConditionAlpha (phiOp ω) :=
  satisfiesConditionAlpha_iff.mpr fun x₀ hx₀ ε hε ↦ by
    have hU_open : IsOpen {x : unitSquare | (phiOp ω x ∩ Metric.ball (x₀ : R2) ε).Nonempty} :=
      (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (phiOp_lsc ω)) _ Metric.isOpen_ball
    refine ⟨_, hU_open, ⟨(x₀ : R2), hx₀, Metric.mem_ball_self hε⟩, fun x hx ↦ ?_⟩
    obtain ⟨y, hyT, hyB⟩ := hx
    exact Metric.mem_thickening_iff.mpr
      ⟨y, hyT, by simpa only [dist_comm] using Metric.mem_ball.mp hyB⟩

private lemma phiOp_fixedPoint_iff (ω : VitaliSpace) (x : unitSquare) :
    (x : R2) ∈ phiOp ω x ↔ (x : R2) = (vitaliVal ω, vitaliBit ω) := by
  by_cases hxω : x.1.1 = vitaliVal ω
  · simp only [phiOp, hxω, ↓reduceIte, mem_singleton_iff]
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩
    · simp only [phiOp, hxω, ↓reduceIte, mem_prod, mem_singleton_iff] at h
      exact hxω (by linarith [h.1])
    · exact hxω (congrArg Prod.fst h)

private lemma phiOp_fix_nonempty (ω : VitaliSpace) : (fixedPointSet (phiOp ω)).Nonempty :=
  let p : unitSquare := ⟨(vitaliVal ω, vitaliBit ω), ⟨vitaliVal_mem_Icc ω, vitaliBit_mem_Icc ω⟩⟩
  ⟨p, mem_fixedPointSet_iff.mpr ((phiOp_fixedPoint_iff ω p).mpr rfl)⟩

/-- `phiOp` admits no measurable selector into its fixed-point set. -/
lemma phiOp_no_randomFixedPoint :
    ¬ ∃ ξ : VitaliSpace → unitSquare, IsRandomFixedPoint unitSquare phiOp ξ := by
  rintro ⟨ξ, hξ⟩
  obtain ⟨hξ_meas, hξ_fix⟩ := isRandomFixedPoint_iff.mp hξ
  have hbit : (fun ω : VitaliSpace ↦ (ξ ω).1.2) = vitaliBit := by
    ext ω
    have hEq := (phiOp_fixedPoint_iff ω (ξ ω)).mp (hξ_fix ω)
    exact congrArg Prod.snd hEq
  have hmeas_bit : Measurable vitaliBit := by
    rw [← hbit]
    exact continuous_snd.measurable.comp (measurable_subtype_coe.comp hξ_meas)
  exact not_measurable_vitaliBit hmeas_bit

end SharedSquareOperator

/-! ### Theorem 3.1 counterexamples -/

section Theorem31Counterexamples

/-- **Non-self-map counterexample for lower semicontinuous condensing operators**: omitting
$T(\omega, E) \subseteq E$ allows lower semicontinuous condensing random operators on
$[0, 1] \subseteq \mathbb{R}$ with closed graph (and hence closed values and closed lower
sections) that admit no random fixed point. -/
theorem exists_non_self_lsc_condensing_closedGraph_no_randomFixedPoint :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (X : Type)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (E : Set X) (T : Ω → E → Set X),
      Nonempty Ω ∧ E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧ SeparableSpace E ∧
        IsRandomOperator T ∧ IsLowerSemicontinuousRandomOperator T ∧
        IsCondensingRandomOperator T ∧ (∀ ω, HasNonemptyValues (T ω)) ∧
        (∀ ω, HasClosedValues (T ω)) ∧ (∀ ω, HasConvexValues (T ω)) ∧
        (∀ ω, HasClosedValues (SetValuedMap.inv (T ω))) ∧
        (∀ ω, IsClosed (SetValuedMap.graph (T ω))) ∧
        ¬ ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  let Ω := PUnit
  let X := ℝ
  let E : Set ℝ := Icc 0 1
  let T : Ω → E → Set ℝ := fun _ _ ↦ {(2 : ℝ)}
  have hE_comp : IsCompact E := isCompact_Icc
  refine ⟨Ω, inferInstance, X, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, E, T, ⟨PUnit.unit⟩, ⟨0, ⟨le_rfl, zero_le_one⟩⟩, isClosed_Icc,
    convex_Icc 0 1, inferInstance,
    isRandomOperator_iff.mpr fun _ ↦ MeasureTheory.isEffrosMeasurable_const {(2 : ℝ)},
    isLowerSemicontinuousRandomOperator_iff.mpr fun _ ↦ continuous_const.lowerHemicontinuous,
    isCondensingRandomOperator_iff.mpr fun _ ↦ isCondensingCorrespondence_iff.mpr fun C hpos ↦
      False.elim (hpos.ne' (Metric.eKuratowskiMeasure_eq_zero_iff.mpr
        (hE_comp.totallyBounded.subset (Subtype.coe_image_subset E C)))),
    fun _ ↦ hasNonemptyValues_iff.mpr fun _ ↦ singleton_nonempty 2,
    fun _ ↦ hasClosedValues_iff.mpr fun _ ↦ isClosed_singleton,
    fun _ ↦ hasConvexValues_iff.mpr fun _ ↦ convex_singleton 2,
    fun _ ↦ hasClosedValues_iff.mpr fun y ↦ ?_, fun _ ↦ ?_, ?_⟩
  · by_cases hy : y = 2
    · subst hy
      have heq : SetValuedMap.inv (T PUnit.unit) 2 = univ := by ext x; simp [T]
      rw [heq]
      exact isClosed_univ
    · have heq : SetValuedMap.inv (T PUnit.unit) y = ∅ := by
        ext x
        simp only [SetValuedMap.mem_inv_iff, mem_empty_iff_false, iff_false]
        intro h
        exact hy (mem_singleton_iff.mp h)
      rw [heq]
      exact isClosed_empty
  · have heq : SetValuedMap.graph (T PUnit.unit) = univ ×ˢ {(2 : ℝ)} := by
      ext ⟨x, y⟩
      simp [T]
    rw [heq]
    exact isClosed_univ.prod isClosed_singleton
  · rintro ⟨ξ, hξ⟩
    obtain ⟨_, hξ_fix⟩ := isRandomFixedPoint_iff.mp hξ
    have h2 : (ξ PUnit.unit : ℝ) = 2 := mem_singleton_iff.mp (hξ_fix PUnit.unit)
    have hle : (ξ PUnit.unit : ℝ) ≤ 1 := (ξ PUnit.unit).2.2
    linarith

/-- **Closed-lower-sections counterexample for self-maps**: even for self-maps
$T : \Omega \times E \to 2^E$ on a complete finite measure space $(\Omega, \mu)$ and $E =
[0, 1]^2 \subseteq \mathbb{R}^2$, pointwise closedness of lower sections $(T(\omega, \cdot))^{-1}$
does not ensure the existence of a random fixed point. -/
theorem exists_self_lsc_condensing_closedSections_no_randomFixedPoint :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsFiniteMeasure μ) (_ : μ.IsComplete) (X : Type)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (E : Set X) (T : Ω → E → Set X),
      Nonempty Ω ∧ E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧ SeparableSpace E ∧
        (∀ ω x, T ω x ⊆ E) ∧
        IsRandomOperator T ∧ IsLowerSemicontinuousRandomOperator T ∧
        IsCondensingRandomOperator T ∧ (∀ ω, HasNonemptyValues (T ω)) ∧
        (∀ ω, HasClosedValues (T ω)) ∧ (∀ ω, HasConvexValues (T ω)) ∧
        (∀ ω, HasClosedValues (SetValuedMap.inv (T ω))) ∧
        ¬ ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  exact ⟨VitaliSpace, inferInstance, vitaliMeasure, isFiniteMeasure_vitaliMeasure,
    isComplete_vitaliMeasure, R2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, unitSquare, phiOp, vitaliSpace_nonempty, unitSquare_nonempty,
    unitSquare_isClosed, unitSquare_convex, inferInstance, phiOp_subset, phiOp_isRandomOperator,
    isLowerSemicontinuousRandomOperator_iff.mpr phiOp_lsc,
    isCondensingRandomOperator_iff.mpr phiOp_condensing, phiOp_nonempty, phiOp_closed,
    phiOp_convex, phiOp_closedLowerSections, phiOp_no_randomFixedPoint⟩

end Theorem31Counterexamples

/-! ### Theorem 3.4 counterexample -/

section Theorem34Counterexample

/-- **Closed-sections Condition $\alpha$ counterexample**: there exist a complete finite measure
space $(\Omega, \mu)$, a nonempty closed separable subset $E = [0, 1]^2 \subseteq \mathbb{R}^2$,
and a condensing random operator $T : \Omega \times E \to 2^{\mathbb{R}^2}$ satisfying
Condition $\alpha$ with nonempty closed values, closed lower sections
$(T(\omega, \cdot))^{-1}(y)$, and nonempty fixed-point sets $F(\omega)$, yet $T$ admits no random
fixed point. -/
theorem exists_condensing_conditionAlpha_closedSections_no_randomFixedPoint :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsFiniteMeasure μ) (_ : μ.IsComplete) (X : Type)
      (_ : MetricSpace X) (_ : CompleteSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (E : Set X) (T : Ω → E → Set X),
      Nonempty Ω ∧ E.Nonempty ∧ IsClosed E ∧ SeparableSpace E ∧
        IsRandomOperator T ∧ IsCondensingRandomOperator T ∧
        SatisfiesConditionAlphaRandomOperator T ∧
        (∀ ω, HasNonemptyValues (T ω)) ∧ (∀ ω, HasClosedValues (T ω)) ∧
        (∀ ω, HasClosedValues (SetValuedMap.inv (T ω))) ∧
        (∀ ω, (fixedPointSet (T ω)).Nonempty) ∧
        ¬ ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  exact ⟨VitaliSpace, inferInstance, vitaliMeasure, isFiniteMeasure_vitaliMeasure,
    isComplete_vitaliMeasure, R2, inferInstance, inferInstance, inferInstance, inferInstance,
    unitSquare, phiOp, vitaliSpace_nonempty, unitSquare_nonempty, unitSquare_isClosed,
    inferInstance, phiOp_isRandomOperator, isCondensingRandomOperator_iff.mpr phiOp_condensing,
    satisfiesConditionAlphaRandomOperator_iff.mpr phiOp_conditionAlpha, phiOp_nonempty,
    phiOp_closed, phiOp_closedLowerSections, phiOp_fix_nonempty, phiOp_no_randomFixedPoint⟩

end Theorem34Counterexample

end Papers.arxiv_1507_02950
