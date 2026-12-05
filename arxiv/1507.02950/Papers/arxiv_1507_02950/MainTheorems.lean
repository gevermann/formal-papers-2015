module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1507_02950.SelectionLemmas
public import Papers.arxiv_1507_02950.SeparationLemmas

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Section 3 Main Random Fixed Point Theorems

This module formalizes the main random fixed point theorems of Section 3 of Monica Patriche,
*Random fixed point theorems for lower semicontinuous condensing random operators*
(`arXiv:1507.02950v1`), providing sharp repaired statements for Theorems 3.1, 3.2, and 3.4 and
the direct formalization of Theorem 3.3. (Explicit counterexamples to the unamended formulations
are proved in `Papers.arxiv_1507_02950.VitaliCounterexamples` and
`Papers.arxiv_1507_02950.Counterexamples`, and infinite-dimensional joint non-vacuity checks on
$\ell^2(\mathbb{N}, \mathbb{R})$ appear in `Papers.arxiv_1507_02950.NonVacuity`.)

## Main declarations

- **Theorem 3.1 (repaired random fixed point theorems)**:
  - `randomFixedPoint_of_lowerSemicontinuous_condensing_isAlmostHemicompact`
    (in `Papers.arxiv_1507_02950`): repaired Theorem 3.1 for self-maps under
    $\mathcal{C}$-almost hemicompactness.
  - `Papers.arxiv_1507_02950.randomFixedPoint_of_lowerSemicontinuous_condensing_closedGraph`:
    repaired Theorem 3.1 for self-maps with pointwise closed graphs.
- **Theorem 3.2 (repaired lower-section theorems)**:
  - `Papers.arxiv_1507_02950.randomFixedPoint_of_lowerSection_isAlmostHemicompact`:
    repaired Theorem 3.2 under $\mathcal{C}$-almost hemicompactness of the restricted inverse
    $U(\omega, \cdot)|_E$.
  - `Papers.arxiv_1507_02950.randomFixedPoint_of_lowerSection_closedGraph`:
    repaired Theorem 3.2 when $T(\omega, \cdot)$ has closed graph.
- **Theorem 3.3 (random fixed point under $\mathcal{C}$-almost hemicompactness and Condition (*))**:
  - `Papers.arxiv_1507_02950.randomFixedPoint_of_isAlmostHemicompact_conditionStar`.
- **Theorem 3.4 (repaired Condition $\alpha$ theorems)**:
  - `randomFixedPoint_of_condensing_conditionAlpha_hasLocalDiagSeparation`
    (in `Papers.arxiv_1507_02950`): repaired Theorem 3.4 under local diagonal separation.
  - `Papers.arxiv_1507_02950.randomFixedPoint_of_condensing_conditionAlpha_closedGraph`:
    repaired Theorem 3.4 under pointwise closed graphs.

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Theorem 3.1 (`lines 359–367`):
  - Repaired: `randomFixedPoint_of_lowerSemicontinuous_condensing_isAlmostHemicompact`,
    `randomFixedPoint_of_lowerSemicontinuous_condensing_closedGraph`.
- Theorem 3.2 (`lines 398–409`):
  - Repaired: `randomFixedPoint_of_lowerSection_isAlmostHemicompact`,
    `randomFixedPoint_of_lowerSection_closedGraph`.
- Theorem 3.3 (`lines 487–496`):
  `randomFixedPoint_of_isAlmostHemicompact_conditionStar`.
- Theorem 3.4 (`lines 551–559`):
  - Repaired: `randomFixedPoint_of_condensing_conditionAlpha_hasLocalDiagSeparation`,
    `randomFixedPoint_of_condensing_conditionAlpha_closedGraph`.

## Formalization notes

- **Theorem 3.1 (`lines 359–367`)**: omits the self-map (or inwardness) hypothesis
  $T(\omega, E) \subseteq E$ required by the proof's applications of Lemma 3.6 and Schauder's
  fixed point theorem, and assumes only closed lower sections $(T(\omega, \cdot))^{-1}(y)$ rather
  than $\mathcal{C}$-almost hemicompactness or a closed graph $\mathrm{Gr}(T(\omega, \cdot))$.
- **Theorem 3.2 (`lines 398–409`)**: closed values of $T(\omega, \cdot)$ ensure only closed
  lower sections of $U(\omega, \cdot) = (T(\omega, \cdot))^{-1}$ rather than a closed graph or
  $\mathcal{C}$-almost hemicompactness of $U(\omega, \cdot)|_E$.
- **Theorem 3.4 (`lines 551–559`)**: inherits the closed-sections vs. closed-graph gap of
  Lemma 3.4 under Condition $\alpha$. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Theorem 3.1: Repaired random fixed point theorems -/

section Theorem31

/-- **Lower semicontinuous condensing random fixed point ($\mathcal{C}$-almost hemicompact
form)**: let $E$ be a nonempty closed convex separable subset of a real Banach space $X$, and let
$T : \Omega \to E \to \mathcal{P}(X)$ be a lower semicontinuous, condensing, $\mathcal{C}$-almost
hemicompact random operator with nonempty closed convex values satisfying $T(\omega, x) \subseteq E$
for all $\omega \in \Omega$ and $x \in E$. Then $T$ admits a random fixed point
$\xi : \Omega \to E$. -/
theorem randomFixedPoint_of_lowerSemicontinuous_condensing_isAlmostHemicompact
    {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] {E : Set X}
    (hE_ne : E.Nonempty) (hE_cl : IsClosed E) (hE_conv : Convex ℝ E) (hE_sep : SeparableSpace E)
    {𝒞 : Set (Set E)} {T : Ω → E → Set X}
    (hT_self : ∀ ω (x : E), T ω x ⊆ E)
    (hT_rand : IsRandomOperator T)
    (hT_lsc : IsLowerSemicontinuousRandomOperator T)
    (hT_cond : IsCondensingRandomOperator T)
    (hT_ne : ∀ ω, HasNonemptyValues (T ω))
    (hT_cl : ∀ ω, HasClosedValues (T ω))
    (hT_conv : ∀ ω, HasConvexValues (T ω))
    (hT_almost : IsAlmostHemicompactRandomOperator 𝒞 T) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  have hT_fix : ∀ ω : Ω, ∃ x : E, (x : X) ∈ closure (T ω x) := fun ω ↦ by
    obtain ⟨K, hK_ne, hK_comp, hK_conv, hK_sub, hK_inv⟩ :=
      exists_compact_convex_invariant_of_condensing hE_ne hE_cl hE_conv (hT_self ω)
        (isCondensingRandomOperator_iff.mp hT_cond ω)
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    let S : K → Set X := fun x ↦ T ω ⟨x.1, hK_sub x.2⟩
    have hS_lsc : LowerHemicontinuous S := by
      rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
      intro V hV
      have hsub : {x : K | (S x ∩ V).Nonempty} =
          (fun x : K ↦ (⟨x.1, hK_sub x.2⟩ : E)) ⁻¹' {y : E | (T ω y ∩ V).Nonempty} := rfl
      rw [hsub]
      exact ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
        (isLowerSemicontinuousRandomOperator_iff.mp hT_lsc ω)) V hV).preimage
        (continuous_subtype_val.subtype_mk _)
    obtain ⟨f, hf_cont, hf_mem⟩ :=
      exists_continuous_selection_of_t2_paracompact hS_lsc
        (hasNonemptyValues_iff.mpr fun x ↦ hasNonemptyValues_iff.mp (hT_ne ω) ⟨x.1, hK_sub x.2⟩)
        (hasConvexValues_iff.mpr fun x ↦ hasConvexValues_iff.mp (hT_conv ω) ⟨x.1, hK_sub x.2⟩)
        (hasClosedValues_iff.mpr fun x ↦ hasClosedValues_iff.mp (hT_cl ω) ⟨x.1, hK_sub x.2⟩)
    have hf_K : ∀ x : K, f x ∈ K := fun x ↦ hK_inv ⟨x.1, hK_sub x.2⟩ x.2 (hf_mem x)
    let g : C(K, K) := ⟨fun x ↦ ⟨f x, hf_K x⟩, hf_cont.subtype_mk _⟩
    obtain ⟨x₀, hx₀⟩ := TauCeti.schauderFixedPoint_compactConvex hK_comp hK_conv hK_ne g
    have hx₀_eq : f x₀ = x₀.1 := congrArg Subtype.val hx₀
    have hmem : (x₀.1 : X) ∈ T ω ⟨x₀.1, hK_sub x₀.2⟩ := by
      have hfx := hf_mem x₀
      rwa [hx₀_eq] at hfx
    exact ⟨⟨x₀.1, hK_sub x₀.2⟩, subset_closure hmem⟩
  obtain ⟨ξ, hξ⟩ :=
    IsRandomOperator.exists_randomFixedPoint_closure hE_cl.isComplete hE_sep hT_rand hT_ne
      hT_lsc hT_almost hT_fix
  obtain ⟨hξ_meas, hξ_fix⟩ := isRandomFixedPoint_iff.mp hξ
  refine ⟨ξ, isRandomFixedPoint_iff.mpr ⟨hξ_meas, fun ω ↦ ?_⟩⟩
  have hmem : (ξ ω : X) ∈ closure (T ω (ξ ω)) := hξ_fix ω
  rwa [(hasClosedValues_iff.mp (hT_cl ω) (ξ ω)).closure_eq] at hmem

/-- **Lower semicontinuous condensing random fixed point (closed-graph form)**: let $E$ be a
nonempty closed convex separable subset of a real Banach space $X$, and let
$T : \Omega \to E \to \mathcal{P}(X)$ be a lower semicontinuous condensing random operator with
nonempty convex values, pointwise closed graph $\mathrm{Gr}(T(\omega, \cdot)) \subseteq E \times X$,
and $T(\omega, x) \subseteq E$ for all $\omega \in \Omega$ and $x \in E$. Then $T$ admits a
random fixed point. -/
theorem randomFixedPoint_of_lowerSemicontinuous_condensing_closedGraph
    {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] {E : Set X}
    (hE_ne : E.Nonempty) (hE_cl : IsClosed E) (hE_conv : Convex ℝ E) (hE_sep : SeparableSpace E)
    {T : Ω → E → Set X}
    (hT_self : ∀ ω (x : E), T ω x ⊆ E)
    (hT_rand : IsRandomOperator T)
    (hT_lsc : IsLowerSemicontinuousRandomOperator T)
    (hT_cond : IsCondensingRandomOperator T)
    (hT_ne : ∀ ω, HasNonemptyValues (T ω))
    (hT_conv : ∀ ω, HasConvexValues (T ω))
    (hT_graph : ∀ ω, IsClosed (SetValuedMap.graph (T ω))) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  have hT_cl : ∀ ω, HasClosedValues (T ω) := fun ω ↦
    (hasClosedValues_and_inv_of_isClosed_graph (hT_graph ω)).1
  have hT_almost : IsAlmostHemicompactRandomOperator (nonemptyClosedSubsets E) T :=
    isAlmostHemicompactRandomOperator_iff.mpr fun ω ↦
      (isCondensingRandomOperator_iff.mp hT_cond ω).isAlmostHemicompact_of_isClosed_graph
        hE_cl.isComplete isSigmaGeneratedBy_nonemptyClosedSubsets
        (fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1) (hT_ne ω) (hT_graph ω)
  exact randomFixedPoint_of_lowerSemicontinuous_condensing_isAlmostHemicompact hE_ne hE_cl hE_conv
    hE_sep hT_self hT_rand hT_lsc hT_cond hT_ne hT_cl hT_conv hT_almost

end Theorem31

/-! ### Theorem 3.2: Repaired lower-section theorems -/

section Theorem32

private lemma isCondensing_restrict_of_univ {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (U : X → Set X)
    (hU_cond : IsCondensingCorrespondence (fun x : ↥(Set.univ : Set X) ↦ U (x : X))) :
    IsCondensingCorrespondence (fun x : E ↦ U (x : X)) :=
  isCondensingCorrespondence_iff.mpr fun C hC_pos ↦ by
    let C' : Set ↥(Set.univ : Set X) := (fun x : X ↦ ⟨x, mem_univ x⟩) '' (((↑) : E → X) '' C)
    have himgC : ((↑) : ↥(Set.univ : Set X) → X) '' C' = ((↑) : E → X) '' C := by
      ext z
      simp only [mem_image, C']
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hxC, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hxC, rfl⟩
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨⟨(x : X), mem_univ _⟩, ⟨(x : X), ⟨x, hxC, rfl⟩, rfl⟩, rfl⟩
    have himgT : SetValuedMap.image (fun x : E ↦ U (x : X)) C =
        SetValuedMap.image (fun x : ↥(Set.univ : Set X) ↦ U (x : X)) C' := by
      ext y
      simp only [SetValuedMap.mem_image_iff, mem_image, C']
      constructor
      · rintro ⟨x, hxC, hyU⟩
        exact ⟨⟨(x : X), mem_univ _⟩, ⟨(x : X), ⟨x, hxC, rfl⟩, rfl⟩, hyU⟩
      · rintro ⟨_, ⟨_, ⟨x, hxC, rfl⟩, rfl⟩, hyU⟩
        exact ⟨x, hxC, hyU⟩
    rw [himgT, ← himgC]
    exact (isCondensingCorrespondence_iff.mp hU_cond) C' (by rwa [himgC])

private lemma randomFixedPoint_of_lowerSection_self_isAlmostHemicompact
    {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] {E : Set X}
    (hE_ne : E.Nonempty) (hE_cl : IsClosed E) (hE_conv : Convex ℝ E) (hE_sep : SeparableSpace E)
    {𝒞 : Set (Set E)} {T : Ω → E → Set X}
    (hU_rand : IsRandomOperator (fun ω (x : E) ↦ SetValuedMap.inv (T ω) (x : X)))
    (hU_lsc : ∀ ω, LowerHemicontinuous
      (fun x : E ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)))
    (hU_cond : IsCondensingRandomOperator
      (fun ω (x : E) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)))
    (hU_ne : ∀ ω (x : E), (SetValuedMap.inv (T ω) (x : X)).Nonempty)
    (hU_cl : ∀ ω (x : E), IsClosed (SetValuedMap.inv (T ω) (x : X)))
    (hU_conv : ∀ ω (x : E), Convex ℝ (((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)))
    (hU_almost : IsAlmostHemicompactRandomOperator 𝒞
      (fun ω (x : E) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X))) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  let U : Ω → E → Set X := fun ω x ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)
  have hU_self : ∀ ω (x : E), U ω x ⊆ E := fun ω x _ ⟨y, _, hyz⟩ ↦ hyz ▸ y.2
  have hU_randX : IsRandomOperator U := isRandomOperator_iff.mpr fun x ↦ by
    refine MeasureTheory.isEffrosMeasurable_iff.mpr fun V hV ↦ ?_
    have heq : SetValuedMap.preimage (fun ω ↦ U ω x) V =
        SetValuedMap.preimage (fun ω ↦ SetValuedMap.inv (T ω) (x : X))
          (((↑) : E → X) ⁻¹' V) := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, mem_preimage, U,
        mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyV⟩
        exact ⟨y, hy, hyV⟩
      · rintro ⟨y, hy, hyV⟩
        exact ⟨(y : X), ⟨y, hy, rfl⟩, hyV⟩
    rw [heq]
    exact MeasureTheory.isEffrosMeasurable_iff.mp ((isRandomOperator_iff.mp hU_rand) x)
      (((↑) : E → X) ⁻¹' V) (hV.preimage continuous_subtype_val)
  have hU_clX : ∀ ω, HasClosedValues (U ω) := fun ω ↦
    hasClosedValues_iff.mpr fun x ↦ (hE_cl.isClosedEmbedding_subtypeVal.isClosedMap) _ (hU_cl ω x)
  obtain ⟨ξ, hξ⟩ :=
    randomFixedPoint_of_lowerSemicontinuous_condensing_isAlmostHemicompact hE_ne hE_cl hE_conv
      hE_sep hU_self hU_randX (isLowerSemicontinuousRandomOperator_iff.mpr hU_lsc) hU_cond
      (fun ω ↦ hasNonemptyValues_iff.mpr fun x ↦ (hU_ne ω x).image _) hU_clX
      (fun ω ↦ hasConvexValues_iff.mpr (hU_conv ω)) hU_almost
  obtain ⟨hξ_meas, hξ_fix⟩ := isRandomFixedPoint_iff.mp hξ
  refine ⟨ξ, isRandomFixedPoint_iff.mpr ⟨hξ_meas, fun ω ↦ ?_⟩⟩
  obtain ⟨y, hy, hy_eq⟩ := hξ_fix ω
  have hye : y = ξ ω := Subtype.ext hy_eq
  rw [hye] at hy
  exact SetValuedMap.mem_inv_iff.mp hy

/-- **Lower-section random fixed point ($\mathcal{C}$-almost hemicompact form)**: let $E$ be a
nonempty closed convex separable subset of a real Banach space $X$, and let
$T : \Omega \to E \to \mathcal{P}(X)$ be an operator whose lower section correspondence
$U(\omega, x) = (T(\omega, \cdot))^{-1}(x) \subseteq E$ is lower semicontinuous, condensing on
$X$, nonempty closed convex valued, and measurable in $\omega$. If the restriction
$U(\omega, \cdot)|_E$ is $\mathcal{C}$-almost hemicompact for each $\omega \in \Omega$, then $T$
admits a random fixed point. -/
theorem randomFixedPoint_of_lowerSection_isAlmostHemicompact
    {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] {E : Set X}
    (hE_ne : E.Nonempty) (hE_cl : IsClosed E) (hE_conv : Convex ℝ E) (hE_sep : SeparableSpace E)
    {𝒞 : Set (Set E)} {T : Ω → E → Set X}
    (hU_rand : IsRandomOperator (fun ω (x : X) ↦ SetValuedMap.inv (T ω) x))
    (hU_lsc : ∀ ω, LowerHemicontinuous
      (fun x : X ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x))
    (hU_cond : IsCondensingRandomOperator
      (fun ω (x : ↥(Set.univ : Set X)) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)))
    (hU_ne : ∀ ω (x : X), (SetValuedMap.inv (T ω) x).Nonempty)
    (hU_cl : ∀ ω (x : X), IsClosed (SetValuedMap.inv (T ω) x))
    (hU_conv : ∀ ω (x : X), Convex ℝ (((↑) : E → X) '' SetValuedMap.inv (T ω) x))
    (hU_almost : IsAlmostHemicompactRandomOperator 𝒞
      (fun ω (x : E) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X))) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  have hU_lscE : ∀ ω, LowerHemicontinuous
      (fun x : E ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)) := fun ω ↦ by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro V hV
    exact ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (hU_lsc ω)) V hV).preimage
      continuous_subtype_val
  have hU_condE : IsCondensingRandomOperator
      (fun ω (x : E) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)) :=
    isCondensingRandomOperator_iff.mpr fun ω ↦
      isCondensing_restrict_of_univ (fun y ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) y)
        ((isCondensingRandomOperator_iff.mp hU_cond) ω)
  exact randomFixedPoint_of_lowerSection_self_isAlmostHemicompact hE_ne hE_cl hE_conv hE_sep
    (isRandomOperator_iff.mpr fun x ↦ (isRandomOperator_iff.mp hU_rand) (x : X))
    hU_lscE hU_condE (fun ω x ↦ hU_ne ω (x : X))
    (fun ω x ↦ hU_cl ω (x : X)) (fun ω x ↦ hU_conv ω (x : X)) hU_almost

/-- **Lower-section random fixed point (closed-graph form)**: let $E$ be a nonempty closed convex
separable subset of a real Banach space $X$, and let $T : \Omega \to E \to \mathcal{P}(X)$ have
pointwise closed graph $\mathrm{Gr}(T(\omega, \cdot)) \subseteq E \times X$ whose lower section
correspondence $U(\omega, x) = (T(\omega, \cdot))^{-1}(x) \subseteq E$ is lower semicontinuous,
condensing on $X$, nonempty convex valued, and measurable in $\omega$. Then $T$ admits a random
fixed point. -/
theorem randomFixedPoint_of_lowerSection_closedGraph
    {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] {E : Set X}
    (hE_ne : E.Nonempty) (hE_cl : IsClosed E) (hE_conv : Convex ℝ E) (hE_sep : SeparableSpace E)
    {T : Ω → E → Set X}
    (hU_rand : IsRandomOperator (fun ω (x : X) ↦ SetValuedMap.inv (T ω) x))
    (hU_lsc : ∀ ω, LowerHemicontinuous
      (fun x : X ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x))
    (hU_cond : IsCondensingRandomOperator
      (fun ω (x : ↥(Set.univ : Set X)) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)))
    (hU_ne : ∀ ω (x : X), (SetValuedMap.inv (T ω) x).Nonempty)
    (hU_conv : ∀ ω (x : X), Convex ℝ (((↑) : E → X) '' SetValuedMap.inv (T ω) x))
    (hT_graph : ∀ ω, IsClosed (SetValuedMap.graph (T ω))) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  have hU_cl : ∀ ω (x : X), IsClosed (SetValuedMap.inv (T ω) x) := fun ω ↦
    hasClosedValues_iff.mp (hasClosedValues_and_inv_of_isClosed_graph (hT_graph ω)).2
  have hU_condE : ∀ ω, IsCondensingCorrespondence
      (fun x : E ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)) := fun ω ↦
    isCondensing_restrict_of_univ (fun y ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) y)
      ((isCondensingRandomOperator_iff.mp hU_cond) ω)
  have hU_graph : ∀ ω, IsClosed (SetValuedMap.graph
      (fun x : E ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X))) := fun ω ↦ by
    rw [← isOpen_compl_iff, isOpen_prod_iff]
    intro x y hxy
    simp only [mem_compl_iff, SetValuedMap.mem_graph_iff, mem_image, SetValuedMap.mem_inv_iff,
      not_exists, not_and] at hxy
    by_cases hyE : y ∈ E
    · have hnot : (⟨y, hyE⟩, (x : X)) ∈ (SetValuedMap.graph (T ω))ᶜ := fun h ↦ hxy ⟨y, hyE⟩ h rfl
      obtain ⟨u, v, hu_open, hv_open, hyu, hxv, huv⟩ :=
        isOpen_prod_iff.mp (hT_graph ω).isOpen_compl ⟨y, hyE⟩ (x : X) hnot
      obtain ⟨u₀, hu₀_open, rfl⟩ := isOpen_induced_iff.mp hu_open
      refine ⟨((↑) : E → X) ⁻¹' v, u₀, hv_open.preimage continuous_subtype_val, hu₀_open, hxv,
        hyu, fun ⟨a, b⟩ ⟨ha, hb⟩ hab ↦ ?_⟩
      simp only [SetValuedMap.mem_graph_iff, mem_image, SetValuedMap.mem_inv_iff] at hab
      obtain ⟨e, he, rfl⟩ := hab
      exact huv (Set.mk_mem_prod hb ha) he
    · refine ⟨univ, Eᶜ, isOpen_univ, hE_cl.isOpen_compl, mem_univ _, hyE,
        fun ⟨a, b⟩ ⟨_, hb⟩ hab ↦ ?_⟩
      simp only [SetValuedMap.mem_graph_iff, mem_image, SetValuedMap.mem_inv_iff] at hab
      obtain ⟨e, _, rfl⟩ := hab
      exact hb e.2
  have hU_almost : IsAlmostHemicompactRandomOperator (nonemptyClosedSubsets E)
      (fun ω (x : E) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)) :=
    isAlmostHemicompactRandomOperator_iff.mpr fun ω ↦
      (hU_condE ω).isAlmostHemicompact_of_isClosed_graph hE_cl.isComplete
        isSigmaGeneratedBy_nonemptyClosedSubsets
        (fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1)
        (hasNonemptyValues_iff.mpr fun x ↦ (hU_ne ω (x : X)).image _) (hU_graph ω)
  exact randomFixedPoint_of_lowerSection_isAlmostHemicompact hE_ne hE_cl hE_conv hE_sep
    hU_rand hU_lsc hU_cond hU_ne hU_cl hU_conv hU_almost

end Theorem32

/-! ### Theorem 3.3: Almost hemicompact operators satisfying Condition (*) -/

section Theorem33

/-- **Random fixed point under $\mathcal{C}$-almost hemicompactness and Condition (*)**: let $E$
be a complete separable subset of a metric Borel space $X$, let $\mathcal{C}$ be a family of
closed subsets of $E$, and let $Z \subseteq E$ be countable. If
$T : \Omega \to E \to \mathcal{P}(X)$ is a $\mathcal{C}$-almost hemicompact random operator with
nonempty closed values satisfying Condition (*) relative to $Z$ such that
$\mathrm{Fix}(T(\omega, \cdot))$ is nonempty for every $\omega \in \Omega$, then $T$ admits a
random fixed point. -/
theorem randomFixedPoint_of_isAlmostHemicompact_conditionStar
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} (hE_comp : IsComplete E) (hE_sep : SeparableSpace E)
    {𝒞 : Set (Set E)} (h𝒞_cl : ∀ C ∈ 𝒞, IsClosed C) {Z : Set E} (hZ_cnt : Z.Countable)
    {T : Ω → E → Set X}
    (hT_rand : IsRandomOperator T)
    (hT_almost : IsAlmostHemicompactRandomOperator 𝒞 T)
    (hT_star : SatisfiesConditionStarRandomOperator Z T)
    (hT_ne : ∀ ω, HasNonemptyValues (T ω))
    (hT_cl : ∀ ω, HasClosedValues (T ω))
    (hT_fix : ∀ ω : Ω, (fixedPointSet (T ω)).Nonempty) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  rcases isEmpty_or_nonempty Ω with hΩ_empty | hΩ_ne
  · exact ⟨isEmptyElim, isRandomFixedPoint_iff.mpr ⟨measurable_of_empty _, isEmptyElim⟩⟩
  obtain ⟨ω₀⟩ := hΩ_ne
  obtain ⟨x_init, _⟩ := hT_fix ω₀
  have : Nonempty E := ⟨x_init⟩
  have : CompleteSpace E := hE_comp.completeSpace_coe
  have : PolishSpace E := inferInstance
  let F : Ω → Set E := fun ω ↦ fixedPointSet (T ω)
  have hF_ne : HasNonemptyValues F := hasNonemptyValues_iff.mpr fun ω ↦ hT_fix ω
  have hF_cl : HasClosedValues F := hasClosedValues_iff.mpr fun ω ↦
    (isAlmostHemicompactRandomOperator_iff.mp hT_almost ω).isClosed_fixedPointSet
      (hT_ne ω) (hT_cl ω)
  have hF_eff : MeasureTheory.IsEffrosMeasurable F := by
    have h_almost0 := isAlmostHemicompact_iff.mp
      (isAlmostHemicompactRandomOperator_iff.mp hT_almost ω₀)
    refine h_almost0.1.isEffrosMeasurable_of_forall_preimage fun C hC ↦ ?_
    let D : ℕ → Set E := fun n ↦ {x ∈ Z | Metric.infDist x C < 1 / ((n : ℝ) + 1)}
    let L : Set Ω :=
      ⋂ n : ℕ, ⋃ x ∈ D n, {ω : Ω | distToImage (T ω) x < 1 / ((n : ℝ) + 1)}
    have hD_cnt : ∀ n, (D n).Countable := fun n ↦ hZ_cnt.mono (fun _ hx ↦ hx.1)
    have hL_meas : MeasurableSet L :=
      MeasurableSet.iInter fun n ↦ MeasurableSet.biUnion (hD_cnt n) fun x _ ↦
        (hT_rand.measurable_distToImage hT_ne x) measurableSet_Iio
    have heq : SetValuedMap.preimage F C = L := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, F, L, mem_iInter,
        mem_iUnion, mem_ofPred_eq, D]
      constructor
      · intro hxC n
        have h_almostω := isAlmostHemicompact_iff.mp
          (isAlmostHemicompactRandomOperator_iff.mp hT_almost ω)
        have hC_mem : C ∈ nonemptyClosedSubsets E :=
          mem_nonemptyClosedSubsets_iff.mpr
            ⟨h𝒞_cl C hC, (isSigmaGeneratedBy_iff.mp h_almostω.1).1 C hC⟩
        have hC_meet : (C ∩ fixedPointSet (T ω)).Nonempty :=
          let ⟨x, hxF, hx_in_C⟩ := hxC
          ⟨x, hx_in_C, hxF⟩
        obtain ⟨w, hwZ, hw_bound⟩ :=
          (satisfiesConditionStar_iff.mp (satisfiesConditionStarRandomOperator_iff.mp hT_star ω))
            C hC_mem hC_meet
        obtain ⟨hwC, hwT⟩ := hw_bound (n + 1) (Nat.succ_pos n)
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hwC hwT
        exact ⟨w (n + 1), ⟨hwZ (n + 1), hwC⟩, hwT⟩
      · intro hω
        have hex : ∀ n : ℕ, ∃ x : E,
            Metric.infDist x C < 1 / ((n : ℝ) + 1) ∧
              distToImage (T ω) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
          obtain ⟨x, ⟨_, hxC⟩, hxT⟩ := hω n
          exact ⟨x, hxC, hxT⟩
        choose x hxC hxT using hex
        have hsum_tend :
            Tendsto (fun n ↦ Metric.infDist (x n) C + distToImage (T ω) (x n)) atTop (𝓝 0) := by
          refine squeeze_zero (fun n ↦ add_nonneg Metric.infDist_nonneg (distToImage_nonneg _ _))
            (fun n ↦ (add_lt_add (hxC n) (hxT n)).le) ?_
          rw [← add_zero (0 : ℝ)]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.add
            tendsto_one_div_add_atTop_nhds_zero_nat
        have h_almostω := isAlmostHemicompact_iff.mp
          (isAlmostHemicompactRandomOperator_iff.mp hT_almost ω)
        obtain ⟨x₀, hx₀C, hx₀_zero⟩ := h_almostω.2 x C hC hsum_tend
        have hx₀_mem : (x₀ : X) ∈ T ω x₀ :=
          (distToImage_eq_zero_iff_mem ((hasNonemptyValues_iff.mp (hT_ne ω)) x₀)
            ((hasClosedValues_iff.mp (hT_cl ω)) x₀)).mp hx₀_zero
        exact ⟨x₀, mem_fixedPointSet_iff.mpr hx₀_mem, hx₀C⟩
    rw [heq]
    exact hL_meas
  obtain ⟨ξ, hξ⟩ := kuratowski_ryll_nardzewski_selection hF_eff hF_ne hF_cl
  exact ⟨ξ, isRandomFixedPoint_iff.mpr ⟨(isEverywhereMeasurableSelection_iff.mp hξ).1,
    fun ω ↦ mem_fixedPointSet_iff.mp ((isEverywhereMeasurableSelection_iff.mp hξ).2 ω)⟩⟩

end Theorem33

/-! ### Theorem 3.4: Repaired Condition $\alpha$ theorems -/

section Theorem34

/-- **Condensing Condition $\alpha$ random fixed point (local diagonal separation form)**: let $E$
be a complete separable subset of a metric Borel space $X$, and let
$T : \Omega \to E \to \mathcal{P}(X)$ be a condensing random operator satisfying Condition $\alpha$
and pointwise local diagonal separation with nonempty closed values and nonempty fixed-point sets
$\mathrm{Fix}(T(\omega, \cdot))$ for every $\omega \in \Omega$. Then $T$ admits a random fixed
point. -/
theorem randomFixedPoint_of_condensing_conditionAlpha_hasLocalDiagSeparation
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} (hE_comp : IsComplete E) (hE_sep : SeparableSpace E)
    {T : Ω → E → Set X}
    (hT_rand : IsRandomOperator T)
    (hT_cond : IsCondensingRandomOperator T)
    (hT_alpha : SatisfiesConditionAlphaRandomOperator T)
    (hT_ne : ∀ ω, HasNonemptyValues (T ω))
    (hT_cl : ∀ ω, HasClosedValues (T ω))
    (hT_sep : ∀ ω, HasLocalDiagSeparation (T ω))
    (hT_fix : ∀ ω : Ω, (fixedPointSet (T ω)).Nonempty) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  rcases isEmpty_or_nonempty Ω with hΩ_empty | hΩ_ne
  · exact ⟨isEmptyElim, isRandomFixedPoint_iff.mpr ⟨measurable_of_empty _, isEmptyElim⟩⟩
  obtain ⟨ω₀⟩ := hΩ_ne
  obtain ⟨x_init, _⟩ := hT_fix ω₀
  have : Nonempty E := ⟨x_init⟩
  let Z : Set E := range (denseSeq E)
  have hZ_cnt : Z.Countable := countable_range _
  have hZ_dense : Dense Z := denseRange_denseSeq E
  have hT_star : SatisfiesConditionStarRandomOperator Z T :=
    satisfiesConditionStarRandomOperator_iff.mpr fun ω ↦
      (satisfiesConditionAlphaRandomOperator_iff.mp hT_alpha ω).satisfiesConditionStar hZ_dense
  have hT_almost : IsAlmostHemicompactRandomOperator (nonemptyClosedSubsets E) T :=
    isAlmostHemicompactRandomOperator_iff.mpr fun ω ↦
      (hT_sep ω).isAlmostHemicompact hE_comp isSigmaGeneratedBy_nonemptyClosedSubsets
        (fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1) (hT_ne ω)
        (isCondensingRandomOperator_iff.mp hT_cond ω)
  exact randomFixedPoint_of_isAlmostHemicompact_conditionStar hE_comp hE_sep
    (𝒞 := nonemptyClosedSubsets E) (fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).1) hZ_cnt
    hT_rand hT_almost hT_star hT_ne hT_cl hT_fix

/-- **Condensing Condition $\alpha$ random fixed point (closed-graph form)**: let $E$ be a
complete separable subset of a metric Borel space $X$, and let
$T : \Omega \to E \to \mathcal{P}(X)$ be a condensing random operator satisfying Condition $\alpha$
with nonempty values, pointwise closed graph $\mathrm{Gr}(T(\omega, \cdot)) \subseteq E \times X$,
and nonempty fixed-point sets $\mathrm{Fix}(T(\omega, \cdot))$ for every $\omega \in \Omega$.
Then $T$ admits a random fixed point. -/
theorem randomFixedPoint_of_condensing_conditionAlpha_closedGraph
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} (hE_comp : IsComplete E) (hE_sep : SeparableSpace E)
    {T : Ω → E → Set X}
    (hT_rand : IsRandomOperator T)
    (hT_cond : IsCondensingRandomOperator T)
    (hT_alpha : SatisfiesConditionAlphaRandomOperator T)
    (hT_ne : ∀ ω, HasNonemptyValues (T ω))
    (hT_graph : ∀ ω, IsClosed (SetValuedMap.graph (T ω)))
    (hT_fix : ∀ ω : Ω, (fixedPointSet (T ω)).Nonempty) :
    ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ :=
  randomFixedPoint_of_condensing_conditionAlpha_hasLocalDiagSeparation hE_comp hE_sep hT_rand
    hT_cond hT_alpha hT_ne
    (fun ω ↦ (hasClosedValues_and_inv_of_isClosed_graph (hT_graph ω)).1)
    (fun ω ↦ hasLocalDiagSeparation_of_isClosed_graph (hT_graph ω)) hT_fix

end Theorem34

end Papers.arxiv_1507_02950
