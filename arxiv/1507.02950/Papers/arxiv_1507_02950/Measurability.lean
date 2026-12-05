module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import Mathlib.Analysis.Convex.Basic

import PaperLib.MeasureTheory.Constructions.MeasurableProjection

/-!
# Measurability of Correspondences, Random Operators, and Selection

This module formalizes the Section 2 definitions, measurability equivalences, Debreu
graph-measurability theorems, random operator definitions, and Kuratowski–Ryll-Nardzewski
measurable selection theorem from Monica Patriche, *Random fixed point theorems for lower
semicontinuous condensing random operators* (`arXiv:1507.02950v1`), using the canonical
`SetValuedMap` and `MeasureTheory` carriers.

## Main declarations

- `Papers.arxiv_1507_02950.HasNonemptyValues`,
  `Papers.arxiv_1507_02950.HasClosedValues`,
  `Papers.arxiv_1507_02950.HasConvexValues`,
  `Papers.arxiv_1507_02950.hasClosedValues_and_inv_of_isClosed_graph`: pointwise value
  predicates and closedness of values and lower sections `SetValuedMap.inv` from a closed graph.
- `Papers.arxiv_1507_02950.IsStrongMeasurableCorrespondence`,
  `Papers.arxiv_1507_02950.IsStrongMeasurableCorrespondence.isEffrosMeasurable`,
  `Papers.arxiv_1507_02950.isStrongMeasurableCorrespondence_iff_isEffrosMeasurable`,
  `Papers.arxiv_1507_02950.isEffrosMeasurable_of_measurableGraph`,
  `Papers.arxiv_1507_02950.measurableSet_graph_of_isEffrosMeasurable`: strong vs. lower
  (Effros) measurability and Debreu's measurable-graph characterizations.
- `Papers.arxiv_1507_02950.IsSingleRandomOperator`,
  `Papers.arxiv_1507_02950.IsSingleRandomFixedPoint`,
  `Papers.arxiv_1507_02950.IsRandomOperator`,
  `Papers.arxiv_1507_02950.IsRandomFixedPoint`,
  `Papers.arxiv_1507_02950.kuratowski_ryll_nardzewski_selection`: random operators, random fixed
  points, and Proposition 2.1.

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Section 2 (`lines 97–166`):
  - Nonempty, closed, and convex value conventions (`lines 101–103`): `HasNonemptyValues`,
    `HasClosedValues`, `HasConvexValues`.
  - Lower sections $T^{-1}(y)$ (`lines 115–116`): `SetValuedMap.inv`,
    `hasClosedValues_and_inv_of_isClosed_graph`.
  - Strong vs. lower measurability and Debreu's graph-measurability results (`lines 122–141`):
    `IsStrongMeasurableCorrespondence`, `IsStrongMeasurableCorrespondence.isEffrosMeasurable`,
    `isStrongMeasurableCorrespondence_iff_isEffrosMeasurable`,
    `isEffrosMeasurable_of_measurableGraph`, `measurableSet_graph_of_isEffrosMeasurable`.
  - Random operators, measurable selections, and random fixed points (`lines 143–159`):
    `IsSingleRandomOperator`, `IsSingleRandomFixedPoint`, `IsRandomOperator`,
    `IsRandomFixedPoint`, `IsRandomFixedPoint.measurable_coe`, `isRandomOperator_singleton`,
    `isRandomFixedPoint_singleton_iff`.
  - Proposition 2.1 (`lines 164–166`, Kuratowski–Ryll-Nardzewski selection):
    `kuratowski_ryll_nardzewski_selection`.
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace

/-! ### Value predicates and lower sections -/

section ValuePredicates

/-- A correspondence $T : \alpha \to \mathcal{P}(\beta)$ has nonempty values (takes values in
$2^\beta$) if $T(a)$ is nonempty for every $a \in \alpha$. -/
def HasNonemptyValues {α β : Type*} (T : α → Set β) : Prop :=
  ∀ a, (T a).Nonempty

/-- Definitional unfolding of `HasNonemptyValues`. -/
lemma hasNonemptyValues_def {α β : Type*} (T : α → Set β) :
    HasNonemptyValues T = ∀ a, (T a).Nonempty :=
  by rfl

@[simp, grind =]
lemma hasNonemptyValues_iff {α β : Type*} {T : α → Set β} :
    HasNonemptyValues T ↔ ∀ a, (T a).Nonempty :=
  by rfl

/-- A correspondence $T : \alpha \to \mathcal{P}(\beta)$ into a topological space $\beta$ has
closed values if $T(a)$ is closed in $\beta$ for every $a \in \alpha$. -/
def HasClosedValues {α β : Type*} [TopologicalSpace β] (T : α → Set β) : Prop :=
  ∀ a, IsClosed (T a)

/-- Definitional unfolding of `HasClosedValues`. -/
lemma hasClosedValues_def {α β : Type*} [TopologicalSpace β] (T : α → Set β) :
    HasClosedValues T = ∀ a, IsClosed (T a) :=
  by rfl

@[simp, grind =]
lemma hasClosedValues_iff {α β : Type*} [TopologicalSpace β] {T : α → Set β} :
    HasClosedValues T ↔ ∀ a, IsClosed (T a) :=
  by rfl

/-- A correspondence $T : \alpha \to \mathcal{P}(\beta)$ into an additive commutative monoid
equipped with real scalar multiplication has convex values if $T(a)$ is convex over $\mathbb{R}$
for every $a \in \alpha$. -/
def HasConvexValues {α β : Type*} [AddCommMonoid β] [SMul ℝ β] (T : α → Set β) : Prop :=
  ∀ a, Convex ℝ (T a)

/-- Definitional unfolding of `HasConvexValues`. -/
lemma hasConvexValues_def {α β : Type*} [AddCommMonoid β] [SMul ℝ β] (T : α → Set β) :
    HasConvexValues T = ∀ a, Convex ℝ (T a) :=
  by rfl

@[simp, grind =]
lemma hasConvexValues_iff {α β : Type*} [AddCommMonoid β] [SMul ℝ β] {T : α → Set β} :
    HasConvexValues T ↔ ∀ a, Convex ℝ (T a) :=
  by rfl

/-- If the graph $\mathrm{Gr}(T) \subseteq X \times Y$ of a correspondence
$T : X \to \mathcal{P}(Y)$ between topological spaces is closed, then both $T$ and its lower
section correspondence `SetValuedMap.inv T` have closed values. -/
theorem hasClosedValues_and_inv_of_isClosed_graph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T : X → Set Y}
    (hG : IsClosed (SetValuedMap.graph T)) :
    HasClosedValues T ∧ HasClosedValues (SetValuedMap.inv T) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have heq : T x = (fun y : Y ↦ (x, y)) ⁻¹' SetValuedMap.graph T := by
      ext y
      simp
    rw [heq]
    exact hG.preimage (continuous_const.prodMk continuous_id)
  · have heq : SetValuedMap.inv T y = (fun x : X ↦ (x, y)) ⁻¹' SetValuedMap.graph T := by
      ext x
      simp
    rw [heq]
    exact hG.preimage (continuous_id.prodMk continuous_const)

end ValuePredicates

/-! ### Strong measurability, graph measurability, random operators, and selection -/

section MeasurabilityAndRandomOperators

/-- A correspondence $T : \Omega \to \mathcal{P}(Y)$ from a measurable space $\Omega$ into a
topological space $Y$ is strongly measurable (in the sense of closed lower inverses) if
$T^{-1}(V) = \{\omega \in \Omega \mid T(\omega) \cap V \neq \emptyset\}$ is measurable for every
closed subset $V \subseteq Y$. -/
def IsStrongMeasurableCorrespondence {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    (T : Ω → Set Y) : Prop :=
  ∀ V : Set Y, IsClosed V → MeasurableSet (SetValuedMap.preimage T V)

/-- Definitional unfolding of `IsStrongMeasurableCorrespondence`. -/
lemma isStrongMeasurableCorrespondence_def {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    (T : Ω → Set Y) :
    IsStrongMeasurableCorrespondence T =
      ∀ V : Set Y, IsClosed V → MeasurableSet (SetValuedMap.preimage T V) :=
  by rfl

@[simp, grind =]
lemma isStrongMeasurableCorrespondence_iff {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    {T : Ω → Set Y} :
    IsStrongMeasurableCorrespondence T ↔
      ∀ V : Set Y, IsClosed V → MeasurableSet (SetValuedMap.preimage T V) :=
  by rfl

/-- Into any pseudometrizable topological space $Y$, every strongly measurable correspondence
$T : \Omega \to \mathcal{P}(Y)$ is lower (Effros) measurable, since every open subset of $Y$ is a
countable union of closed subsets. -/
theorem IsStrongMeasurableCorrespondence.isEffrosMeasurable {Ω Y : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Y] [PseudoMetrizableSpace Y] {T : Ω → Set Y}
    (hT : IsStrongMeasurableCorrespondence T) :
    MeasureTheory.IsEffrosMeasurable T := by
  let _ : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  refine MeasureTheory.isEffrosMeasurable_iff.mpr fun U hU ↦ ?_
  obtain ⟨F, hF_closed, -, hF_union, -⟩ := hU.exists_iUnion_isClosed
  rw [← hF_union, SetValuedMap.preimage_iUnion]
  exact MeasurableSet.iUnion fun n ↦ hT (F n) (hF_closed n)

/-- Over a complete $s$-finite measure space $(\Omega, \mu)$ and a Polish Borel space $Y$, strong
measurability coincides with lower (Effros) measurability for closed-valued correspondences. -/
theorem isStrongMeasurableCorrespondence_iff_isEffrosMeasurable {Ω Y : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Ω → Set Y} (h_closed : HasClosedValues T) :
    IsStrongMeasurableCorrespondence T ↔ MeasureTheory.IsEffrosMeasurable T := by
  refine ⟨IsStrongMeasurableCorrespondence.isEffrosMeasurable, fun h_eff V hV ↦ ?_⟩
  have h_borel : MeasureTheory.IsMeasurableSetValuedMap T :=
    (MeasureTheory.isMeasurableSetValuedMap_iff_isEffrosMeasurable μ
      (hasClosedValues_iff.mp h_closed)).mpr h_eff
  exact MeasureTheory.isMeasurableSetValuedMap_iff.mp h_borel V hV.measurableSet

/-- **Debreu's measurable-graph projection theorem**: over a complete $s$-finite measure space
$(\Omega, \mu)$, any correspondence $T : \Omega \to \mathcal{P}(Y)$ into a Polish Borel space $Y$
with product-measurable graph is lower (Effros) measurable. -/
theorem isEffrosMeasurable_of_measurableGraph {Ω Y : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Ω → Set Y} (hG : MeasurableSet (SetValuedMap.graph T)) :
    MeasureTheory.IsEffrosMeasurable T :=
  MeasureTheory.isEffrosMeasurable_of_measurableSet_graph μ hG

/-- **Debreu's graph-measurability criterion**: any closed-valued lower (Effros) measurable
correspondence $T : \Omega \to \mathcal{P}(Y)$ into a separable pseudometrizable Borel space $Y$
has a product-measurable graph. -/
theorem measurableSet_graph_of_isEffrosMeasurable {Ω Y : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {T : Ω → Set Y}
    (h_eff : MeasureTheory.IsEffrosMeasurable T) (h_closed : HasClosedValues T) :
    MeasurableSet (SetValuedMap.graph T) :=
  h_eff.measurableSet_graph (hasClosedValues_iff.mp h_closed)

/-- A single-valued mapping $T : \Omega \to X \to Y$ is a random operator if
$\omega \mapsto T(\omega, x)$ is measurable for every $x \in X$. -/
def IsSingleRandomOperator {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (T : Ω → X → Y) : Prop :=
  ∀ x : X, Measurable (fun ω ↦ T ω x)

/-- Definitional unfolding of `IsSingleRandomOperator`. -/
lemma isSingleRandomOperator_def {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (T : Ω → X → Y) :
    IsSingleRandomOperator T = ∀ x : X, Measurable (fun ω ↦ T ω x) :=
  by rfl

@[simp, grind =]
lemma isSingleRandomOperator_iff {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {T : Ω → X → Y} :
    IsSingleRandomOperator T ↔ ∀ x : X, Measurable (fun ω ↦ T ω x) :=
  by rfl

/-- Given a subset $E \subseteq X$ and a single-valued operator $T : \Omega \to E \to X$, a map
$\xi : \Omega \to E$ is a random fixed point of $T$ if $\xi$ is measurable and
$\xi(\omega) = T(\omega, \xi(\omega))$ in $X$ for every $\omega \in \Omega$. -/
def IsSingleRandomFixedPoint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (E : Set X) (T : Ω → E → X) (ξ : Ω → E) : Prop :=
  Measurable ξ ∧ ∀ ω : Ω, (ξ ω : X) = T ω (ξ ω)

/-- Definitional unfolding of `IsSingleRandomFixedPoint`. -/
lemma isSingleRandomFixedPoint_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (E : Set X) (T : Ω → E → X) (ξ : Ω → E) :
    IsSingleRandomFixedPoint E T ξ = (Measurable ξ ∧ ∀ ω : Ω, (ξ ω : X) = T ω (ξ ω)) :=
  by rfl

@[simp, grind =]
lemma isSingleRandomFixedPoint_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {E : Set X} {T : Ω → E → X} {ξ : Ω → E} :
    IsSingleRandomFixedPoint E T ξ ↔ Measurable ξ ∧ ∀ ω : Ω, (ξ ω : X) = T ω (ξ ω) :=
  by rfl

/-- If $\xi : \Omega \to E$ is a single-valued random fixed point, its ambient coercion
$\omega \mapsto (\xi(\omega) : X)$ is measurable. -/
lemma IsSingleRandomFixedPoint.measurable_coe {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {E : Set X} {T : Ω → E → X} {ξ : Ω → E}
    (h : IsSingleRandomFixedPoint E T ξ) :
    Measurable (fun ω ↦ (ξ ω : X)) :=
  measurable_subtype_coe.comp h.1

/-- A set-valued operator $T : \Omega \to X \to \mathcal{P}(Y)$ into a topological space $Y$ is a
random operator if $\omega \mapsto T(\omega, x)$ is lower (Effros) measurable for every
$x \in X$. -/
def IsRandomOperator {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    (T : Ω → X → Set Y) : Prop :=
  ∀ x : X, MeasureTheory.IsEffrosMeasurable (fun ω ↦ T ω x)

/-- Definitional unfolding of `IsRandomOperator`. -/
lemma isRandomOperator_def {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    (T : Ω → X → Set Y) :
    IsRandomOperator T = ∀ x : X, MeasureTheory.IsEffrosMeasurable (fun ω ↦ T ω x) :=
  by rfl

@[simp, grind =]
lemma isRandomOperator_iff {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    {T : Ω → X → Set Y} :
    IsRandomOperator T ↔ ∀ x : X, MeasureTheory.IsEffrosMeasurable (fun ω ↦ T ω x) :=
  by rfl

/-- Given a subset $E \subseteq X$ and a set-valued operator $T : \Omega \to E \to \mathcal{P}(X)$,
a map $\xi : \Omega \to E$ is a random fixed point of $T$ if $\xi$ is measurable and
$\xi(\omega) \in T(\omega, \xi(\omega))$ for every $\omega \in \Omega$. -/
def IsRandomFixedPoint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (E : Set X) (T : Ω → E → Set X) (ξ : Ω → E) : Prop :=
  Measurable ξ ∧ ∀ ω : Ω, (ξ ω : X) ∈ T ω (ξ ω)

/-- Definitional unfolding of `IsRandomFixedPoint`. -/
lemma isRandomFixedPoint_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (E : Set X) (T : Ω → E → Set X) (ξ : Ω → E) :
    IsRandomFixedPoint E T ξ = (Measurable ξ ∧ ∀ ω : Ω, (ξ ω : X) ∈ T ω (ξ ω)) :=
  by rfl

@[simp, grind =]
lemma isRandomFixedPoint_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {E : Set X} {T : Ω → E → Set X} {ξ : Ω → E} :
    IsRandomFixedPoint E T ξ ↔ Measurable ξ ∧ ∀ ω : Ω, (ξ ω : X) ∈ T ω (ξ ω) :=
  by rfl

/-- If $\xi : \Omega \to E$ is a random fixed point of $T$, then its ambient coercion
$\omega \mapsto (\xi(\omega) : X)$ is measurable. -/
lemma IsRandomFixedPoint.measurable_coe {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {E : Set X} {T : Ω → E → Set X} {ξ : Ω → E} (h : IsRandomFixedPoint E T ξ) :
    Measurable (fun ω ↦ (ξ ω : X)) :=
  measurable_subtype_coe.comp h.1

/-- For any single-valued random operator $T : \Omega \to X \to Y$ into a topological space whose
open sets are measurable, the singleton correspondence $(\omega, x) \mapsto \{T(\omega, x)\}$ is a
set-valued random operator. -/
lemma isRandomOperator_singleton {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {T : Ω → X → Y}
    (hT : IsSingleRandomOperator T) :
    IsRandomOperator (fun ω x ↦ {T ω x}) :=
  fun x ↦ MeasureTheory.isEffrosMeasurable_singleton (hT x)

/-- A map $\xi : \Omega \to E$ is a set-valued random fixed point of the singleton correspondence
$(\omega, x) \mapsto \{T(\omega, x)\}$ if and only if it is a single-valued random fixed point of
$T$. -/
lemma isRandomFixedPoint_singleton_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {E : Set X} {T : Ω → E → X} {ξ : Ω → E} :
    IsRandomFixedPoint E (fun ω x ↦ {T ω x}) ξ ↔ IsSingleRandomFixedPoint E T ξ := by
  simp [IsRandomFixedPoint, IsSingleRandomFixedPoint]

/-- **Kuratowski–Ryll-Nardzewski measurable selection theorem**: every lower (Effros) measurable
correspondence $T : \Omega \to \mathcal{P}(Y)$ with nonempty closed values from a measurable space
$\Omega$ into a Polish Borel space $Y$ admits an everywhere measurable selector. -/
theorem kuratowski_ryll_nardzewski_selection {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Ω → Set Y} (h_meas : MeasureTheory.IsEffrosMeasurable T)
    (h_ne : HasNonemptyValues T) (h_closed : HasClosedValues T) :
    ∃ ξ : Ω → Y, MeasureTheory.IsEverywhereMeasurableSelection T ξ :=
  MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable h_ne h_closed h_meas

end MeasurabilityAndRandomOperators

end Papers.arxiv_1507_02950
