module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Papers.arxiv_1507_02950.Measurability

/-!
# Condensing Operators, $\sigma$-Generated Topologies, and Regularity Conditions

This module formalizes the Section 3 operator-theoretic definitions, Kuratowski subspace
invariance, $\sigma$-generated topology characterizations, $\mathcal{C}$-almost hemicompactness,
Condition (A), Condition (*), and Condition $\alpha$ from Monica Patriche, *Random fixed point
theorems for lower semicontinuous condensing random operators* (`arXiv:1507.02950v1`), building
directly on `Metric.eKuratowskiMeasure` and `SetValuedMap.image`.

## Main declarations

- **Kuratowski subspace helpers and condensing operators**:
  - `Papers.arxiv_1507_02950.eKuratowskiMeasure_eq_top_iff`,
    `Papers.arxiv_1507_02950.eKuratowskiMeasure_image_subtype_coe`: unboundedness and
    subspace-coercion invariance for `Metric.eKuratowskiMeasure`.
  - `Papers.arxiv_1507_02950.IsCondensingCorrespondence`,
    `Papers.arxiv_1507_02950.IsCountablyCondensingCorrespondence`,
    `Papers.arxiv_1507_02950.IsCondensingRandomOperator`: condensing and countably condensing
    correspondences and random operators.
- **Distance to image, Condition (A), and hemicompactness**:
  - `Papers.arxiv_1507_02950.distToImage`,
    `Papers.arxiv_1507_02950.IsRandomOperator.measurable_distToImage`,
    `Papers.arxiv_1507_02950.SatisfiesConditionA`,
    `Papers.arxiv_1507_02950.IsHemicompactCorrespondence`, and
    `IsHemicompactCorrespondence.satisfiesConditionA_singleton_of_continuous` (in
    `Papers.arxiv_1507_02950`): distance $h_T(x) = d(x, T(x))$, its measurability for random
    operators, Condition (A), and hemicompactness.
- **$\sigma$-generated topologies and $\mathcal{C}$-almost hemicompact operators**:
  - `Papers.arxiv_1507_02950.nonemptyClosedSubsets`,
    `Papers.arxiv_1507_02950.IsSigmaGeneratedBy`,
    `Papers.arxiv_1507_02950.IsSigmaGeneratedBy.isEffrosMeasurable_of_forall_preimage`,
    `Papers.arxiv_1507_02950.isSigmaGeneratedBy_closedBalls`,
    `Papers.arxiv_1507_02950.isSigmaGeneratedBy_nonemptyClosedSubsets`,
    `Papers.arxiv_1507_02950.isSigmaGeneratedBy_nonemptyCompacts`: $\sigma$-generated
    topologies and canonical $\sigma$-generating families.
  - `Papers.arxiv_1507_02950.IsAlmostHemicompact`,
    `Papers.arxiv_1507_02950.IsAlmostHemicompactRandomOperator`,
    `Papers.arxiv_1507_02950.IsLowerSemicontinuousRandomOperator`,
    `Papers.arxiv_1507_02950.HasLocalDiagSeparation`: $\mathcal{C}$-almost hemicompact
    correspondences and random operators, lower semicontinuous random operators, and local
    diagonal separation.
- **Fixed-point sets, Condition (*), and Condition $\alpha$**:
  - `Papers.arxiv_1507_02950.fixedPointSet`,
    `Papers.arxiv_1507_02950.IsAlmostHemicompact.isClosed_fixedPointSet`,
    `Papers.arxiv_1507_02950.SatisfiesConditionStar`,
    `Papers.arxiv_1507_02950.SatisfiesConditionStarRandomOperator`,
    `Papers.arxiv_1507_02950.SatisfiesConditionAlpha`,
    `Papers.arxiv_1507_02950.SatisfiesConditionAlphaRandomOperator`: fixed-point sets
    $\mathrm{Fix}(T)$, closedness under $\mathcal{C}$-almost hemicompactness, Condition (*), and
    Condition $\alpha$.

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Section 3 (`lines 179–240`, `272–274`, `434–457`, `502–507`):
  - Extended Kuratowski measure $\gamma$ and condensing / countably condensing operators
    (`lines 181–199`): `Metric.eKuratowskiMeasure`, `SetValuedMap.image`,
    `eKuratowskiMeasure_eq_top_iff`, `eKuratowskiMeasure_image_subtype_coe`,
    `IsCondensingCorrespondence`, `IsCountablyCondensingCorrespondence`,
    `IsCondensingRandomOperator`.
  - Distance function $h_T(x) = d(x, T(x))$, Condition (A), and hemicompactness
    (`lines 201–208`, `230–231`, `505–507`): `distToImage`,
    `IsRandomOperator.measurable_distToImage`, `SatisfiesConditionA`,
    `IsHemicompactCorrespondence`,
    `IsHemicompactCorrespondence.satisfiesConditionA_singleton_of_continuous`.
  - $\sigma$-generated topologies and $\mathcal{C}$-almost hemicompact / lower semicontinuous
    operators (`lines 213–240`): `nonemptyClosedSubsets`, `IsSigmaGeneratedBy`,
    `IsSigmaGeneratedBy.isEffrosMeasurable_of_forall_preimage`, `isSigmaGeneratedBy_closedBalls`,
    `isSigmaGeneratedBy_nonemptyClosedSubsets`, `isSigmaGeneratedBy_nonemptyCompacts`,
    `IsAlmostHemicompact`, `IsAlmostHemicompactRandomOperator`,
    `IsLowerSemicontinuousRandomOperator`.
  - Local diagonal separation (`lines 272–274`): `HasLocalDiagSeparation`.
  - Fixed-point set $\mathrm{Fix}(T)$, closedness, Definition 3.1 (Condition (*)), and
    Condition $\alpha$ (`lines 434–457`, `502–503`): `fixedPointSet`,
    `IsAlmostHemicompact.isClosed_fixedPointSet`, `SatisfiesConditionStar`,
    `SatisfiesConditionStarRandomOperator`, `SatisfiesConditionAlpha`,
    `SatisfiesConditionAlphaRandomOperator`.
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

/-! ### Extended Kuratowski measure subspace helpers and condensing operators -/

section ExtendedKuratowskiAndCondensing

/-- A subset $A \subseteq X$ has infinite extended Kuratowski measure if and only if $A$ is
unbounded. -/
@[simp]
theorem eKuratowskiMeasure_eq_top_iff {X : Type*} [PseudoMetricSpace X] {A : Set X} :
    Metric.eKuratowskiMeasure A = ⊤ ↔ ¬ Bornology.IsBounded A := by
  rw [← not_lt_top_iff, Metric.eKuratowskiMeasure_lt_top_iff_isBounded]

/-- Subspace invariance of `Metric.eKuratowskiMeasure`: for any subset $E \subseteq X$ and
$C \subseteq E$, the extended Kuratowski measure of $C$ in the subspace $E$ coincides with that of
its ambient image in $X$. -/
theorem eKuratowskiMeasure_image_subtype_coe {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (C : Set E) :
    Metric.eKuratowskiMeasure (((↑) : E → X) '' C) = Metric.eKuratowskiMeasure C := by
  suffices hcov : ∀ (r : ℝ≥0) (n : ℕ),
      Metric.HasDiamCover (r : ℝ) (((↑) : E → X) '' C) n ↔ Metric.HasDiamCover (r : ℝ) C n by
    simp only [Metric.eKuratowskiMeasure_def, hcov]
  intro r n
  rw [Metric.hasDiamCover_iff, Metric.hasDiamCover_iff]
  constructor
  · rintro ⟨U, hU, hd⟩
    refine ⟨fun i ↦ ((↑) : E → X) ⁻¹' U i, fun x hx ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hU (mem_image_of_mem _ hx))
      exact mem_iUnion.mpr ⟨i, hi⟩
    · obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp (hd i).1
      refine ⟨Metric.isBounded_iff.mpr ⟨M, fun x hx y hy ↦ hM hx hy⟩,
        Metric.diam_le_of_forall_dist_le r.coe_nonneg fun x hx y hy ↦ ?_⟩
      exact (Metric.dist_le_diam_of_mem (hd i).1 hx hy).trans (hd i).2
  · rintro ⟨V, hV, hd⟩
    refine ⟨fun i ↦ ((↑) : E → X) '' V i, ?_, fun i ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hV hx)
      exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ hi⟩
    · obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp (hd i).1
      refine ⟨Metric.isBounded_iff.mpr ⟨M, ?_⟩,
        Metric.diam_le_of_forall_dist_le r.coe_nonneg ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact hM hx hy
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact (Metric.dist_le_diam_of_mem (hd i).1 hx hy).trans (hd i).2

/-- A correspondence $T : E \to \mathcal{P}(X)$ on a subset $E \subseteq X$ of a pseudometric
space is condensing if $\gamma(T(C)) < \gamma(C)$ for every $C \subseteq E$ with
$\gamma(C) > 0$. -/
def IsCondensingCorrespondence {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) : Prop :=
  ∀ C : Set E, 0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C) →
    Metric.eKuratowskiMeasure (SetValuedMap.image T C) <
      Metric.eKuratowskiMeasure (((↑) : E → X) '' C)

/-- Definitional unfolding of `IsCondensingCorrespondence`. -/
lemma isCondensingCorrespondence_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) :
    IsCondensingCorrespondence T =
      ∀ C : Set E, 0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C) →
        Metric.eKuratowskiMeasure (SetValuedMap.image T C) <
          Metric.eKuratowskiMeasure (((↑) : E → X) '' C) :=
  by rfl

@[simp, grind =]
lemma isCondensingCorrespondence_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} :
    IsCondensingCorrespondence T ↔
      ∀ C : Set E, 0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C) →
        Metric.eKuratowskiMeasure (SetValuedMap.image T C) <
          Metric.eKuratowskiMeasure (((↑) : E → X) '' C) :=
  by rfl

/-- A correspondence $T : E \to \mathcal{P}(X)$ on $E \subseteq X$ is countably condensing if
$T(E)$ is bounded and $\gamma(T(C)) < \gamma(C)$ for every countable bounded subset
$C \subseteq E$ with $\gamma(C) > 0$. -/
def IsCountablyCondensingCorrespondence {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) : Prop :=
  Bornology.IsBounded (SetValuedMap.image T Set.univ) ∧
    ∀ C : Set E, C.Countable → Bornology.IsBounded (((↑) : E → X) '' C) →
      0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C) →
      Metric.eKuratowskiMeasure (SetValuedMap.image T C) <
        Metric.eKuratowskiMeasure (((↑) : E → X) '' C)

/-- Definitional unfolding of `IsCountablyCondensingCorrespondence`. -/
lemma isCountablyCondensingCorrespondence_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) :
    IsCountablyCondensingCorrespondence T =
      (Bornology.IsBounded (SetValuedMap.image T Set.univ) ∧
        ∀ C : Set E, C.Countable → Bornology.IsBounded (((↑) : E → X) '' C) →
          0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C) →
          Metric.eKuratowskiMeasure (SetValuedMap.image T C) <
            Metric.eKuratowskiMeasure (((↑) : E → X) '' C)) :=
  by rfl

@[simp, grind =]
lemma isCountablyCondensingCorrespondence_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} :
    IsCountablyCondensingCorrespondence T ↔
      Bornology.IsBounded (SetValuedMap.image T Set.univ) ∧
        ∀ C : Set E, C.Countable → Bornology.IsBounded (((↑) : E → X) '' C) →
          0 < Metric.eKuratowskiMeasure (((↑) : E → X) '' C) →
          Metric.eKuratowskiMeasure (SetValuedMap.image T C) <
            Metric.eKuratowskiMeasure (((↑) : E → X) '' C) :=
  by rfl

/-- An operator $T : \Omega \to E \to \mathcal{P}(X)$ is condensing if $T(\omega, \cdot)$ is a
condensing correspondence for every $\omega \in \Omega$. -/
def IsCondensingRandomOperator {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : Ω → E → Set X) : Prop :=
  ∀ ω : Ω, IsCondensingCorrespondence (T ω)

/-- Definitional unfolding of `IsCondensingRandomOperator`. -/
lemma isCondensingRandomOperator_def {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : Ω → E → Set X) :
    IsCondensingRandomOperator T = ∀ ω : Ω, IsCondensingCorrespondence (T ω) :=
  by rfl

@[simp, grind =]
lemma isCondensingRandomOperator_iff {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : Ω → E → Set X} :
    IsCondensingRandomOperator T ↔ ∀ ω : Ω, IsCondensingCorrespondence (T ω) :=
  by rfl

end ExtendedKuratowskiAndCondensing

/-! ### Distance to image, Condition (A), and hemicompactness -/

section DistToImageAndHemicompact

/-- For a correspondence $T : E \to \mathcal{P}(X)$ on a subset $E \subseteq X$ of a pseudometric
space, `distToImage T x` is the distance $h_T(x) = d(x, T(x))$ from $x \in E$ to its image set
$T(x) \subseteq X$. -/
noncomputable def distToImage {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) (x : E) : ℝ :=
  Metric.infDist (x : X) (T x)

/-- Definitional unfolding of `distToImage`. -/
lemma distToImage_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) (x : E) :
    distToImage T x = Metric.infDist (x : X) (T x) :=
  by rfl

/-- The distance $h_T(x) = d(x, T(x))$ is always nonnegative. -/
lemma distToImage_nonneg {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) (x : E) :
    0 ≤ distToImage T x := by
  rw [distToImage_def]
  exact Metric.infDist_nonneg

/-- For every $y \in T(x)$, `distToImage T x ≤ dist (x : X) y`. -/
lemma distToImage_le_dist_of_mem {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} {x : E} {y : X} (hy : y ∈ T x) :
    distToImage T x ≤ dist (x : X) y := by
  rw [distToImage_def]
  exact Metric.infDist_le_dist_of_mem hy

/-- When $T(x)$ is nonempty, `distToImage T x = 0` when `(x : X) ∈ T x`. -/
lemma distToImage_zero_of_mem {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} {x : E} (hx : (x : X) ∈ T x) :
    distToImage T x = 0 := by
  rw [distToImage_def]
  exact Metric.infDist_zero_of_mem hx

/-- When $T(x)$ is nonempty, $h_T(x) < r$ if and only if there exists $y \in T(x)$ with
$d(x, y) < r$. -/
lemma distToImage_lt_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} {x : E} {r : ℝ} (hne : (T x).Nonempty) :
    distToImage T x < r ↔ ∃ y ∈ T x, dist (x : X) y < r := by
  rw [distToImage_def]
  exact Metric.infDist_lt_iff hne

/-- When $T(x)$ is nonempty, $h_T(x) = 0$ if and only if $x \in \overline{T(x)}$. -/
lemma distToImage_eq_zero_iff_mem_closure {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} {x : E} (hne : (T x).Nonempty) :
    distToImage T x = 0 ↔ (x : X) ∈ closure (T x) := by
  rw [distToImage_def]
  exact (Metric.mem_closure_iff_infDist_zero hne).symm

/-- When $T(x)$ is nonempty and closed, $h_T(x) = 0$ if and only if $x \in T(x)$. -/
lemma distToImage_eq_zero_iff_mem {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} {x : E} (hne : (T x).Nonempty) (hcl : IsClosed (T x)) :
    distToImage T x = 0 ↔ (x : X) ∈ T x := by
  rw [distToImage_def]
  exact (hcl.mem_iff_infDist_zero hne).symm

/-- If $T : \Omega \to E \to \mathcal{P}(X)$ is a random operator with nonempty values, then for
every $x \in E$ the scalar distance function $\omega \mapsto d(x, T(\omega, x))$ is measurable. -/
theorem IsRandomOperator.measurable_distToImage {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {E : Set X} {T : Ω → E → Set X}
    (hT : IsRandomOperator T) (hne : ∀ ω, HasNonemptyValues (T ω)) (x : E) :
    Measurable (fun ω ↦ distToImage (T ω) x) := by
  refine measurable_of_Iio fun r ↦ ?_
  have heq : (fun ω ↦ distToImage (T ω) x) ⁻¹' Set.Iio r =
      SetValuedMap.preimage (fun ω ↦ T ω x) (Metric.ball (x : X) r) := by
    ext ω
    simp only [mem_preimage, mem_Iio, distToImage_lt_iff (hasNonemptyValues_iff.mp (hne ω) x),
      SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, Metric.mem_ball, dist_comm]
  rw [heq]
  exact MeasureTheory.isEffrosMeasurable_iff.mp (isRandomOperator_iff.mp hT x)
    (Metric.ball (x : X) r) Metric.isOpen_ball

/-- A correspondence $T : E \to \mathcal{P}(X)$ satisfies Condition (A) if for every sequence
$(x_n)_{n \in \mathbb{N}}$ in $E$ and every closed nonempty subset $D \subseteq E$ with
$d(x_n, D) \to 0$ and $d(x_n, T(x_n)) \to 0$ as $n \to \infty$, there exists $x_0 \in D$ with
$x_0 \in T(x_0)$. -/
def SatisfiesConditionA {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) : Prop :=
  ∀ (x : ℕ → E) (D : Set E), IsClosed D → D.Nonempty →
    Tendsto (fun n ↦ Metric.infDist (x n) D) atTop (𝓝 0) →
    Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0) →
    ∃ x₀ ∈ D, (x₀ : X) ∈ T x₀

/-- Definitional unfolding of `SatisfiesConditionA`. -/
lemma satisfiesConditionA_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) :
    SatisfiesConditionA T =
      ∀ (x : ℕ → E) (D : Set E), IsClosed D → D.Nonempty →
        Tendsto (fun n ↦ Metric.infDist (x n) D) atTop (𝓝 0) →
        Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0) →
        ∃ x₀ ∈ D, (x₀ : X) ∈ T x₀ :=
  by rfl

@[simp, grind =]
lemma satisfiesConditionA_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} :
    SatisfiesConditionA T ↔
      ∀ (x : ℕ → E) (D : Set E), IsClosed D → D.Nonempty →
        Tendsto (fun n ↦ Metric.infDist (x n) D) atTop (𝓝 0) →
        Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0) →
        ∃ x₀ ∈ D, (x₀ : X) ∈ T x₀ :=
  by rfl

/-- A correspondence $T : E \to \mathcal{P}(X)$ is hemicompact if every sequence
$(x_n)_{n \in \mathbb{N}}$ in $E$ satisfying $d(x_n, T(x_n)) \to 0$ as $n \to \infty$ admits a
convergent subsequence in $E$. -/
def IsHemicompactCorrespondence {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) : Prop :=
  ∀ x : ℕ → E, Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0) →
    ∃ x₀ : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀)

/-- Definitional unfolding of `IsHemicompactCorrespondence`. -/
lemma isHemicompactCorrespondence_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) :
    IsHemicompactCorrespondence T =
      ∀ x : ℕ → E, Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0) →
        ∃ x₀ : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) :=
  by rfl

@[simp, grind =]
lemma isHemicompactCorrespondence_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} :
    IsHemicompactCorrespondence T ↔
      ∀ x : ℕ → E, Tendsto (fun n ↦ distToImage T (x n)) atTop (𝓝 0) →
        ∃ x₀ : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) :=
  by rfl

/-- Every continuous hemicompact single-valued map $f : E \to X$ into a metric space $X$
satisfies Condition (A) when viewed as the singleton correspondence $x \mapsto \{f(x)\}$. -/
theorem IsHemicompactCorrespondence.satisfiesConditionA_singleton_of_continuous
    {X : Type*} [MetricSpace X] {E : Set X} {f : E → X}
    (h_hemi : IsHemicompactCorrespondence (fun x ↦ {f x})) (hf : Continuous f) :
    SatisfiesConditionA (fun x ↦ {f x}) := by
  intro x D hD_closed hD_ne hD_tend hT_tend
  obtain ⟨x₀, φ, hφ_mono, hxφ⟩ := isHemicompactCorrespondence_iff.mp h_hemi x hT_tend
  have hD_zero : Metric.infDist x₀ D = 0 :=
    tendsto_nhds_unique
      (((Metric.continuous_infDist_pt D).tendsto x₀).comp hxφ)
      (hD_tend.comp hφ_mono.tendsto_atTop)
  have hx₀D : x₀ ∈ D := (hD_closed.mem_iff_infDist_zero hD_ne).mpr hD_zero
  have hdist_tend₁ :
      Tendsto (fun k ↦ dist (x (φ k) : X) (f (x (φ k)))) atTop (𝓝 (dist (x₀ : X) (f x₀))) :=
    (continuous_subtype_val.tendsto x₀ |>.comp hxφ).dist ((hf.tendsto x₀).comp hxφ)
  have hdist_tend₂ :
      Tendsto (fun k ↦ dist (x (φ k) : X) (f (x (φ k)))) atTop (𝓝 0) := by
    simpa [distToImage_def, Function.comp_def] using hT_tend.comp hφ_mono.tendsto_atTop
  have hfx₀ : (x₀ : X) = f x₀ :=
    dist_eq_zero.mp (tendsto_nhds_unique hdist_tend₁ hdist_tend₂)
  exact ⟨x₀, hx₀D, hfx₀⟩

end DistToImageAndHemicompact

/-! ### $\sigma$-generated topologies and $\mathcal{C}$-almost hemicompact operators -/

section SigmaGeneratedAndAlmostHemicompact

/-- The family of all nonempty closed subsets of a topological space $\alpha$. -/
def nonemptyClosedSubsets (α : Type*) [TopologicalSpace α] : Set (Set α) :=
  {C : Set α | IsClosed C ∧ C.Nonempty}

/-- Definitional unfolding of `nonemptyClosedSubsets`. -/
lemma nonemptyClosedSubsets_def (α : Type*) [TopologicalSpace α] :
    nonemptyClosedSubsets α = {C : Set α | IsClosed C ∧ C.Nonempty} :=
  by rfl

@[simp, grind =]
lemma mem_nonemptyClosedSubsets_iff {α : Type*} [TopologicalSpace α] {C : Set α} :
    C ∈ nonemptyClosedSubsets α ↔ IsClosed C ∧ C.Nonempty :=
  by rfl

/-- The topology of $\alpha$ is $\sigma$-generated by a family $\mathcal{C}$ of subsets of
$\alpha$ if every member of $\mathcal{C}$ is nonempty, every singleton $\{x\}$ belongs to
$\mathcal{C}$, and every nonempty open subset $A \subseteq \alpha$ can be written as a countable
union $A = \bigcup_{n \in \mathbb{N}} C_n$ of sets $C_n \in \mathcal{C}$. -/
def IsSigmaGeneratedBy {α : Type*} [TopologicalSpace α] (𝒞 : Set (Set α)) : Prop :=
  (∀ C ∈ 𝒞, C.Nonempty) ∧ (∀ x : α, ({x} : Set α) ∈ 𝒞) ∧
    ∀ A : Set α, IsOpen A → A.Nonempty → ∃ C : ℕ → Set α, (∀ n, C n ∈ 𝒞) ∧ A = ⋃ n, C n

/-- Definitional unfolding of `IsSigmaGeneratedBy`. -/
lemma isSigmaGeneratedBy_def {α : Type*} [TopologicalSpace α] (𝒞 : Set (Set α)) :
    IsSigmaGeneratedBy 𝒞 =
      ((∀ C ∈ 𝒞, C.Nonempty) ∧ (∀ x : α, ({x} : Set α) ∈ 𝒞) ∧
        ∀ A : Set α, IsOpen A → A.Nonempty → ∃ C : ℕ → Set α, (∀ n, C n ∈ 𝒞) ∧ A = ⋃ n, C n) :=
  by rfl

@[simp, grind =]
lemma isSigmaGeneratedBy_iff {α : Type*} [TopologicalSpace α] {𝒞 : Set (Set α)} :
    IsSigmaGeneratedBy 𝒞 ↔
      (∀ C ∈ 𝒞, C.Nonempty) ∧ (∀ x : α, ({x} : Set α) ∈ 𝒞) ∧
        ∀ A : Set α, IsOpen A → A.Nonempty → ∃ C : ℕ → Set α, (∀ n, C n ∈ 𝒞) ∧ A = ⋃ n, C n :=
  by rfl

/-- If the topology of $\alpha$ is $\sigma$-generated by $\mathcal{C}$ and $F^{-1}(C)$ is
measurable for every $C \in \mathcal{C}$, then $F : \Omega \to \mathcal{P}(\alpha)$ is lower
(Effros) measurable. -/
theorem IsSigmaGeneratedBy.isEffrosMeasurable_of_forall_preimage {Ω α : Type*}
    [MeasurableSpace Ω] [TopologicalSpace α] {𝒞 : Set (Set α)} (h𝒞 : IsSigmaGeneratedBy 𝒞)
    {F : Ω → Set α} (hF : ∀ C ∈ 𝒞, MeasurableSet (SetValuedMap.preimage F C)) :
    MeasureTheory.IsEffrosMeasurable F := by
  refine MeasureTheory.isEffrosMeasurable_iff.mpr fun U hU ↦ ?_
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · rw [SetValuedMap.preimage_empty]
    exact MeasurableSet.empty
  · obtain ⟨C, hC_mem, rfl⟩ := (isSigmaGeneratedBy_iff.mp h𝒞).2.2 U hU hUne
    rw [SetValuedMap.preimage_iUnion]
    exact MeasurableSet.iUnion fun n ↦ hF (C n) (hC_mem n)

private lemma exists_closedBall_dense_within_ball {α : Type*} [PseudoMetricSpace α]
    {d : ℕ → α} (hd : DenseRange d) {x : α} {ε : ℝ} (hε : 0 < ε) :
    ∃ m j : ℕ, x ∈ Metric.closedBall (d m) ((1 / 2 : ℝ) ^ j) ∧
      Metric.closedBall (d m) ((1 / 2 : ℝ) ^ j) ⊆ Metric.ball x ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  obtain ⟨m, hm⟩ := hd.exists_dist_lt x hpos
  refine ⟨m, j, Metric.mem_closedBall.mpr (by simpa [dist_comm] using hm.le), fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall] at hy
  rw [Metric.mem_ball]
  have htri : dist y x ≤ dist y (d m) + dist (d m) x := dist_triangle y (d m) x
  rw [dist_comm] at hm
  linarith

/-- In a separable metric space $\alpha$, the family of all closed balls of nonnegative radius
$\sigma$-generates the topology of $\alpha$. -/
theorem isSigmaGeneratedBy_closedBalls {α : Type*} [MetricSpace α] [SeparableSpace α] :
    IsSigmaGeneratedBy {B : Set α | ∃ (x : α) (r : ℝ), 0 ≤ r ∧ B = Metric.closedBall x r} := by
  rw [isSigmaGeneratedBy_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, r, hr, rfl⟩
    exact ⟨x, Metric.mem_closedBall_self hr⟩
  · intro x
    exact ⟨x, 0, le_rfl, Metric.closedBall_zero.symm⟩
  · rintro A hA ⟨a₀, ha₀⟩
    have : Nonempty α := ⟨a₀⟩
    let d : ℕ → α := denseSeq α
    have hd : DenseRange d := denseRange_denseSeq α
    classical
    let B : ℕ → Set α := fun n ↦
      Metric.closedBall (d (Nat.unpair n).1) ((1 / 2 : ℝ) ^ (Nat.unpair n).2)
    let C : ℕ → Set α := fun n ↦ if B n ⊆ A then B n else {a₀}
    refine ⟨C, fun n ↦ ?_, Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun n ↦ ?_)⟩
    · dsimp only [C]
      split_ifs
      · exact ⟨d (Nat.unpair n).1, (1 / 2 : ℝ) ^ (Nat.unpair n).2, by positivity, rfl⟩
      · exact ⟨a₀, 0, le_rfl, Metric.closedBall_zero.symm⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA x hx
      obtain ⟨m, j, _, hsub⟩ := exists_closedBall_dense_within_ball hd hε
      let n := Nat.pair m j
      have hBn : B n = Metric.closedBall (d m) ((1 / 2 : ℝ) ^ j) := by simp [B, n]
      have hBA : B n ⊆ A := hBn ▸ hsub.trans hball
      refine mem_iUnion.mpr ⟨n, ?_⟩
      dsimp only [C]
      split_ifs
      rwa [hBn]
    · dsimp only [C]
      split_ifs with hBA
      · exact hBA
      · exact singleton_subset_iff.mpr ha₀

/-- In any metric space $\alpha$, the family `nonemptyClosedSubsets α` of all nonempty closed
subsets $\sigma$-generates the topology of $\alpha$. -/
theorem isSigmaGeneratedBy_nonemptyClosedSubsets {α : Type*} [MetricSpace α] :
    IsSigmaGeneratedBy (nonemptyClosedSubsets α) := by
  rw [isSigmaGeneratedBy_iff]
  refine ⟨fun _ hC ↦ (mem_nonemptyClosedSubsets_iff.mp hC).2,
    fun x ↦ mem_nonemptyClosedSubsets_iff.mpr ⟨isClosed_singleton, singleton_nonempty x⟩, ?_⟩
  rintro A hA ⟨a₀, ha₀⟩
  obtain ⟨F, hF_closed, hF_sub, hF_union, -⟩ := hA.exists_iUnion_isClosed
  refine ⟨fun n ↦ F n ∪ {a₀}, fun n ↦ mem_nonemptyClosedSubsets_iff.mpr
    ⟨(hF_closed n).union isClosed_singleton, ⟨a₀, Or.inr rfl⟩⟩, Subset.antisymm ?_ ?_⟩
  · rw [← hF_union]
    exact iUnion_mono fun n ↦ subset_union_left
  · exact iUnion_subset fun n ↦ union_subset (hF_sub n) (singleton_subset_iff.mpr ha₀)

/-- In any locally compact separable metric space $\alpha$, the family of all nonempty compact
subsets $\sigma$-generates the topology of $\alpha$. -/
theorem isSigmaGeneratedBy_nonemptyCompacts {α : Type*} [MetricSpace α] [SeparableSpace α]
    [WeaklyLocallyCompactSpace α] :
    IsSigmaGeneratedBy {K : Set α | IsCompact K ∧ K.Nonempty} := by
  rw [isSigmaGeneratedBy_iff]
  refine ⟨fun _ hK ↦ hK.2, fun x ↦ ⟨isCompact_singleton, singleton_nonempty x⟩, ?_⟩
  rintro A hA ⟨a₀, ha₀⟩
  have : Nonempty α := ⟨a₀⟩
  let d : ℕ → α := denseSeq α
  have hd : DenseRange d := denseRange_denseSeq α
  classical
  let B : ℕ → Set α := fun n ↦
    Metric.closedBall (d (Nat.unpair n).1) ((1 / 2 : ℝ) ^ (Nat.unpair n).2)
  let C : ℕ → Set α := fun n ↦ if IsCompact (B n) ∧ B n ⊆ A then B n else {a₀}
  refine ⟨C, fun n ↦ ?_, Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun n ↦ ?_)⟩
  · dsimp only [C]
    split_ifs with h
    · exact ⟨h.1, d (Nat.unpair n).1, Metric.mem_closedBall_self (by positivity)⟩
    · exact ⟨isCompact_singleton, singleton_nonempty a₀⟩
  · obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hK_nhds (hA.mem_nhds hx))
    obtain ⟨m, j, _, hsub⟩ := exists_closedBall_dense_within_ball hd hε
    let n := Nat.pair m j
    have hBn : B n = Metric.closedBall (d m) ((1 / 2 : ℝ) ^ j) := by simp [B, n]
    have hB_sub : B n ⊆ K ∩ A := hBn ▸ hsub.trans hball
    have hB_comp : IsCompact (B n) :=
      hK_comp.of_isClosed_subset
        (hBn ▸ Metric.isClosed_closedBall) (hB_sub.trans inter_subset_left)
    have hBA : B n ⊆ A := hB_sub.trans inter_subset_right
    refine mem_iUnion.mpr ⟨n, ?_⟩
    dsimp only [C]
    split_ifs with h
    · rwa [hBn]
    · exact absurd ⟨hB_comp, hBA⟩ h
  · dsimp only [C]
    split_ifs with h
    · exact h.2
    · exact singleton_subset_iff.mpr ha₀

/-- A correspondence $T : E \to \mathcal{P}(X)$ on $E \subseteq X$ is $\mathcal{C}$-almost
hemicompact if the topology of $E$ is $\sigma$-generated by $\mathcal{C}$ and for every sequence
$(x_n)_{n \in \mathbb{N}}$ in $E$ and $C \in \mathcal{C}$ with
$d(x_n, C) + d(x_n, T(x_n)) \to 0$ as $n \to \infty$, there exists $x_0 \in C$ with
$d(x_0, T(x_0)) = 0$. -/
def IsAlmostHemicompact {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (𝒞 : Set (Set E)) (T : E → Set X) : Prop :=
  IsSigmaGeneratedBy 𝒞 ∧
    ∀ (x : ℕ → E) (C : Set E), C ∈ 𝒞 →
      Tendsto (fun n ↦ Metric.infDist (x n) C + distToImage T (x n)) atTop (𝓝 0) →
      ∃ x₀ ∈ C, distToImage T x₀ = 0

/-- Definitional unfolding of `IsAlmostHemicompact`. -/
lemma isAlmostHemicompact_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (𝒞 : Set (Set E)) (T : E → Set X) :
    IsAlmostHemicompact 𝒞 T =
      (IsSigmaGeneratedBy 𝒞 ∧
        ∀ (x : ℕ → E) (C : Set E), C ∈ 𝒞 →
          Tendsto (fun n ↦ Metric.infDist (x n) C + distToImage T (x n)) atTop (𝓝 0) →
          ∃ x₀ ∈ C, distToImage T x₀ = 0) :=
  by rfl

@[simp, grind =]
lemma isAlmostHemicompact_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {𝒞 : Set (Set E)} {T : E → Set X} :
    IsAlmostHemicompact 𝒞 T ↔
      IsSigmaGeneratedBy 𝒞 ∧
        ∀ (x : ℕ → E) (C : Set E), C ∈ 𝒞 →
          Tendsto (fun n ↦ Metric.infDist (x n) C + distToImage T (x n)) atTop (𝓝 0) →
          ∃ x₀ ∈ C, distToImage T x₀ = 0 :=
  by rfl

/-- An operator $T : \Omega \to E \to \mathcal{P}(X)$ is $\mathcal{C}$-almost hemicompact if
$T(\omega, \cdot)$ is $\mathcal{C}$-almost hemicompact for every $\omega \in \Omega$. -/
def IsAlmostHemicompactRandomOperator {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (𝒞 : Set (Set E)) (T : Ω → E → Set X) : Prop :=
  ∀ ω : Ω, IsAlmostHemicompact 𝒞 (T ω)

/-- Definitional unfolding of `IsAlmostHemicompactRandomOperator`. -/
lemma isAlmostHemicompactRandomOperator_def {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (𝒞 : Set (Set E)) (T : Ω → E → Set X) :
    IsAlmostHemicompactRandomOperator 𝒞 T = ∀ ω : Ω, IsAlmostHemicompact 𝒞 (T ω) :=
  by rfl

@[simp, grind =]
lemma isAlmostHemicompactRandomOperator_iff {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    {𝒞 : Set (Set E)} {T : Ω → E → Set X} :
    IsAlmostHemicompactRandomOperator 𝒞 T ↔ ∀ ω : Ω, IsAlmostHemicompact 𝒞 (T ω) :=
  by rfl

/-- An operator $T : \Omega \to \alpha \to \mathcal{P}(\beta)$ between topological spaces is
pointwise lower semicontinuous (lower hemicontinuous) if $T(\omega, \cdot)$ is lower
hemicontinuous for every $\omega \in \Omega$. -/
def IsLowerSemicontinuousRandomOperator {Ω α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (T : Ω → α → Set β) : Prop :=
  ∀ ω : Ω, LowerHemicontinuous (T ω)

/-- Definitional unfolding of `IsLowerSemicontinuousRandomOperator`. -/
lemma isLowerSemicontinuousRandomOperator_def {Ω α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (T : Ω → α → Set β) :
    IsLowerSemicontinuousRandomOperator T = ∀ ω : Ω, LowerHemicontinuous (T ω) :=
  by rfl

@[simp, grind =]
lemma isLowerSemicontinuousRandomOperator_iff {Ω α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {T : Ω → α → Set β} :
    IsLowerSemicontinuousRandomOperator T ↔ ∀ ω : Ω, LowerHemicontinuous (T ω) :=
  by rfl

/-- A correspondence $T : E \to \mathcal{P}(X)$ satisfies local diagonal separation if for every
$x_0 \in E$ with $x_0 \notin T(x_0)$, there exists $r > 0$ such that
$x_0 \notin B(T(x); r) \cap B(x, r)$ in $X$ for every $x \in E$ with $d(x, x_0) < r$. -/
def HasLocalDiagSeparation {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) : Prop :=
  ∀ x₀ : E, (x₀ : X) ∉ T x₀ →
    ∃ r > 0, ∀ x : E, dist x x₀ < r →
      (x₀ : X) ∉ Metric.thickening r (T x) ∩ Metric.ball (x : X) r

/-- Definitional unfolding of `HasLocalDiagSeparation`. -/
lemma hasLocalDiagSeparation_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) :
    HasLocalDiagSeparation T =
      ∀ x₀ : E, (x₀ : X) ∉ T x₀ →
        ∃ r > 0, ∀ x : E, dist x x₀ < r →
          (x₀ : X) ∉ Metric.thickening r (T x) ∩ Metric.ball (x : X) r :=
  by rfl

@[simp, grind =]
lemma hasLocalDiagSeparation_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} :
    HasLocalDiagSeparation T ↔
      ∀ x₀ : E, (x₀ : X) ∉ T x₀ →
        ∃ r > 0, ∀ x : E, dist x x₀ < r →
          (x₀ : X) ∉ Metric.thickening r (T x) ∩ Metric.ball (x : X) r :=
  by rfl

end SigmaGeneratedAndAlmostHemicompact

/-! ### Fixed-point set, Condition (*), and Condition $\alpha$ -/

section FixedPointsAndConditions

/-- The fixed-point set $\mathrm{Fix}(T) = \{x \in E \mid x \in T(x)\}$ of a correspondence
$T : E \to \mathcal{P}(X)$ on $E \subseteq X$. -/
def fixedPointSet {X : Type*} {E : Set X} (T : E → Set X) : Set E :=
  {x : E | (x : X) ∈ T x}

/-- Definitional unfolding of `fixedPointSet`. -/
lemma fixedPointSet_def {X : Type*} {E : Set X} (T : E → Set X) :
    fixedPointSet T = {x : E | (x : X) ∈ T x} :=
  by rfl

@[simp, grind =]
lemma mem_fixedPointSet_iff {X : Type*} {E : Set X} {T : E → Set X} {x : E} :
    x ∈ fixedPointSet T ↔ (x : X) ∈ T x :=
  by rfl

/-- If $T : E \to \mathcal{P}(X)$ is $\mathcal{C}$-almost hemicompact and has nonempty closed
values, then its fixed-point set $\mathrm{Fix}(T)$ is closed in $E$. -/
theorem IsAlmostHemicompact.isClosed_fixedPointSet {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {𝒞 : Set (Set E)} {T : E → Set X}
    (h_almost : IsAlmostHemicompact 𝒞 T) (h_ne : HasNonemptyValues T)
    (h_closed : HasClosedValues T) :
    IsClosed (fixedPointSet T) := by
  refine IsSeqClosed.isClosed fun x z hx_mem hxz ↦ ?_
  have hdist_z : Tendsto (fun n ↦ Metric.infDist (x n) ({z} : Set E)) atTop (𝓝 0) := by
    simpa only [Metric.infDist_singleton] using tendsto_iff_dist_tendsto_zero.mp hxz
  have hdist_T : ∀ n, distToImage T (x n) = 0 := fun n ↦
    distToImage_zero_of_mem (mem_fixedPointSet_iff.mp (hx_mem n))
  have hsum : Tendsto (fun n ↦ Metric.infDist (x n) ({z} : Set E) + distToImage T (x n))
      atTop (𝓝 0) := by
    simpa [hdist_T] using hdist_z
  have h_almost' := isAlmostHemicompact_iff.mp h_almost
  obtain ⟨x₀, hx₀_eq, hx₀_zero⟩ :=
    h_almost'.2 x {z} ((isSigmaGeneratedBy_iff.mp h_almost'.1).2.1 z) hsum
  rw [mem_singleton_iff] at hx₀_eq
  subst hx₀_eq
  exact mem_fixedPointSet_iff.mpr
    ((distToImage_eq_zero_iff_mem (hasNonemptyValues_iff.mp h_ne x₀)
      (hasClosedValues_iff.mp h_closed x₀)).mp hx₀_zero)

/-- Relative to a subset $Z \subseteq E$, a correspondence $T : E \to \mathcal{P}(X)$ satisfies
Condition (*) if for every nonempty closed subset $C \subseteq E$ meeting $\mathrm{Fix}(T)$, there
exists a sequence $(w_k)_{k \in \mathbb{N}}$ in $Z$ such that $d(w_k, C) < 1 / k$ and
$d(w_k, T(w_k)) < 1 / k$ for every positive integer $k > 0$. -/
def SatisfiesConditionStar {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (Z : Set E) (T : E → Set X) : Prop :=
  ∀ C ∈ nonemptyClosedSubsets E, (C ∩ fixedPointSet T).Nonempty →
    ∃ w : ℕ → E, (∀ k, w k ∈ Z) ∧
      ∀ k : ℕ, 0 < k → Metric.infDist (w k) C < 1 / (k : ℝ) ∧ distToImage T (w k) < 1 / (k : ℝ)

/-- Definitional unfolding of `SatisfiesConditionStar`. -/
lemma satisfiesConditionStar_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (Z : Set E) (T : E → Set X) :
    SatisfiesConditionStar Z T =
      ∀ C ∈ nonemptyClosedSubsets E, (C ∩ fixedPointSet T).Nonempty →
        ∃ w : ℕ → E, (∀ k, w k ∈ Z) ∧
          ∀ k : ℕ, 0 < k →
            Metric.infDist (w k) C < 1 / (k : ℝ) ∧ distToImage T (w k) < 1 / (k : ℝ) :=
  by rfl

@[simp, grind =]
lemma satisfiesConditionStar_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {Z : Set E} {T : E → Set X} :
    SatisfiesConditionStar Z T ↔
      ∀ C ∈ nonemptyClosedSubsets E, (C ∩ fixedPointSet T).Nonempty →
        ∃ w : ℕ → E, (∀ k, w k ∈ Z) ∧
          ∀ k : ℕ, 0 < k →
            Metric.infDist (w k) C < 1 / (k : ℝ) ∧ distToImage T (w k) < 1 / (k : ℝ) :=
  by rfl

/-- An operator $T : \Omega \to E \to \mathcal{P}(X)$ satisfies Condition (*) relative to
$Z \subseteq E$ if $T(\omega, \cdot)$ satisfies Condition (*) relative to $Z$ for every
$\omega \in \Omega$. -/
def SatisfiesConditionStarRandomOperator {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (Z : Set E) (T : Ω → E → Set X) : Prop :=
  ∀ ω : Ω, SatisfiesConditionStar Z (T ω)

/-- Definitional unfolding of `SatisfiesConditionStarRandomOperator`. -/
lemma satisfiesConditionStarRandomOperator_def {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (Z : Set E) (T : Ω → E → Set X) :
    SatisfiesConditionStarRandomOperator Z T = ∀ ω : Ω, SatisfiesConditionStar Z (T ω) :=
  by rfl

@[simp, grind =]
lemma satisfiesConditionStarRandomOperator_iff {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    {Z : Set E} {T : Ω → E → Set X} :
    SatisfiesConditionStarRandomOperator Z T ↔ ∀ ω : Ω, SatisfiesConditionStar Z (T ω) :=
  by rfl

/-- A correspondence $T : E \to \mathcal{P}(X)$ satisfies Condition $\alpha$ if for every
$x_0 \in E$ with $x_0 \in T(x_0)$ and every $\varepsilon > 0$, there exists an open neighborhood
$U \subseteq E$ of $x_0$ such that $x_0 \in B(T(x); \varepsilon)$ for every $x \in U$. -/
def SatisfiesConditionAlpha {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) : Prop :=
  ∀ x₀ : E, (x₀ : X) ∈ T x₀ →
    ∀ ε > 0, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, (x₀ : X) ∈ Metric.thickening ε (T x)

/-- Definitional unfolding of `SatisfiesConditionAlpha`. -/
lemma satisfiesConditionAlpha_def {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : E → Set X) :
    SatisfiesConditionAlpha T =
      ∀ x₀ : E, (x₀ : X) ∈ T x₀ →
        ∀ ε > 0, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
          ∀ x ∈ U, (x₀ : X) ∈ Metric.thickening ε (T x) :=
  by rfl

@[simp, grind =]
lemma satisfiesConditionAlpha_iff {X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : E → Set X} :
    SatisfiesConditionAlpha T ↔
      ∀ x₀ : E, (x₀ : X) ∈ T x₀ →
        ∀ ε > 0, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
          ∀ x ∈ U, (x₀ : X) ∈ Metric.thickening ε (T x) :=
  by rfl

/-- An operator $T : \Omega \to E \to \mathcal{P}(X)$ satisfies Condition $\alpha$ if
$T(\omega, \cdot)$ satisfies Condition $\alpha$ for every $\omega \in \Omega$. -/
def SatisfiesConditionAlphaRandomOperator {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : Ω → E → Set X) : Prop :=
  ∀ ω : Ω, SatisfiesConditionAlpha (T ω)

/-- Definitional unfolding of `SatisfiesConditionAlphaRandomOperator`. -/
lemma satisfiesConditionAlphaRandomOperator_def {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    (T : Ω → E → Set X) :
    SatisfiesConditionAlphaRandomOperator T = ∀ ω : Ω, SatisfiesConditionAlpha (T ω) :=
  by rfl

@[simp, grind =]
lemma satisfiesConditionAlphaRandomOperator_iff {Ω X : Type*} [PseudoMetricSpace X] {E : Set X}
    {T : Ω → E → Set X} :
    SatisfiesConditionAlphaRandomOperator T ↔ ∀ ω : Ω, SatisfiesConditionAlpha (T ω) :=
  by rfl

end FixedPointsAndConditions

end Papers.arxiv_1507_02950
