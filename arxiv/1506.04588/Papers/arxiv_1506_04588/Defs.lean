module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanqin Bai, Renli Liang, and Zhouwang Yang, "Splitting and successively solving augmented
Lagrangian method for optimization with semicontinuous variables and cardinality constraint",
arXiv:1506.04588 (v1), https://arxiv.org/abs/1506.04588v1. Original paper copyright (c) 2015 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Semicontinuous Cardinality-Constrained Optimization Definitions and Reformulations

Foundational definitions, feasible-set geometry, stationarity predicates, augmented Lagrangian
splitting reformulations, and portfolio and compressed-sensing application models for optimization
with semicontinuous variables and a cardinality constraint (`arXiv:1506.04588v1`).

## Main declarations

- `Papers.arxiv_1506_04588.semicontInterval`, `Papers.arxiv_1506_04588.supportFinset`,
  `Papers.arxiv_1506_04588.l0Norm_eq_card_supportFinset`,
  `Papers.arxiv_1506_04588.semicontCardSet`,
  `Papers.arxiv_1506_04588.probFeasibleSet`, `Papers.arxiv_1506_04588.fixedSupportBox`,
  `Papers.arxiv_1506_04588.fixedSupportFeasibleSet`,
  `Papers.arxiv_1506_04588.restrictSubvec`, `Papers.arxiv_1506_04588.extendSubvec`,
  `Papers.arxiv_1506_04588.hadamardMul`, `Papers.arxiv_1506_04588.hadamardSq`.
- `Papers.arxiv_1506_04588.activeUpperFinset`,
  `Papers.arxiv_1506_04588.activeLowerFinset`, `Papers.arxiv_1506_04588.robinsonSet`,
  `Papers.arxiv_1506_04588.SatisfiesRobinsonCQ`,
  `Papers.arxiv_1506_04588.IsStationaryMultiplier`,
  `Papers.arxiv_1506_04588.SatisfiesStationaryCond`,
  `Papers.arxiv_1506_04588.zero_mem_vadd_innerFrechetNormalCone_iff`.
- `Papers.arxiv_1506_04588.splitFeasibleSet`,
  `Papers.arxiv_1506_04588.splitAugLagrangian`, `Papers.arxiv_1506_04588.proxCenter`,
  `Papers.arxiv_1506_04588.splitAugLagrangian_eq_proxCenter`,
  `Papers.arxiv_1506_04588.sqCoordDist`,
  `Papers.arxiv_1506_04588.isMinOn_splitAugLagrangian_snd_iff_sqCoordDist`,
  `Papers.arxiv_1506_04588.mipFeasibleSet`, `Papers.arxiv_1506_04588.ilpFeasibleSet`,
  `Papers.arxiv_1506_04588.ilpObj`.
- `Papers.arxiv_1506_04588.covQuadObj`,
  `Papers.arxiv_1506_04588.portfolioConstraintSet`,
  `Papers.arxiv_1506_04588.spFeasibleSet`, `Papers.arxiv_1506_04588.csObj`,
  `Papers.arxiv_1506_04588.ncsFeasibleSet`, `Papers.arxiv_1506_04588.ncsbFeasibleSet`,
  `Papers.arxiv_1506_04588.diagQuad`, `Papers.arxiv_1506_04588.pnsConstraintSet`,
  `Papers.arxiv_1506_04588.pnsBoxConstraintSet`, `Papers.arxiv_1506_04588.qcqpObj`,
  `Papers.arxiv_1506_04588.mip0FeasibleSet`.

## Source correspondence

Corresponds to `arXiv:1506.04588v1`:
- Section 1 and Subsection 1.1: `semicontInterval`, `supportFinset`, `EuclideanSpace.l0Norm`
  (`l0Norm_eq_card_supportFinset`), `probFeasibleSet`, `restrictSubvec`, `extendSubvec`,
  `hadamardMul`, `hadamardSq`.
- Section 2: `covQuadObj`, `portfolioConstraintSet`, `spFeasibleSet`, `csObj`, `ncsFeasibleSet`,
  `ncsbFeasibleSet`, `ncsbFeasibleSet_eq_semicontCardSet_zero`.
- Section 3 (Theorem 3.1, Equations (3.1)–(3.2)): `activeUpperFinset`, `activeLowerFinset`,
  `robinsonSet`, `SatisfiesRobinsonCQ`, `IsStationaryMultiplier`, `SatisfiesStationaryCond`,
  `fixedSupportBox`, `fixedSupportFeasibleSet`,
  `isLocalMinOn_fixedSupportFeasibleSet_of_probFeasibleSet`.
- Section 4 (Equations (4.1)–(4.3)): `semicontCardSet`, `splitFeasibleSet`,
  `isMinOn_splitFeasibleSet_iff`, `splitAugLagrangian`, `proxCenter`,
  `splitAugLagrangian_eq_proxCenter`, `sqCoordDist`,
  `isMinOn_splitAugLagrangian_snd_iff_sqCoordDist`, `mipFeasibleSet`, `fst_image_mipFeasibleSet`,
  `ilpFeasibleSet`, `ilpFeasibleSet_eq_binary_of_ge`, `ilpObj`.
- Subsection 5.1: `diagQuad`, `pnsConstraintSet`, `pnsBoxConstraintSet`,
  `probFeasibleSet_pnsBoxConstraintSet_eq`, `qcqpObj`, `splitAugLagrangian_covQuadObj_eq_qcqpObj`,
  `mip0FeasibleSet`, `fst_image_mip0FeasibleSet`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1506_04588

open Set Filter
open Optimization (IsBinary isBinary_zero isBinary_one)
open scoped Topology BigOperators Matrix InnerProductSpace RealInnerProductSpace Gradient Pointwise

/-! ### 1. Semicontinuous Intervals, Support, $\ell_0$ Cardinality, and Problem `(P)` -/

section SemicontinuousScalar

/-- The semicontinuous scalar domain `{0} ∪ [a, b]`. -/
def semicontInterval (a b : ℝ) : Set ℝ := {0} ∪ Set.Icc a b
lemma semicontInterval_def (a b : ℝ) : semicontInterval a b = {0} ∪ Set.Icc a b := rfl
@[simp, grind =] lemma mem_semicontInterval_iff {a b t : ℝ} :
    t ∈ semicontInterval a b ↔ t = 0 ∨ a ≤ t ∧ t ≤ b := by simp [semicontInterval_def]
/-- Zero belongs to every semicontinuous interval `semicontInterval a b`. -/
lemma zero_mem_semicontInterval (a b : ℝ) : (0 : ℝ) ∈ semicontInterval a b := Or.inl rfl
/-- Any nonzero point in `semicontInterval a b` lies in `Set.Icc a b`. -/
theorem mem_Icc_of_mem_semicontInterval_of_ne_zero {a b t : ℝ}
    (ht : t ∈ semicontInterval a b) (hne : t ≠ 0) : t ∈ Set.Icc a b :=
  (mem_semicontInterval_iff.mp ht).resolve_left hne
/-- Every point of `Set.Icc a b` belongs to `semicontInterval a b`. -/
theorem mem_semicontInterval_of_mem_Icc {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    t ∈ semicontInterval a b := Or.inr ht
/-- The semicontinuous domain `semicontInterval a b` is closed in `ℝ`. -/
theorem isClosed_semicontInterval (a b : ℝ) : IsClosed (semicontInterval a b) :=
  isClosed_singleton.union isClosed_Icc
/-- The semicontinuous domain `semicontInterval a b` is compact in `ℝ`. -/
theorem isCompact_semicontInterval (a b : ℝ) : IsCompact (semicontInterval a b) :=
  isCompact_singleton.union isCompact_Icc
/-- When `0 ≤ a` and `0 ≤ b`, `semicontInterval a b` is contained in `[0, b]`. -/
theorem semicontInterval_subset_Icc_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    semicontInterval a b ⊆ Set.Icc 0 b := fun _ ht ↦
  (mem_semicontInterval_iff.mp ht).elim (fun h0 ↦ ⟨h0.ge, h0 ▸ hb⟩) fun h ↦ ⟨ha.trans h.1, h.2⟩
/-- When `0 ≤ b`, `semicontInterval 0 b` coincides with `Set.Icc 0 b`. -/
theorem semicontInterval_zero_left {b : ℝ} (hb : 0 ≤ b) : semicontInterval 0 b = Set.Icc 0 b := by
  ext t; simp only [mem_semicontInterval_iff, mem_Icc]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ hb⟩) id, Or.inr⟩

end SemicontinuousScalar

section SupportAndFeasibility

variable {n : ℕ}

private lemma contDiff_eucl_coord {k : WithTop ℕ∞} (i : Fin n) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
private lemma continuous_eucl_coord (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous

/-- Coordinate support `{i : Fin n | x i ≠ 0}` of a Euclidean vector `x`. -/
def supportFinset (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i ≠ 0)
lemma supportFinset_def (x : EuclideanSpace ℝ (Fin n)) :
    supportFinset x = Finset.univ.filter (fun i ↦ x i ≠ 0) := rfl
@[simp, grind =] lemma mem_supportFinset_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ supportFinset x ↔ x i ≠ 0 := by simp [supportFinset_def]
@[simp] lemma supportFinset_zero : supportFinset (0 : EuclideanSpace ℝ (Fin n)) = ∅ := by
  ext i; simp
lemma notMem_supportFinset_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∉ supportFinset x ↔ x i = 0 := by simp
/-- If `x` vanishes outside `J`, then `supportFinset x ⊆ J`. -/
theorem supportFinset_subset_of_eq_zero_outside {x : EuclideanSpace ℝ (Fin n)}
    {J : Finset (Fin n)} (h : ∀ j ∉ J, x j = 0) : supportFinset x ⊆ J := fun i hi ↦ by
  by_contra hiJ; exact mem_supportFinset_iff.mp hi (h i hiJ)
/-- Along `u k → x`, every index in `supportFinset x` eventually lies in `supportFinset (u k)`. -/
theorem eventually_supportFinset_subset_of_tendsto {u : ℕ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ k in atTop, supportFinset x ⊆ supportFinset (u k) := by
  have hcoord : ∀ i ∈ supportFinset x, ∀ᶠ k in atTop, i ∈ supportFinset (u k) := fun i hi ↦ by
    filter_upwards [(((continuous_eucl_coord i).tendsto x).comp hu).eventually_ne
      (mem_supportFinset_iff.mp hi)] with k hk using mem_supportFinset_iff.mpr hk
  rw [← Finset.eventually_all] at hcoord
  filter_upwards [hcoord] with k hk i hi using hk i hi
/-- The canonical $\ell_0$ quasi-norm `EuclideanSpace.l0Norm x` equals `(supportFinset x).card`. -/
theorem l0Norm_eq_card_supportFinset (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm x = (supportFinset x).card := by
  rw [EuclideanSpace.l0Norm_def, supportFinset_def]
/-- The sublevel set `{x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x ≤ K}` is closed. -/
theorem isClosed_setOf_l0Norm_le (K : ℕ) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x ≤ K} := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  obtain ⟨k, hk⟩ := (eventually_supportFinset_subset_of_tendsto hlim).exists
  change EuclideanSpace.l0Norm x ≤ K
  rw [l0Norm_eq_card_supportFinset]
  exact (Finset.card_le_card hk).trans ((l0Norm_eq_card_supportFinset (u k)).symm.le.trans (hu k))
/-- Semicontinuous cardinality-constrained set
`Y = {y | EuclideanSpace.l0Norm y ≤ K ∧ ∀ i, y i ∈ semicontInterval (a i) (b i)}`. -/
def semicontCardSet (a b : Fin n → ℝ) (K : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | EuclideanSpace.l0Norm y ≤ K ∧ ∀ i, y i ∈ semicontInterval (a i) (b i)}
lemma semicontCardSet_def (a b : Fin n → ℝ) (K : ℕ) : semicontCardSet a b K =
    {y | EuclideanSpace.l0Norm y ≤ K ∧ ∀ i, y i ∈ semicontInterval (a i) (b i)} := rfl
@[simp, grind =] lemma mem_semicontCardSet_iff {a b : Fin n → ℝ} {K : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} : y ∈ semicontCardSet a b K ↔
      EuclideanSpace.l0Norm y ≤ K ∧ ∀ i, y i ∈ semicontInterval (a i) (b i) := Iff.rfl
/-- The zero vector belongs to `semicontCardSet a b K`. -/
lemma zero_mem_semicontCardSet (a b : Fin n → ℝ) (K : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ semicontCardSet a b K :=
  ⟨by simp, fun i ↦ zero_mem_semicontInterval (a i) (b i)⟩
/-- The semicontinuous cardinality-constrained set `semicontCardSet a b K` is closed. -/
theorem isClosed_semicontCardSet (a b : Fin n → ℝ) (K : ℕ) : IsClosed (semicontCardSet a b K) := by
  have heq : semicontCardSet a b K = {y | EuclideanSpace.l0Norm y ≤ K} ∩
      ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) ⁻¹' semicontInterval (a i) (b i) := by
    ext y; simp [semicontCardSet_def]
  rw [heq]; exact (isClosed_setOf_l0Norm_le K).inter (isClosed_iInter fun i ↦
    (isClosed_semicontInterval (a i) (b i)).preimage (continuous_eucl_coord i))
/-- The semicontinuous cardinality-constrained set `semicontCardSet a b K` is compact. -/
theorem isCompact_semicontCardSet (a b : Fin n → ℝ) (K : ℕ) :
    IsCompact (semicontCardSet a b K) := by
  have hB : IsCompact (Set.univ.pi fun i ↦ semicontInterval (a i) (b i)) :=
    isCompact_univ_pi fun i ↦ isCompact_semicontInterval (a i) (b i)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  refine (hB.image e.continuous).of_isClosed_subset (isClosed_semicontCardSet a b K) fun y hy ↦ ?_
  exact ⟨WithLp.ofLp y, fun i _ ↦ hy.2 i, by ext i; rfl⟩
/-- The semicontinuous cardinality-constrained set `semicontCardSet a b K` is bounded. -/
theorem isBounded_semicontCardSet (a b : Fin n → ℝ) (K : ℕ) :
    Bornology.IsBounded (semicontCardSet a b K) := (isCompact_semicontCardSet a b K).isBounded

/-- Feasible set `X ∩ semicontCardSet a b K` of problem `(P)`. -/
def probFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) := X ∩ semicontCardSet a b K
lemma probFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (K : ℕ) :
    probFeasibleSet X a b K = X ∩ semicontCardSet a b K := rfl
@[simp, grind =] lemma mem_probFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ probFeasibleSet X a b K ↔ x ∈ X ∧ x ∈ semicontCardSet a b K := Iff.rfl
/-- If `X` is closed, then `probFeasibleSet X a b K` is closed. -/
theorem isClosed_probFeasibleSet {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (a b : Fin n → ℝ) (K : ℕ) : IsClosed (probFeasibleSet X a b K) :=
  hX.inter (isClosed_semicontCardSet a b K)
/-- Support-partition characterization of feasibility in `probFeasibleSet X a b K`. -/
theorem mem_probFeasibleSet_iff_support {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} : x ∈ probFeasibleSet X a b K ↔
      x ∈ X ∧ (∀ i ∈ supportFinset x, a i ≤ x i ∧ x i ≤ b i) ∧
        (∀ i ∉ supportFinset x, x i = 0) ∧ (supportFinset x).card ≤ K := by
  rw [mem_probFeasibleSet_iff, mem_semicontCardSet_iff, l0Norm_eq_card_supportFinset]
  refine ⟨fun ⟨hxX, hcard, hsemi⟩ ↦ ⟨hxX, fun i hi ↦ mem_Icc_of_mem_semicontInterval_of_ne_zero
    (hsemi i) (mem_supportFinset_iff.mp hi), fun i hi ↦ notMem_supportFinset_iff.mp hi, hcard⟩, ?_⟩
  rintro ⟨hxX, hbox, hzero, hcard⟩; refine ⟨hxX, hcard, fun i ↦ ?_⟩
  by_cases hi : i ∈ supportFinset x
  · exact mem_semicontInterval_of_mem_Icc (hbox i hi)
  · rw [hzero i hi]; exact zero_mem_semicontInterval (a i) (b i)

/-- Fixed-support box-and-zero set `{x | (∀ i ∈ J, a i ≤ x i ∧ x i ≤ b i) ∧ ∀ j ∉ J, x j = 0}`. -/
def fixedSupportBox (a b : Fin n → ℝ) (J : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i ∈ J, a i ≤ x i ∧ x i ≤ b i) ∧ ∀ j ∉ J, x j = 0}
lemma fixedSupportBox_def (a b : Fin n → ℝ) (J : Finset (Fin n)) :
    fixedSupportBox a b J = {x | (∀ i ∈ J, a i ≤ x i ∧ x i ≤ b i) ∧ ∀ j ∉ J, x j = 0} := rfl
@[simp, grind =] lemma mem_fixedSupportBox_iff {a b : Fin n → ℝ} {J : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ fixedSupportBox a b J ↔
      (∀ i ∈ J, a i ≤ x i ∧ x i ≤ b i) ∧ ∀ j ∉ J, x j = 0 := Iff.rfl
/-- The fixed-support box `fixedSupportBox a b J` is convex. -/
theorem convex_fixedSupportBox (a b : Fin n → ℝ) (J : Finset (Fin n)) :
    Convex ℝ (fixedSupportBox a b J) := by
  intro x hx y hy u v hu hv huv; refine ⟨fun i hi ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
  · calc a i = u * a i + v * a i := by rw [← add_mul, huv, one_mul]
      _ ≤ u * x i + v * y i := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i hi).1 hu)
          (mul_le_mul_of_nonneg_left (hy.1 i hi).1 hv)
  · calc (u • x + v • y) i ≤ u * b i + v * b i := add_le_add
          (mul_le_mul_of_nonneg_left (hx.1 i hi).2 hu) (mul_le_mul_of_nonneg_left (hy.1 i hi).2 hv)
      _ = b i := by rw [← add_mul, huv, one_mul]
  · change u * x j + v * y j = 0; rw [hx.2 j hj, hy.2 j hj, mul_zero, mul_zero, add_zero]
/-- The fixed-support box `fixedSupportBox a b J` is closed. -/
theorem isClosed_fixedSupportBox (a b : Fin n → ℝ) (J : Finset (Fin n)) :
    IsClosed (fixedSupportBox a b J) := by
  have heq : fixedSupportBox a b J =
      (⋂ i, ⋂ (_ : i ∈ J), (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Icc (a i) (b i)) ∩
      (⋂ j, ⋂ (_ : j ∉ J), (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) ⁻¹' {(0 : ℝ)}) := by
    ext x; simp [fixedSupportBox_def]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_Icc.preimage (continuous_eucl_coord i)).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_eucl_coord j))
/-- Whenever `J.card ≤ K`, `fixedSupportBox a b J` is contained in `semicontCardSet a b K`. -/
theorem fixedSupportBox_subset_semicontCardSet {a b : Fin n → ℝ}
    {J : Finset (Fin n)} {K : ℕ} (hJ : J.card ≤ K) :
    fixedSupportBox a b J ⊆ semicontCardSet a b K := by
  intro x ⟨hbox, hzero⟩
  refine ⟨(l0Norm_eq_card_supportFinset x).trans_le
      ((Finset.card_le_card (supportFinset_subset_of_eq_zero_outside hzero)).trans hJ),
    fun i ↦ ?_⟩
  by_cases hi : i ∈ J
  · exact mem_semicontInterval_of_mem_Icc (hbox i hi)
  · rw [hzero i hi]; exact zero_mem_semicontInterval (a i) (b i)

/-- Fixed-support feasible set `X ∩ fixedSupportBox a b J` for the reduced problem `(\bar{P})`. -/
def fixedSupportFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (J : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) := X ∩ fixedSupportBox a b J
lemma fixedSupportFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (J : Finset (Fin n)) : fixedSupportFeasibleSet X a b J = X ∩ fixedSupportBox a b J := rfl
@[simp, grind =] lemma mem_fixedSupportFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {J : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ fixedSupportFeasibleSet X a b J ↔ x ∈ X ∧ x ∈ fixedSupportBox a b J := Iff.rfl
/-- If `X` is convex, then `fixedSupportFeasibleSet X a b J` is convex. -/
theorem convex_fixedSupportFeasibleSet {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : Convex ℝ X) (a b : Fin n → ℝ) (J : Finset (Fin n)) :
    Convex ℝ (fixedSupportFeasibleSet X a b J) := hX.inter (convex_fixedSupportBox a b J)
/-- If `X` is closed, then `fixedSupportFeasibleSet X a b J` is closed. -/
theorem isClosed_fixedSupportFeasibleSet {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (a b : Fin n → ℝ) (J : Finset (Fin n)) :
    IsClosed (fixedSupportFeasibleSet X a b J) := hX.inter (isClosed_fixedSupportBox a b J)
/-- Every `x ∈ probFeasibleSet X a b K` lies in `fixedSupportFeasibleSet X a b (supportFinset x)`.
-/
theorem mem_fixedSupportFeasibleSet_supportFinset {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ probFeasibleSet X a b K) :
    x ∈ fixedSupportFeasibleSet X a b (supportFinset x) := by
  rcases mem_probFeasibleSet_iff_support.mp hx with ⟨hxX, hbox, hzero, -⟩; exact ⟨hxX, hbox, hzero⟩
/-- Whenever `J.card ≤ K`, `fixedSupportFeasibleSet X a b J ⊆ probFeasibleSet X a b K`. -/
theorem fixedSupportFeasibleSet_subset_probFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (a b : Fin n → ℝ) {J : Finset (Fin n)} {K : ℕ} (hJ : J.card ≤ K) :
    fixedSupportFeasibleSet X a b J ⊆ probFeasibleSet X a b K :=
  inter_subset_inter_right X (fixedSupportBox_subset_semicontCardSet hJ)
/-- Any local minimizer `x` of `f` on `probFeasibleSet X a b K` is also a local minimizer of `f`
on `fixedSupportFeasibleSet X a b (supportFinset x)`. -/
theorem isLocalMinOn_fixedSupportFeasibleSet_of_probFeasibleSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ}
    {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ probFeasibleSet X a b K)
    (hmin : IsLocalMinOn f (probFeasibleSet X a b K) x) :
    IsLocalMinOn f (fixedSupportFeasibleSet X a b (supportFinset x)) x :=
  hmin.mono (fixedSupportFeasibleSet_subset_probFeasibleSet X a b hx.2.1)

/-- Restriction `x_L = I_L^T x` of a Euclidean vector `x` to coordinates in `L : Finset (Fin n)`. -/
def restrictSubvec (L : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ↥L → ℝ :=
  fun i : ↥L ↦ x i
lemma restrictSubvec_def (L : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictSubvec L x = fun i : ↥L ↦ x i := rfl
@[simp, grind =] lemma restrictSubvec_apply (L : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : ↥L) : restrictSubvec L x i = x i := rfl
/-- Zero-extension `I_L u` of a subvector `u : ↥L → ℝ` to `EuclideanSpace ℝ (Fin n)`. -/
def extendSubvec (L : Finset (Fin n)) (u : ↥L → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if h : i ∈ L then u ⟨i, h⟩ else 0)
lemma extendSubvec_def (L : Finset (Fin n)) (u : ↥L → ℝ) :
    extendSubvec L u = WithLp.toLp 2 (fun i ↦ if h : i ∈ L then u ⟨i, h⟩ else 0) := rfl
/-- Coordinate evaluation of `extendSubvec L u` on `L`. -/
@[simp] theorem extendSubvec_apply_of_mem {L : Finset (Fin n)} (u : ↥L → ℝ) {i : Fin n}
    (hi : i ∈ L) : extendSubvec L u i = u ⟨i, hi⟩ := by simp [extendSubvec_def, hi]
/-- Coordinate evaluation of `extendSubvec L u` outside `L`. -/
@[simp] theorem extendSubvec_apply_of_notMem {L : Finset (Fin n)} (u : ↥L → ℝ)
    {i : Fin n} (hi : i ∉ L) : extendSubvec L u i = 0 := by simp [extendSubvec_def, hi]
@[simp] lemma restrictSubvec_extendSubvec (L : Finset (Fin n)) (u : ↥L → ℝ) :
    restrictSubvec L (extendSubvec L u) = u := by ext ⟨i, hi⟩; simp [hi]
/-- If `x` vanishes outside `L`, then `extendSubvec L (restrictSubvec L x) = x`. -/
theorem extendSubvec_restrictSubvec_of_eq_zero_outside {L : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : ∀ i ∉ L, x i = 0) :
    extendSubvec L (restrictSubvec L x) = x := by
  ext i; by_cases hi : i ∈ L <;> [simp [hi]; rw [extendSubvec_apply_of_notMem _ hi, h i hi]]
/-- Adjoint identity `⟪I_L u, x⟫ = ∑ i : ↥L, u i * x i`. -/
theorem inner_extendSubvec_left (L : Finset (Fin n)) (u : ↥L → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪extendSubvec L u, x⟫_ℝ = ∑ i : ↥L, u i * x i := by
  rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ L)]
  · rw [← Finset.sum_coe_sort L]; exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi, mul_comm]
  · intro i _ hi; simp [hi]
/-- Squared Euclidean norm of a zero-extended subvector: `‖I_L u‖² = ∑ i : ↥L, (u i)²`. -/
theorem norm_extendSubvec_sq (L : Finset (Fin n)) (u : ↥L → ℝ) :
    ‖extendSubvec L u‖ ^ 2 = ∑ i : ↥L, (u i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ L)]
  · rw [← Finset.sum_coe_sort L]; exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi]
  · intro i _ hi; simp [hi]
/-- Orthogonal coordinate decomposition `x = I_L x_L + I_{Lᶜ} x_{Lᶜ}`. -/
theorem eq_extendSubvec_add_compl (L : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    x = extendSubvec L (restrictSubvec L x) + extendSubvec Lᶜ (restrictSubvec Lᶜ x) := by
  ext i; by_cases hi : i ∈ L
  · simp [PiLp.add_apply, hi, show i ∉ Lᶜ by simp [hi]]
  · simp [PiLp.add_apply, hi, Finset.mem_compl.mpr hi]
/-- Subvector inequality-and-equality characterization `(\bar{P1})` of
`fixedSupportFeasibleSet X a b J`. -/
theorem mem_fixedSupportFeasibleSet_iff_restrictSubvec {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {J : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ fixedSupportFeasibleSet X a b J ↔
      x ∈ X ∧ (∀ i : ↥J, restrictSubvec J x i - b i ≤ 0) ∧
        (∀ i : ↥J, -restrictSubvec J x i + a i ≤ 0) ∧ restrictSubvec Jᶜ x = 0 := by
  rw [mem_fixedSupportFeasibleSet_iff, mem_fixedSupportBox_iff]; refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨hbox, hzero⟩; refine ⟨fun ⟨i, hi⟩ ↦ sub_nonpos.mpr (hbox i hi).2,
      fun ⟨i, hi⟩ ↦ by simp only [restrictSubvec_apply]; linarith [(hbox i hi).1], ?_⟩
    ext ⟨j, hj⟩; exact hzero j (Finset.mem_compl.mp hj)
  · rintro ⟨hub, hlb, hzero⟩; refine ⟨fun i hi ↦ ⟨?_, sub_nonpos.mp (hub ⟨i, hi⟩)⟩,
      fun j hj ↦ congr_fun hzero ⟨j, Finset.mem_compl.mpr hj⟩⟩
    have h := hlb ⟨i, hi⟩; simp only [restrictSubvec_apply] at h; linarith
/-- Coordinatewise Hadamard product `x · y` on `EuclideanSpace ℝ (Fin n)`. -/
def hadamardMul (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)
lemma hadamardMul_def (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardMul x y = WithLp.toLp 2 (fun i ↦ x i * y i) := rfl
@[simp, grind =] lemma hadamardMul_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardMul x y i = x i * y i := rfl
/-- Coordinatewise Hadamard square `x² = x · x` on `EuclideanSpace ℝ (Fin n)`. -/
def hadamardSq (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := hadamardMul x x
lemma hadamardSq_def (x : EuclideanSpace ℝ (Fin n)) : hadamardSq x = hadamardMul x x := rfl
@[simp, grind =] lemma hadamardSq_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardSq x i = (x i) ^ 2 := (sq (x i)).symm
end SupportAndFeasibility

/-! ### 2. Robinson Constraint Qualification and First-Order Stationary Conditions -/

section RobinsonAndStationarity
variable {n : ℕ}
/-- Active upper-bound index set `A(x) = {i ∈ supportFinset x | x i = b i}`. -/
def activeUpperFinset (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  (supportFinset x).filter (fun i ↦ x i = b i)
lemma activeUpperFinset_def (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    activeUpperFinset b x = (supportFinset x).filter (fun i ↦ x i = b i) := rfl
@[simp, grind =] lemma mem_activeUpperFinset_iff {b : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeUpperFinset b x ↔ x i ≠ 0 ∧ x i = b i := by simp [activeUpperFinset_def]
/-- Active lower-bound index set `B(x) = {i ∈ supportFinset x | x i = a i}`. -/
def activeLowerFinset (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  (supportFinset x).filter (fun i ↦ x i = a i)
lemma activeLowerFinset_def (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    activeLowerFinset a x = (supportFinset x).filter (fun i ↦ x i = a i) := rfl
@[simp, grind =] lemma mem_activeLowerFinset_iff {a : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeLowerFinset a x ↔ x i ≠ 0 ∧ x i = a i := by simp [activeLowerFinset_def]
/-- Whenever `a i ≠ b i` on `supportFinset x`, `activeUpperFinset b x` and
`activeLowerFinset a x` are disjoint. -/
theorem disjoint_activeUpperFinset_activeLowerFinset {a b : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hab : ∀ i ∈ supportFinset x, a i ≠ b i) :
    Disjoint (activeUpperFinset b x) (activeLowerFinset a x) := by
  rw [Finset.disjoint_left]; intro i hup hlo
  rcases mem_activeUpperFinset_iff.mp hup with ⟨hne, hxb⟩
  rcases mem_activeLowerFinset_iff.mp hlo with ⟨-, hxa⟩
  exact hab i (mem_supportFinset_iff.mpr hne) (hxa.symm.trans hxb)
/-- Image cone `{(d_J - s, -d_J - t, d_{Jᶜ}) | d ∈ T_X(x), s_{A(x)} ≤ 0, t_{B(x)} ≤ 0}` in
`(↥J → ℝ) × (↥J → ℝ) × (↥Jᶜ → ℝ)` appearing in the Robinson constraint qualification. -/
def robinsonSet (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Set ((↥(supportFinset x) → ℝ) × (↥(supportFinset x) → ℝ) × (↥(supportFinset x)ᶜ → ℝ)) :=
  {u | ∃ d ∈ posTangentConeAt X x, ∃ s t : ↥(supportFinset x) → ℝ,
    (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeUpperFinset b x → s i ≤ 0) ∧
    (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeLowerFinset a x → t i ≤ 0) ∧
    u = (fun i : ↥(supportFinset x) ↦ d i - s i,
      fun i : ↥(supportFinset x) ↦ -d i - t i, fun j : ↥(supportFinset x)ᶜ ↦ d j)}
lemma robinsonSet_def (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : robinsonSet X a b x =
      {u | ∃ d ∈ posTangentConeAt X x, ∃ s t : ↥(supportFinset x) → ℝ,
        (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeUpperFinset b x → s i ≤ 0) ∧
        (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeLowerFinset a x → t i ≤ 0) ∧
        u = (fun i : ↥(supportFinset x) ↦ d i - s i,
          fun i : ↥(supportFinset x) ↦ -d i - t i, fun j : ↥(supportFinset x)ᶜ ↦ d j)} := rfl
@[simp, grind =] lemma mem_robinsonSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {u : (↥(supportFinset x) → ℝ) × (↥(supportFinset x) → ℝ) × (↥(supportFinset x)ᶜ → ℝ)} :
    u ∈ robinsonSet X a b x ↔ ∃ d ∈ posTangentConeAt X x, ∃ s t : ↥(supportFinset x) → ℝ,
      (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeUpperFinset b x → s i ≤ 0) ∧
      (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeLowerFinset a x → t i ≤ 0) ∧
      u = (fun i : ↥(supportFinset x) ↦ d i - s i,
        fun i : ↥(supportFinset x) ↦ -d i - t i, fun j : ↥(supportFinset x)ᶜ ↦ d j) := Iff.rfl
/-- Robinson constraint qualification at `x`: `robinsonSet X a b x = Set.univ`. -/
def SatisfiesRobinsonCQ (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop := robinsonSet X a b x = Set.univ
lemma satisfiesRobinsonCQ_def (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    SatisfiesRobinsonCQ X a b x = (robinsonSet X a b x = Set.univ) := rfl
/-- Explicit surjectivity characterization of `SatisfiesRobinsonCQ X a b x`. -/
theorem satisfiesRobinsonCQ_iff_forall {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} : SatisfiesRobinsonCQ X a b x ↔
      ∀ (u₁ u₂ : ↥(supportFinset x) → ℝ) (u₃ : ↥(supportFinset x)ᶜ → ℝ),
        ∃ d ∈ posTangentConeAt X x, ∃ s t : ↥(supportFinset x) → ℝ,
          (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeUpperFinset b x → s i ≤ 0) ∧
          (∀ i : ↥(supportFinset x), (i : Fin n) ∈ activeLowerFinset a x → t i ≤ 0) ∧
          (∀ i : ↥(supportFinset x), d i - s i = u₁ i) ∧
          (∀ i : ↥(supportFinset x), -d i - t i = u₂ i) ∧
          ∀ j : ↥(supportFinset x)ᶜ, d j = u₃ j := by
  rw [satisfiesRobinsonCQ_def, eq_univ_iff_forall]; constructor
  · intro h u₁ u₂ u₃; obtain ⟨d, hd, s, t, hs, ht, heq⟩ := mem_robinsonSet_iff.mp (h (u₁, u₂, u₃))
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    exact ⟨d, hd, s, t, hs, ht, fun i ↦ (congr_fun heq.1 i).symm,
      fun i ↦ (congr_fun heq.2.1 i).symm, fun j ↦ (congr_fun heq.2.2 j).symm⟩
  · rintro h ⟨u₁, u₂, u₃⟩; obtain ⟨d, hd, s, t, hs, ht, h₁, h₂, h₃⟩ := h u₁ u₂ u₃
    rw [mem_robinsonSet_iff]; exact ⟨d, hd, s, t, hs, ht, Prod.ext (funext fun i ↦ (h₁ i).symm)
      (Prod.ext (funext fun i ↦ (h₂ i).symm) (funext fun j ↦ (h₃ j).symm))⟩
/-- First-order stationary multiplier system at `x` with multipliers `(ν, η, κ)`. -/
def IsStationaryMultiplier (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ)
    (x ν η κ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈
      (∇ f x + ν - η + κ) +ᵥ VariationalAnalysis.innerFrechetNormalCone X x ∧
    (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, ν i * (x i - b i) = 0) ∧
    (∀ i, η i * (-a i + x i) = 0) ∧ ∀ j ∈ supportFinset x, κ j = 0
lemma isStationaryMultiplier_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (x ν η κ : EuclideanSpace ℝ (Fin n)) :
    IsStationaryMultiplier f X a b x ν η κ =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈
          (∇ f x + ν - η + κ) +ᵥ VariationalAnalysis.innerFrechetNormalCone X x ∧
        (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, ν i * (x i - b i) = 0) ∧
        (∀ i, η i * (-a i + x i) = 0) ∧ ∀ j ∈ supportFinset x, κ j = 0) := rfl
@[simp, grind =] lemma isStationaryMultiplier_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x ν η κ : EuclideanSpace ℝ (Fin n)} :
    IsStationaryMultiplier f X a b x ν η κ ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
          (∇ f x + ν - η + κ) +ᵥ VariationalAnalysis.innerFrechetNormalCone X x ∧
        (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, ν i * (x i - b i) = 0) ∧
        (∀ i, η i * (-a i + x i) = 0) ∧ ∀ j ∈ supportFinset x, κ j = 0 := Iff.rfl
/-- Translation-to-negation normal-cone equivalence:
`0 ∈ g +ᵥ innerFrechetNormalCone X x ↔ -g ∈ innerFrechetNormalCone X x`. -/
theorem zero_mem_vadd_innerFrechetNormalCone_iff
    {X : Set (EuclideanSpace ℝ (Fin n))} {x g : EuclideanSpace ℝ (Fin n)} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ g +ᵥ VariationalAnalysis.innerFrechetNormalCone X x ↔
      -g ∈ VariationalAnalysis.innerFrechetNormalCone X x := by
  rw [mem_vadd_set]
  exact ⟨fun ⟨z, hz, hgz⟩ ↦ eq_neg_of_add_eq_zero_right hgz ▸ hz,
    fun h ↦ ⟨-g, h, add_neg_cancel g⟩⟩
/-- Support-restricted sufficiency for `IsStationaryMultiplier`. -/
theorem isStationaryMultiplier_of_supportFinset {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x ν η κ : EuclideanSpace ℝ (Fin n)}
    (hnorm : (0 : EuclideanSpace ℝ (Fin n)) ∈
      (∇ f x + ν - η + κ) +ᵥ VariationalAnalysis.innerFrechetNormalCone X x)
    (hν_pos : ∀ i ∈ supportFinset x, 0 ≤ ν i) (hη_pos : ∀ i ∈ supportFinset x, 0 ≤ η i)
    (hν_comp : ∀ i ∈ supportFinset x, ν i * (x i - b i) = 0)
    (hη_comp : ∀ i ∈ supportFinset x, η i * (-a i + x i) = 0)
    (hν_zero : ∀ i ∉ supportFinset x, ν i = 0) (hη_zero : ∀ i ∉ supportFinset x, η i = 0)
    (hκ_zero : ∀ j ∈ supportFinset x, κ j = 0) :
    IsStationaryMultiplier f X a b x ν η κ := by
  refine ⟨hnorm, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hκ_zero⟩
  · by_cases hi : i ∈ supportFinset x <;> [exact hν_pos i hi; simp [hν_zero i hi]]
  · by_cases hi : i ∈ supportFinset x <;> [exact hη_pos i hi; simp [hη_zero i hi]]
  · by_cases hi : i ∈ supportFinset x <;> [exact hν_comp i hi; simp [hν_zero i hi]]
  · by_cases hi : i ∈ supportFinset x <;> [exact hη_comp i hi; simp [hη_zero i hi]]
/-- First-order stationarity condition at `x`: existence of multipliers `(ν, η, κ)` satisfying
`IsStationaryMultiplier f X a b x ν η κ`. -/
def SatisfiesStationaryCond (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ν η κ : EuclideanSpace ℝ (Fin n), IsStationaryMultiplier f X a b x ν η κ
lemma satisfiesStationaryCond_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    SatisfiesStationaryCond f X a b x =
      ∃ ν η κ : EuclideanSpace ℝ (Fin n), IsStationaryMultiplier f X a b x ν η κ := rfl
@[simp, grind =] lemma satisfiesStationaryCond_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    SatisfiesStationaryCond f X a b x ↔
      ∃ ν η κ : EuclideanSpace ℝ (Fin n), IsStationaryMultiplier f X a b x ν η κ := Iff.rfl
end RobinsonAndStationarity

/-! ### 3. Augmented Lagrangian, Splitting `(P_1)`–`(P_3)`, `(MIP)`, and `(ILP)` Carriers -/

section AugmentedLagrangianAndMIP

variable {n : ℕ}

/-- Variable-splitting feasible set `{(x, y) | x ∈ X ∧ y = x ∧ y ∈ semicontCardSet a b K}` of
problem `(P_1)`. -/
def splitFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | p.1 ∈ X ∧ p.2 = p.1 ∧ p.2 ∈ semicontCardSet a b K}
lemma splitFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (K : ℕ) :
    splitFeasibleSet X a b K = {p | p.1 ∈ X ∧ p.2 = p.1 ∧ p.2 ∈ semicontCardSet a b K} := rfl
@[simp, grind =] lemma mem_splitFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {a b : Fin n → ℝ} {K : ℕ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ splitFeasibleSet X a b K ↔ p.1 ∈ X ∧ p.2 = p.1 ∧ p.2 ∈ semicontCardSet a b K := Iff.rfl
/-- Equivalence of global minimization of `(x, y) ↦ f x` over `splitFeasibleSet X a b K` and
minimization of `f` over `probFeasibleSet X a b K`. -/
theorem isMinOn_splitFeasibleSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {K : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    IsMinOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f q.1)
      (splitFeasibleSet X a b K) p ↔ IsMinOn f (probFeasibleSet X a b K) p.1 := by
  simp only [isMinOn_iff, mem_splitFeasibleSet_iff, mem_probFeasibleSet_iff]
  exact ⟨fun h z ⟨hzX, hzY⟩ ↦ h (z, z) ⟨hzX, rfl, hzY⟩,
    fun h q ⟨hqX, hqeq, hqY⟩ ↦ h q.1 ⟨hqX, hqeq ▸ hqY⟩⟩
/-- Augmented Lagrangian `L_ρ(x, y, λ) = f x + ⟪λ, y - x⟫ + (ρ / 2) * ‖y - x‖²`. -/
def splitAugLagrangian (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x y lam : EuclideanSpace ℝ (Fin n)) : ℝ := f x + ⟪lam, y - x⟫_ℝ + (ρ / 2) * ‖y - x‖ ^ 2
lemma splitAugLagrangian_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x y lam : EuclideanSpace ℝ (Fin n)) :
    splitAugLagrangian f ρ x y lam = f x + ⟪lam, y - x⟫_ℝ + (ρ / 2) * ‖y - x‖ ^ 2 := rfl
@[simp] lemma splitAugLagrangian_self (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin n)) : splitAugLagrangian f ρ x x lam = f x := by
  simp [splitAugLagrangian_def]
/-- Proximal target center `w = x - ρ⁻¹ • λ` for the `y`-subproblem `(P_y)`. -/
def proxCenter (ρ : ℝ) (x lam : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - ρ⁻¹ • lam
lemma proxCenter_def (ρ : ℝ) (x lam : EuclideanSpace ℝ (Fin n)) :
    proxCenter ρ x lam = x - ρ⁻¹ • lam := rfl
@[simp, grind =] lemma proxCenter_apply (ρ : ℝ) (x lam : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    proxCenter ρ x lam i = x i - ρ⁻¹ * lam i := rfl
/-- Completing-the-square identity for `splitAugLagrangian` around `proxCenter ρ x lam`. -/
theorem splitAugLagrangian_eq_proxCenter (f : EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (x y lam : EuclideanSpace ℝ (Fin n)) :
    splitAugLagrangian f ρ x y lam =
      f x - (1 / (2 * ρ)) * ‖lam‖ ^ 2 + (ρ / 2) * ‖y - proxCenter ρ x lam‖ ^ 2 := by
  have hsub : y - proxCenter ρ x lam = (y - x) + ρ⁻¹ • lam := by rw [proxCenter_def]; abel
  have hnorm : ‖y - proxCenter ρ x lam‖ ^ 2 =
      ‖y - x‖ ^ 2 + 2 * ρ⁻¹ * ⟪lam, y - x⟫_ℝ + (ρ⁻¹) ^ 2 * ‖lam‖ ^ 2 := by
    rw [hsub, norm_add_sq_real, inner_smul_right, real_inner_comm (y - x) lam,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [splitAugLagrangian_def, hnorm]; field_simp [hρ]; ring
/-- Separable squared coordinate distance `∑ i, (y i - w i)²` of problem `(P_3)`. -/
def sqCoordDist (w y : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, (y i - w i) ^ 2
lemma sqCoordDist_def (w y : EuclideanSpace ℝ (Fin n)) :
    sqCoordDist w y = ∑ i, (y i - w i) ^ 2 := rfl
@[simp] lemma sqCoordDist_self (w : EuclideanSpace ℝ (Fin n)) : sqCoordDist w w = 0 := by
  simp [sqCoordDist_def]
/-- The separable objective `sqCoordDist w y` equals the squared Euclidean norm `‖y - w‖²`. -/
theorem sqCoordDist_eq_norm_sub_sq (w y : EuclideanSpace ℝ (Fin n)) :
    sqCoordDist w y = ‖y - w‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (y - w)).symm
/-- Equivalence of `(P_y)` and separable quadratic approximation `(P_3)` for `0 < ρ`. -/
theorem isMinOn_splitAugLagrangian_snd_iff_sqCoordDist (f : EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (x lam : EuclideanSpace ℝ (Fin n)) (a b : Fin n → ℝ) (K : ℕ)
    (yBar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun y ↦ splitAugLagrangian f ρ x y lam) (semicontCardSet a b K) yBar ↔
      IsMinOn (sqCoordDist (proxCenter ρ x lam)) (semicontCardSet a b K) yBar := by
  simp only [isMinOn_iff]; refine forall₂_congr fun y _ ↦ ?_
  rw [splitAugLagrangian_eq_proxCenter f hρ.ne' x yBar lam,
    splitAugLagrangian_eq_proxCenter f hρ.ne' x y lam,
    ← sqCoordDist_eq_norm_sub_sq, ← sqCoordDist_eq_norm_sub_sq]
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hρ2,
    fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hρ2.le]⟩
/-- Mixed-integer feasible set of problem `(MIP)`. -/
def mipFeasibleSet (a b : Fin n → ℝ) (K : ℕ) : Set (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  {p | ∑ i, p.2 i ≤ (K : ℝ) ∧ (∀ i, p.2 i * a i ≤ p.1 i ∧ p.1 i ≤ p.2 i * b i) ∧
    ∀ i, IsBinary (p.2 i)}
lemma mipFeasibleSet_def (a b : Fin n → ℝ) (K : ℕ) : mipFeasibleSet a b K =
    {p | ∑ i, p.2 i ≤ (K : ℝ) ∧ (∀ i, p.2 i * a i ≤ p.1 i ∧ p.1 i ≤ p.2 i * b i) ∧
      ∀ i, IsBinary (p.2 i)} := rfl
@[simp, grind =] lemma mem_mipFeasibleSet_iff {a b : Fin n → ℝ} {K : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)} : p ∈ mipFeasibleSet a b K ↔
      ∑ i, p.2 i ≤ (K : ℝ) ∧ (∀ i, p.2 i * a i ≤ p.1 i ∧ p.1 i ≤ p.2 i * b i) ∧
        ∀ i, IsBinary (p.2 i) := Iff.rfl
/-- Canonical binary support indicator `z_i = 0` if `y_i = 0`, else `1`. -/
def supportIndicator (y : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ := fun i ↦ if y i = 0 then 0 else 1
lemma supportIndicator_def (y : EuclideanSpace ℝ (Fin n)) :
    supportIndicator y = fun i ↦ if y i = 0 then 0 else 1 := rfl
@[simp, grind =] lemma supportIndicator_apply (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    supportIndicator y i = if y i = 0 then 0 else 1 := rfl
/-- Every `(y, z) ∈ mipFeasibleSet a b K` projects to `y ∈ semicontCardSet a b K`. -/
theorem fst_mem_semicontCardSet_of_mem_mipFeasibleSet {a b : Fin n → ℝ} {K : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {z : Fin n → ℝ} (hp : (y, z) ∈ mipFeasibleSet a b K) :
    y ∈ semicontCardSet a b K := by
  rcases mem_mipFeasibleSet_iff.mp hp with ⟨hsum, hbox, hbin⟩
  have hz_eq_one : ∀ i ∈ supportFinset y, z i = 1 := fun i hi ↦ by
    rcases hbin i with hz0 | hz1
    · exfalso; have hb := hbox i; rw [hz0, zero_mul, zero_mul] at hb
      exact mem_supportFinset_iff.mp hi (le_antisymm hb.2 hb.1)
    · exact hz1
  have hcard_real : ((supportFinset y).card : ℝ) ≤ (K : ℝ) :=
    calc ((supportFinset y).card : ℝ) = ∑ _ ∈ supportFinset y, (1 : ℝ) := by simp
      _ = ∑ i ∈ supportFinset y, z i := Finset.sum_congr rfl fun i hi ↦ (hz_eq_one i hi).symm
      _ ≤ ∑ i : Fin n, z i := Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hbin i).nonneg
      _ ≤ (K : ℝ) := hsum
  refine ⟨Nat.cast_le.mp hcard_real, fun i ↦ ?_⟩; rcases hbin i with hz0 | hz1
  · have hb := hbox i; rw [hz0, zero_mul, zero_mul] at hb; rw [le_antisymm hb.2 hb.1]
    exact zero_mem_semicontInterval (a i) (b i)
  · have hb := hbox i; rw [hz1, one_mul, one_mul] at hb; exact mem_semicontInterval_of_mem_Icc hb
/-- Every `y ∈ semicontCardSet a b K` lifts via `supportIndicator y` to `mipFeasibleSet a b K`. -/
theorem supportIndicator_mem_mipFeasibleSet {a b : Fin n → ℝ} {K : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ semicontCardSet a b K) :
    (y, supportIndicator y) ∈ mipFeasibleSet a b K := by
  rcases mem_semicontCardSet_iff.mp hy with ⟨hcard, hsemi⟩
  have hsum_eq : (∑ i : Fin n, supportIndicator y i) = ((supportFinset y).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, supportFinset_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h0 : y i = 0 <;> simp [h0]
  refine ⟨hsum_eq.trans_le (Nat.cast_le.mpr hcard), fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases h0 : y i = 0
    · simp [h0]
    · simpa [h0] using mem_Icc_of_mem_semicontInterval_of_ne_zero (hsemi i) h0
  · change IsBinary (supportIndicator y i)
    rw [supportIndicator_apply]; split_ifs <;> [exact isBinary_zero; exact isBinary_one]
/-- Every `y ∈ semicontCardSet a b K` admits a binary indicator `z` with
`(y, z) ∈ mipFeasibleSet a b K`. -/
theorem exists_mem_mipFeasibleSet_of_mem_semicontCardSet {a b : Fin n → ℝ} {K : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ semicontCardSet a b K) :
    ∃ z : Fin n → ℝ, (y, z) ∈ mipFeasibleSet a b K :=
  ⟨supportIndicator y, supportIndicator_mem_mipFeasibleSet hy⟩
/-- Exact projection identity between `mipFeasibleSet a b K` and `semicontCardSet a b K`. -/
theorem fst_image_mipFeasibleSet (a b : Fin n → ℝ) (K : ℕ) :
    Prod.fst '' mipFeasibleSet a b K = semicontCardSet a b K := by
  ext y; exact ⟨fun ⟨p, hp, hpy⟩ ↦ hpy ▸ fst_mem_semicontCardSet_of_mem_mipFeasibleSet hp,
    fun hy ↦ ⟨(y, supportIndicator y), supportIndicator_mem_mipFeasibleSet hy, rfl⟩⟩
/-- Global minimization equivalence between `(P_3)` and `(MIP)`. -/
theorem isMinOn_mipFeasibleSet_iff (w : EuclideanSpace ℝ (Fin n)) (a b : Fin n → ℝ)
    (K : ℕ) (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
    IsMinOn (fun q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ sqCoordDist w q.1)
      (mipFeasibleSet a b K) p ↔ IsMinOn (sqCoordDist w) (semicontCardSet a b K) p.1 := by
  simp only [isMinOn_iff]
  exact ⟨fun h y hy ↦ h (y, supportIndicator y) (supportIndicator_mem_mipFeasibleSet hy),
    fun h q hq ↦ h q.1 (fst_mem_semicontCardSet_of_mem_mipFeasibleSet hq)⟩
end AugmentedLagrangianAndMIP

section KnapsackILP
/-- Binary knapsack feasible set `{z : Fin n → ℝ | ∑ i, z i ≤ K ∧ ∀ i, IsBinary (z i)}` of `(ILP)`.
-/
def ilpFeasibleSet (n K : ℕ) : Set (Fin n → ℝ) := {z | ∑ i, z i ≤ (K : ℝ) ∧ ∀ i, IsBinary (z i)}
lemma ilpFeasibleSet_def (n K : ℕ) :
    ilpFeasibleSet n K = {z | ∑ i, z i ≤ (K : ℝ) ∧ ∀ i, IsBinary (z i)} := rfl
@[simp, grind =] lemma mem_ilpFeasibleSet_iff {n K : ℕ} {z : Fin n → ℝ} :
    z ∈ ilpFeasibleSet n K ↔ ∑ i, z i ≤ (K : ℝ) ∧ ∀ i, IsBinary (z i) := Iff.rfl
/-- The zero vector belongs to `ilpFeasibleSet n K`. -/
lemma zero_mem_ilpFeasibleSet (n K : ℕ) : (0 : Fin n → ℝ) ∈ ilpFeasibleSet n K :=
  ⟨by simp, fun _ ↦ isBinary_zero⟩
/-- When `n ≤ K`, `ilpFeasibleSet n K` reduces to the unconstrained binary hypercube. -/
theorem ilpFeasibleSet_eq_binary_of_ge {n K : ℕ} (hK : n ≤ K) :
    ilpFeasibleSet n K = {z : Fin n → ℝ | ∀ i, IsBinary (z i)} := by
  ext z; rw [mem_ilpFeasibleSet_iff]; refine ⟨fun h ↦ h.2, fun hbin ↦ ⟨?_, hbin⟩⟩
  calc ∑ i : Fin n, z i ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hbin i).le_one
    _ = (n : ℝ) := by simp
    _ ≤ (K : ℝ) := Nat.cast_le.mpr hK
/-- Linear objective `∑ i, v i * z i` of the binary knapsack subproblem `(ILP)`. -/
def ilpObj {n : ℕ} (v z : Fin n → ℝ) : ℝ := ∑ i, v i * z i
lemma ilpObj_def {n : ℕ} (v z : Fin n → ℝ) : ilpObj v z = ∑ i, v i * z i := rfl
@[simp] lemma ilpObj_zero {n : ℕ} (v : Fin n → ℝ) : ilpObj v 0 = 0 := by simp [ilpObj_def]
end KnapsackILP

/-! ### 4. Concrete Portfolio Selection and Compressed Sensing Application Models -/

section CompressedSensingObj

/-- Least-squares objective `(1 / 2) * ∑ i, ((∑ j, A i j * x j) - bObs i)²` of `(NCS)` and `(NCSB)`.
-/
def csObj {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (bObs : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2) * ∑ i, ((∑ j, A i j * x j) - bObs i) ^ 2
lemma csObj_def {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (bObs : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    csObj A bObs x = (1 / 2) * ∑ i, ((∑ j, A i j * x j) - bObs i) ^ 2 := rfl
/-- The compressed-sensing objective `csObj A bObs` is smooth (`ContDiff ℝ k` for every `k`). -/
theorem contDiff_csObj {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (bObs : EuclideanSpace ℝ (Fin p)) {k : WithTop ℕ∞} : ContDiff ℝ k (csObj A bObs) := by
  rw [show csObj A bObs =
      fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ∑ i, ((∑ j, A i j * x j) - bObs i) ^ 2 from
    funext (csObj_def A bObs)]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact ((ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_eucl_coord j)).sub
    contDiff_const).pow 2
/-- The compressed-sensing objective `csObj A bObs` is convex on `Set.univ`. -/
theorem convexOn_csObj {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (bObs : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (csObj A bObs) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [csObj_def, smul_eq_mul]
  rw [mul_left_comm a (1 / 2 : ℝ), mul_left_comm b (1 / 2 : ℝ), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : (∑ j, A i j * (a • x + b • y) j) - bObs i =
      a * ((∑ j, A i j * x j) - bObs i) + b * ((∑ j, A i j * y j) - bObs i) := by
    have hsum : ∑ j : Fin n, A i j * (a • x + b • y) j =
        a * ∑ j : Fin n, A i j * x j + b * ∑ j : Fin n, A i j * y j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hb1 : a * bObs i + b * bObs i = bObs i := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hlin]; set u := (∑ j, A i j * x j) - bObs i; set v := (∑ j, A i j * y j) - bObs i
  have hb' : b = 1 - a := by linarith
  have hid : (a * u + b * v) ^ 2 = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
    subst hb'; ring
  linarith [show 0 ≤ a * b * (u - v) ^ 2 by positivity]

end CompressedSensingObj

section Applications

variable {n : ℕ}

/-- Homogeneous quadratic form `x^T Q x = ∑ i, ∑ j, x i * Q i j * x j` on
`EuclideanSpace ℝ (Fin n)`. -/
def covQuadObj (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, x i * Q i j * x j
lemma covQuadObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    covQuadObj Q x = ∑ i, ∑ j, x i * Q i j * x j := rfl
@[simp] lemma covQuadObj_zero (Q : Matrix (Fin n) (Fin n) ℝ) : covQuadObj Q 0 = 0 := by
  simp [covQuadObj_def]
/-- Matrix additivity of `covQuadObj`: `covQuadObj (P + Q) x = covQuadObj P x + covQuadObj Q x`. -/
theorem covQuadObj_add_matrix (P Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    covQuadObj (P + Q) x = covQuadObj P x + covQuadObj Q x := by
  simp only [covQuadObj_def, Matrix.add_apply, left_distrib, right_distrib, Finset.sum_add_distrib]
/-- Matrix scalar homogeneity: `covQuadObj (c • Q) x = c * covQuadObj Q x`. -/
theorem covQuadObj_smul_matrix (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : covQuadObj (c • Q) x = c * covQuadObj Q x := by
  rw [covQuadObj_def, covQuadObj_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
/-- On the identity matrix, `covQuadObj 1 x = ‖x‖²`. -/
theorem covQuadObj_one (x : EuclideanSpace ℝ (Fin n)) :
    covQuadObj (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  rw [covQuadObj_def, EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji; simp [Matrix.one_apply_ne' hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- The quadratic form `covQuadObj Q` is smooth (`ContDiff ℝ k` for every `k`). -/
theorem contDiff_covQuadObj (Q : Matrix (Fin n) (Fin n) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (covQuadObj Q) := by
  rw [show covQuadObj Q = fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, ∑ j, x i * Q i j * x j from
    funext (covQuadObj_def Q)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((contDiff_eucl_coord i).mul contDiff_const).mul (contDiff_eucl_coord j)

private lemma covQuadObj_eq_dotProduct_mulVec (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : covQuadObj Q x = (WithLp.ofLp x) ⬝ᵥ (Q *ᵥ WithLp.ofLp x) := by
  simp only [covQuadObj_def, dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- When `Q` is positive semidefinite, `covQuadObj Q` is convex on `Set.univ`. -/
theorem convexOn_covQuadObj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (covQuadObj Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcombo : covQuadObj Q (a • x + b • y) =
      a * covQuadObj Q x + b * covQuadObj Q y - a * b * covQuadObj Q (x - y) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    have h1 : covQuadObj Q (a • x + (1 - a) • y) =
        a ^ 2 * covQuadObj Q x + (1 - a) ^ 2 * covQuadObj Q y +
          a * (1 - a) * (∑ i, ∑ j, x i * Q i j * y j + ∑ i, ∑ j, y i * Q i j * x j) := by
      simp only [covQuadObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc ∑ i, ∑ j, (a * x i + (1 - a) * y i) * Q i j * (a * x j + (1 - a) * y j)
          = ∑ i, ∑ j, (a ^ 2 * (x i * Q i j * x j) + (1 - a) ^ 2 * (y i * Q i j * y j) +
              a * (1 - a) * (x i * Q i j * y j + y i * Q i j * x j)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i, ∑ j, x i * Q i j * y j + ∑ i, ∑ j, y i * Q i j * x j =
        covQuadObj Q x + covQuadObj Q y - covQuadObj Q (x - y) := by
      simp only [covQuadObj_def, PiLp.sub_apply]
      have hsub : ∑ i, ∑ j, (x i - y i) * Q i j * (x j - y j) =
          (∑ i, ∑ j, x i * Q i j * x j + ∑ i, ∑ j, y i * Q i j * y j) -
            (∑ i, ∑ j, x i * Q i j * y j + ∑ i, ∑ j, y i * Q i j * x j) := by
        calc ∑ i, ∑ j, (x i - y i) * Q i j * (x j - y j)
            = ∑ i, ∑ j, ((x i * Q i j * x j + y i * Q i j * y j) -
                (x i * Q i j * y j + y i * Q i j * x j)) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linarith
    rw [h1, h2]; ring
  have hnonneg : 0 ≤ covQuadObj Q (x - y) := by
    rw [covQuadObj_eq_dotProduct_mulVec]
    simpa using hQ.dotProduct_mulVec_nonneg (WithLp.ofLp (x - y))
  simp only [smul_eq_mul]; linarith [show 0 ≤ a * b * covQuadObj Q (x - y) by positivity]

/-- Mean-return and budget-simplex constraint set `{x | ρ₀ ≤ ⟪μ, x⟫ ∧ ∑ i, x i = 1}` of `(SP)`. -/
def portfolioConstraintSet (μ : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ρ₀ ≤ ⟪μ, x⟫_ℝ ∧ ∑ i, x i = 1}
lemma portfolioConstraintSet_def (μ : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) :
    portfolioConstraintSet μ ρ₀ = {x | ρ₀ ≤ ⟪μ, x⟫_ℝ ∧ ∑ i, x i = 1} := rfl
@[simp, grind =] lemma mem_portfolioConstraintSet_iff {μ : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ portfolioConstraintSet μ ρ₀ ↔ ρ₀ ≤ ⟪μ, x⟫_ℝ ∧ ∑ i, x i = 1 := Iff.rfl
/-- `portfolioConstraintSet μ ρ₀` is convex. -/
theorem convex_portfolioConstraintSet (μ : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) :
    Convex ℝ (portfolioConstraintSet μ ρ₀) := by
  intro x hx y hy a b ha hb hab; refine ⟨?_, ?_⟩
  · rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc ρ₀ = a * ρ₀ + b * ρ₀ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ⟪μ, x⟫_ℝ + b * ⟪μ, y⟫_ℝ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
/-- `portfolioConstraintSet μ ρ₀` is closed. -/
theorem isClosed_portfolioConstraintSet (μ : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) :
    IsClosed (portfolioConstraintSet μ ρ₀) := by
  have heq : portfolioConstraintSet μ ρ₀ =
      {x : EuclideanSpace ℝ (Fin n) | ρ₀ ≤ ⟪μ, x⟫_ℝ} ∩
        {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i = 1} := by ext x; simp [portfolioConstraintSet_def]
  rw [heq]
  exact (isClosed_le continuous_const (continuous_const.inner continuous_id)).inter
    (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_eucl_coord i)
      continuous_const)

/-- Complete feasible set of the semicontinuous cardinality-constrained portfolio model `(SP)`. -/
def spFeasibleSet (μ : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) (a b : Fin n → ℝ) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) := probFeasibleSet (portfolioConstraintSet μ ρ₀) a b K
lemma spFeasibleSet_def (μ : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) (a b : Fin n → ℝ) (K : ℕ) :
    spFeasibleSet μ ρ₀ a b K = probFeasibleSet (portfolioConstraintSet μ ρ₀) a b K := rfl
@[simp, grind =] lemma mem_spFeasibleSet_iff {μ : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ}
    {a b : Fin n → ℝ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} : x ∈ spFeasibleSet μ ρ₀ a b K ↔
      x ∈ portfolioConstraintSet μ ρ₀ ∧ x ∈ semicontCardSet a b K := Iff.rfl
/-- Feasible set `{x | EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i}` of `(NCS)`. -/
def ncsFeasibleSet (K : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i}
lemma ncsFeasibleSet_def (K : ℕ) :
    ncsFeasibleSet (n := n) K = {x | EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i} := rfl
@[simp, grind =] lemma mem_ncsFeasibleSet_iff {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ncsFeasibleSet K ↔ EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i := Iff.rfl
/-- Feasible set `{x | EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i ∧ x i ≤ u i}` of `(NCSB)`. -/
def ncsbFeasibleSet (u : Fin n → ℝ) (K : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i ∧ x i ≤ u i}
lemma ncsbFeasibleSet_def (u : Fin n → ℝ) (K : ℕ) :
    ncsbFeasibleSet u K = {x | EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i ∧ x i ≤ u i} := rfl
@[simp, grind =] lemma mem_ncsbFeasibleSet_iff {u : Fin n → ℝ} {K : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ncsbFeasibleSet u K ↔ EuclideanSpace.l0Norm x ≤ K ∧ ∀ i, 0 ≤ x i ∧ x i ≤ u i := Iff.rfl
/-- For `0 ≤ u i`, `ncsbFeasibleSet u K` coincides with `semicontCardSet 0 u K`. -/
theorem ncsbFeasibleSet_eq_semicontCardSet_zero {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (K : ℕ) :
    ncsbFeasibleSet u K = semicontCardSet 0 u K := by
  ext x; simp only [mem_ncsbFeasibleSet_iff, mem_semicontCardSet_iff, Pi.zero_apply]
  exact and_congr_right' (forall_congr' fun i ↦ by rw [semicontInterval_zero_left (hu i), mem_Icc])
/-- Diagonal quadratic nonsystematic-risk form `x^T D x = ∑ i, d i * (x i)²`. -/
def diagQuad (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, d i * (x i) ^ 2
lemma diagQuad_def (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagQuad d x = ∑ i, d i * (x i) ^ 2 := rfl
@[simp] lemma diagQuad_zero (d : Fin n → ℝ) : diagQuad d 0 = 0 := by simp [diagQuad_def]
/-- `diagQuad d` coincides with `covQuadObj (Matrix.diagonal d)`. -/
theorem diagQuad_eq_covQuadObj_diagonal (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagQuad d x = covQuadObj (Matrix.diagonal d) x := by
  rw [diagQuad_def, covQuadObj_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq, sq]; ring
  · intro j _ hji; rw [Matrix.diagonal_apply_ne d hji.symm]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- When `∀ i, 0 ≤ d i`, `diagQuad d` is convex on `Set.univ`. -/
theorem convexOn_diagQuad {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ConvexOn ℝ Set.univ (diagQuad d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [diagQuad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hb' : b = 1 - a := by linarith
  have hid : (a * x i + b * y i) ^ 2 = a * (x i) ^ 2 + b * (y i) ^ 2 - a * b * (x i - y i) ^ 2 := by
    subst hb'; ring
  have hsq : (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
    linarith [show 0 ≤ a * b * (x i - y i) ^ 2 by positivity]
  exact (mul_le_mul_of_nonneg_left hsq (hd i)).trans_eq (by ring)

/-- Continuous constraint set `{x | diagQuad d x ≤ σ₀ ∧ ρ₀ ≤ ⟪α, x⟫ ∧ ∑ i, x i = 1}` of `(P_NS)`. -/
def pnsConstraintSet (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | diagQuad d x ≤ σ₀ ∧ ρ₀ ≤ ⟪α, x⟫_ℝ ∧ ∑ i, x i = 1}
lemma pnsConstraintSet_def (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) :
    pnsConstraintSet d σ₀ α ρ₀ = {x | diagQuad d x ≤ σ₀ ∧ ρ₀ ≤ ⟪α, x⟫_ℝ ∧ ∑ i, x i = 1} := rfl
@[simp, grind =] lemma mem_pnsConstraintSet_iff {d : Fin n → ℝ} {σ₀ : ℝ}
    {α : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ pnsConstraintSet d σ₀ α ρ₀ ↔
      diagQuad d x ≤ σ₀ ∧ ρ₀ ≤ ⟪α, x⟫_ℝ ∧ ∑ i, x i = 1 := Iff.rfl
/-- `pnsConstraintSet d σ₀ α ρ₀` is closed. -/
theorem isClosed_pnsConstraintSet (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) :
    IsClosed (pnsConstraintSet d σ₀ α ρ₀) := by
  have heq : pnsConstraintSet d σ₀ α ρ₀ =
      {x | diagQuad d x ≤ σ₀} ∩ portfolioConstraintSet α ρ₀ := by
    ext x; simp [pnsConstraintSet_def, portfolioConstraintSet_def]
  have hcont : Continuous (diagQuad d) := by
    rw [funext (diagQuad_eq_covQuadObj_diagonal d)]
    exact (contDiff_covQuadObj (Matrix.diagonal d) (k := 0)).continuous
  rw [heq]; exact (isClosed_le hcont continuous_const).inter (isClosed_portfolioConstraintSet α ρ₀)
/-- When `∀ i, 0 ≤ d i`, `pnsConstraintSet d σ₀ α ρ₀` is convex. -/
theorem convex_pnsConstraintSet {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (σ₀ : ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) : Convex ℝ (pnsConstraintSet d σ₀ α ρ₀) := by
  have heq : pnsConstraintSet d σ₀ α ρ₀ =
      {x ∈ Set.univ | diagQuad d x ≤ σ₀} ∩ portfolioConstraintSet α ρ₀ := by
    ext x; simp [pnsConstraintSet_def, portfolioConstraintSet_def]
  rw [heq]; exact ((convexOn_diagQuad hd).convex_le σ₀).inter (convex_portfolioConstraintSet α ρ₀)
/-- Box-tightened continuous constraint set of the `(QCQP)` `x`-update subproblem. -/
def pnsBoxConstraintSet (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (ρ₀ : ℝ) (b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ pnsConstraintSet d σ₀ α ρ₀ ∧ ∀ i, 0 ≤ x i ∧ x i ≤ b i}
lemma pnsBoxConstraintSet_def (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ)
    (b : Fin n → ℝ) : pnsBoxConstraintSet d σ₀ α ρ₀ b =
      {x | x ∈ pnsConstraintSet d σ₀ α ρ₀ ∧ ∀ i, 0 ≤ x i ∧ x i ≤ b i} := rfl
@[simp, grind =] lemma mem_pnsBoxConstraintSet_iff {d : Fin n → ℝ} {σ₀ : ℝ}
    {α : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ} {b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ pnsBoxConstraintSet d σ₀ α ρ₀ b ↔
      x ∈ pnsConstraintSet d σ₀ α ρ₀ ∧ ∀ i, 0 ≤ x i ∧ x i ≤ b i := Iff.rfl
/-- Whenever `0 ≤ a i` and `a i ≤ b i` for all `i`, tightening `pnsConstraintSet` by `0 ≤ x ≤ b`
preserves the exact feasible set of `(P_NS)`. -/
theorem probFeasibleSet_pnsBoxConstraintSet_eq (d : Fin n → ℝ) (σ₀ : ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (K : ℕ) :
    probFeasibleSet (pnsBoxConstraintSet d σ₀ α ρ₀ b) a b K =
      probFeasibleSet (pnsConstraintSet d σ₀ α ρ₀) a b K := by
  ext x; simp only [mem_probFeasibleSet_iff, mem_pnsBoxConstraintSet_iff]
  exact ⟨fun ⟨⟨hpns, _⟩, hy⟩ ↦ ⟨hpns, hy⟩, fun ⟨hpns, hy⟩ ↦
    ⟨⟨hpns, fun i ↦ semicontInterval_subset_Icc_zero (ha i) ((ha i).trans (hab i)) (hy.2 i)⟩, hy⟩⟩
/-- Quadratic objective `x^T (Q + D + (ρ / 2) I) x - (λ̄ + ρ ȳ)^T x` of `(QCQP)`. -/
def qcqpObj (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (ρ : ℝ)
    (yBar lamBar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  covQuadObj (Q + Matrix.diagonal d + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x -
    ⟪lamBar + ρ • yBar, x⟫_ℝ
lemma qcqpObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (ρ : ℝ)
    (yBar lamBar x : EuclideanSpace ℝ (Fin n)) : qcqpObj Q d ρ yBar lamBar x =
      covQuadObj (Q + Matrix.diagonal d + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x -
        ⟪lamBar + ρ • yBar, x⟫_ℝ := rfl
/-- Constant-shift decomposition relating `splitAugLagrangian (covQuadObj (Q + D))` to `qcqpObj`. -/
theorem splitAugLagrangian_covQuadObj_eq_qcqpObj (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (ρ : ℝ) (yBar lamBar x : EuclideanSpace ℝ (Fin n)) :
    splitAugLagrangian (covQuadObj (Q + Matrix.diagonal d)) ρ x yBar lamBar =
      qcqpObj Q d ρ yBar lamBar x + (⟪lamBar, yBar⟫_ℝ + (ρ / 2) * ‖yBar‖ ^ 2) := by
  rw [splitAugLagrangian_def, qcqpObj_def, covQuadObj_add_matrix (Q + Matrix.diagonal d),
    covQuadObj_smul_matrix, covQuadObj_one, inner_sub_right, inner_add_left, inner_smul_left,
    norm_sub_sq_real]
  simp only [conj_trivial]; ring
/-- Equivalence between minimizing `x ↦ splitAugLagrangian (covQuadObj (Q + D)) ρ x yBar lamBar`
and minimizing `qcqpObj Q d ρ yBar lamBar` over any constraint set `S`. -/
theorem isMinOn_splitAugLagrangian_covQuadObj_iff_qcqpObj (Q : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (ρ : ℝ) (yBar lamBar : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ splitAugLagrangian (covQuadObj (Q + Matrix.diagonal d)) ρ x yBar lamBar) S
        xBar ↔ IsMinOn (qcqpObj Q d ρ yBar lamBar) S xBar := by
  simp only [isMinOn_iff, splitAugLagrangian_covQuadObj_eq_qcqpObj]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Mixed-integer quadratically constrained feasible set of `(MIP_0)` for `(P_NS)`. -/
def mip0FeasibleSet (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ)
    (a b : Fin n → ℝ) (K : ℕ) : Set (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  {p | p.1 ∈ pnsConstraintSet d σ₀ α ρ₀ ∧ p ∈ mipFeasibleSet a b K}
lemma mip0FeasibleSet_def (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ)
    (a b : Fin n → ℝ) (K : ℕ) : mip0FeasibleSet d σ₀ α ρ₀ a b K =
      {p | p.1 ∈ pnsConstraintSet d σ₀ α ρ₀ ∧ p ∈ mipFeasibleSet a b K} := rfl
@[simp, grind =] lemma mem_mip0FeasibleSet_iff {d : Fin n → ℝ} {σ₀ : ℝ}
    {α : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ} {a b : Fin n → ℝ} {K : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)} : p ∈ mip0FeasibleSet d σ₀ α ρ₀ a b K ↔
      p.1 ∈ pnsConstraintSet d σ₀ α ρ₀ ∧ p ∈ mipFeasibleSet a b K := Iff.rfl
/-- Exact projection identity between `(MIP_0)` and `(P_NS)`. -/
theorem fst_image_mip0FeasibleSet (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (ρ₀ : ℝ) (a b : Fin n → ℝ) (K : ℕ) : Prod.fst '' mip0FeasibleSet d σ₀ α ρ₀ a b K =
      probFeasibleSet (pnsConstraintSet d σ₀ α ρ₀) a b K := by
  ext x; simp only [mem_image, mem_mip0FeasibleSet_iff, mem_probFeasibleSet_iff]
  exact ⟨fun ⟨p, ⟨hpns, hmip⟩, hpx⟩ ↦
      ⟨hpx ▸ hpns, hpx ▸ fst_mem_semicontCardSet_of_mem_mipFeasibleSet hmip⟩,
    fun ⟨hpns, hy⟩ ↦ ⟨(x, supportIndicator x), ⟨hpns, supportIndicator_mem_mipFeasibleSet hy⟩, rfl⟩⟩
/-- Exact global minimization equivalence between `(MIP_0)` and `(P_NS)`. -/
theorem isMinOn_mip0FeasibleSet_iff (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) (a b : Fin n → ℝ) (K : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
    IsMinOn (fun q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        covQuadObj (Q + Matrix.diagonal d) q.1) (mip0FeasibleSet d σ₀ α ρ₀ a b K) p ↔
      IsMinOn (covQuadObj (Q + Matrix.diagonal d))
        (probFeasibleSet (pnsConstraintSet d σ₀ α ρ₀) a b K) p.1 := by
  simp only [isMinOn_iff, mem_mip0FeasibleSet_iff, mem_probFeasibleSet_iff]
  exact ⟨fun h x ⟨hpns, hy⟩ ↦
      h (x, supportIndicator x) ⟨hpns, supportIndicator_mem_mipFeasibleSet hy⟩,
    fun h q ⟨hpns, hmip⟩ ↦
      h q.1 ⟨hpns, fst_mem_semicontCardSet_of_mem_mipFeasibleSet hmip⟩⟩

end Applications

end Papers.arxiv_1506_04588
