/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Iguchi, Dustin G. Mixon, Jesse
   Peterson, Soledad Villar, "On the tightness of an SDP relaxation of k-means",
   arXiv:1505.04778 (v1), https://arxiv.org/abs/1505.04778. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Definitions for the $k$-Means SDP Relaxation and Stochastic Ball Model

Core definitions, block-matrix decompositions, dual certificate constructions, center-separation
condition numbers, and the $(\mathcal{D}, \gamma, n)$-stochastic ball model from
Takayuki Iguchi, Dustin G. Mixon, Jesse Peterson, and Soledad Villar,
*On the tightness of an SDP relaxation of $k$-means* (`arXiv:1505.04778v1`).

## Main declarations

- **Objectives & SDP formulations**: `sqDistMatrix`, `clusterCentroid`, `kmeansObj`,
  `kmeansPairwiseObj`, `partitionMatrix`, `plantedPartitionMatrix`, `IsPrimalFeasible`,
  `IsPrimalOptimal`, `dualSlackMatrix`, `IsDualFeasible`, `dualObj`, `IsDualOptimal`.
- **Dual certificate construction**: `blockOf`, `embedBlock`, `blockRankTwoMatrix`,
  `blockSlackMatrix`, `optimalAlpha`, `certificateZ`, `certificateVec`, `certificateRho`,
  `certificateOffDiag`, `projSpanOnes`, `projOrthOnes`, `projClusterSpan`, `projClusterOrth`,
  `centeredPointMatrix`.
- **Stochastic ball model**: `minCenterDist`, `maxCenterDist`, `centerCond`,
  `IsStochasticBallLaw`, `IsStochasticBallSample`, `stochasticBallPoint`.

## Source correspondence

- `clustering_2015_05_16.tex`:
  - Eq. (1) (`\eqref{kmeans}`): `clusterCentroid`, `kmeansObj`.
  - Definition 1: `IsStochasticBallLaw`, `IsStochasticBallSample`,
    `stochasticBallPoint`.
  - Theorem 2: `minCenterDist`, `maxCenterDist`, `centerCond`.
  - Eqs. (2), (3), (6) (`\eqref{eq.kmeans}`, `\eqref{eq.kmeansSDP}`, `\eqref{eq.kmeansSDPdual}`):
    `sqDistMatrix`, `kmeansPairwiseObj`, `partitionMatrix`, `IsPrimalFeasible`, `IsPrimalOptimal`,
    `dualSlackMatrix`, `IsDualFeasible`, `dualObj`, `IsDualOptimal`.
  - Eqs. (10), (11), (13), (14) (`\eqref{eq.definition of E}`, `\eqref{eq.definition of M}`,
    `\eqref{eq.bound on z}`, `\eqref{eq.how to construct B}`): `blockRankTwoMatrix`,
    `blockSlackMatrix`, `optimalAlpha`, `certificateZ`, `certificateVec`, `certificateRho`,
    `certificateOffDiag`.
  - Corollary 7: `projSpanOnes`, `projOrthOnes`,
    `projClusterSpan`, `projClusterOrth`, `centeredPointMatrix`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_1505_04778

/-! ### 1. Euclidean Squared-Distance Matrix and $k$-Means Objectives -/

section KMeansDefinitions

/-- The all-ones vector `1` on an index type `ι`. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

@[simp]
theorem onesVec_apply {ι : Type*} (i : ι) : onesVec ι i = 1 := by
  unfold onesVec; rfl

/-- The squared Euclidean distance matrix `D` with entries `D i j = ‖x i - x j‖ ^ 2`. -/
def sqDistMatrix {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) : Matrix ι ι ℝ :=
  fun i j ↦ ‖x i - x j‖ ^ 2

theorem sqDistMatrix_def {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) :
    sqDistMatrix x = fun i j ↦ ‖x i - x j‖ ^ 2 := by
  unfold sqDistMatrix; rfl

@[simp]
theorem sqDistMatrix_apply {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) (i j : ι) :
    sqDistMatrix x i j = ‖x i - x j‖ ^ 2 := by
  unfold sqDistMatrix; rfl

theorem sqDistMatrix_diag {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) (i : ι) :
    sqDistMatrix x i i = 0 := by simp

theorem sqDistMatrix_nonneg {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) (i j : ι) :
    0 ≤ sqDistMatrix x i j := by
  rw [sqDistMatrix_apply]; exact sq_nonneg _

theorem sqDistMatrix_isSymm {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) :
    (sqDistMatrix x).IsSymm := by
  ext i j
  simp [norm_sub_rev]

/-- Empirical centroid of a finite cluster `S : Finset ι`. -/
def clusterCentroid {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) (S : Finset ι) :
    EuclideanSpace ℝ (Fin m) :=
  ((S.card : ℝ))⁻¹ • ∑ i ∈ S, x i

theorem clusterCentroid_def {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m))
    (S : Finset ι) :
    clusterCentroid x S = ((S.card : ℝ))⁻¹ • ∑ i ∈ S, x i := by
  unfold clusterCentroid; rfl

/-- Classical $k$-means objective `\sum_{a=1}^k \sum_{i \in A_a} ‖x_i - c_a‖^2` from Eq. (1). -/
def kmeansObj {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (A : Fin k → Finset ι) : ℝ :=
  ∑ a : Fin k, ∑ i ∈ A a, ‖x i - clusterCentroid x (A a)‖ ^ 2

theorem kmeansObj_def {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (A : Fin k → Finset ι) :
    kmeansObj x A = ∑ a : Fin k, ∑ i ∈ A a, ‖x i - clusterCentroid x (A a)‖ ^ 2 := by
  unfold kmeansObj; rfl

/-- Pairwise squared-distance $k$-means objective
`\sum_{a=1}^k |A_a|^{-1} \sum_{i,j \in A_a} ‖x_i - x_j‖^2` from Eq. (2). -/
def kmeansPairwiseObj {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (A : Fin k → Finset ι) : ℝ :=
  ∑ a : Fin k, ((A a).card : ℝ)⁻¹ * ∑ i ∈ A a, ∑ j ∈ A a, ‖x i - x j‖ ^ 2

theorem kmeansPairwiseObj_def {ι : Type*} {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (A : Fin k → Finset ι) :
    kmeansPairwiseObj x A =
      ∑ a : Fin k, ((A a).card : ℝ)⁻¹ * ∑ i ∈ A a, ∑ j ∈ A a, ‖x i - x j‖ ^ 2 := by
  unfold kmeansPairwiseObj; rfl

/-- Normalized cluster-indicator matrix `X = \sum_{a=1}^k |A_a|^{-1} 1_{A_a} 1_{A_a}ᵀ`
associated to a family of subsets `A : Fin k → Finset ι`. -/
def partitionMatrix {ι : Type*} {k : ℕ} (A : Fin k → Finset ι) :
    Matrix ι ι ℝ :=
  ∑ a : Fin k, (((A a).card : ℝ))⁻¹ •
    Matrix.vecMulVec (Set.indicator (A a : Set ι) fun _ ↦ (1 : ℝ))
      (Set.indicator (A a : Set ι) fun _ ↦ (1 : ℝ))

theorem partitionMatrix_def {ι : Type*} {k : ℕ} (A : Fin k → Finset ι) :
    partitionMatrix A = ∑ a : Fin k, (((A a).card : ℝ))⁻¹ •
      Matrix.vecMulVec (Set.indicator (A a : Set ι) fun _ ↦ (1 : ℝ))
        (Set.indicator (A a : Set ι) fun _ ↦ (1 : ℝ)) := by
  unfold partitionMatrix; rfl

/-- Indicator vector `1_a` of cluster `a` on the block-indexed domain `Σ t : Fin k, Fin (n t)`. -/
def clusterIndicator {k : ℕ} (n : Fin k → ℕ) (a : Fin k) :
    (Σ t : Fin k, Fin (n t)) → ℝ :=
  fun p ↦ if p.1 = a then 1 else 0

@[simp]
theorem clusterIndicator_apply {k : ℕ} (n : Fin k → ℕ) (a : Fin k)
    (p : Σ t : Fin k, Fin (n t)) :
    clusterIndicator n a p = if p.1 = a then 1 else 0 := by
  unfold clusterIndicator; rfl

/-- The planted cluster matrix `X = \sum_{a=1}^k n_a^{-1} 1_a 1_aᵀ` on block-indexed points. -/
def plantedPartitionMatrix {k : ℕ} (n : Fin k → ℕ) :
    Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ :=
  fun p q ↦ if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0

@[simp]
theorem plantedPartitionMatrix_apply {k : ℕ} (n : Fin k → ℕ)
    (p q : Σ t : Fin k, Fin (n t)) :
    plantedPartitionMatrix n p q = if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0 := by
  unfold plantedPartitionMatrix; rfl

end KMeansDefinitions

/-! ### 2. Primal and Dual $k$-Means Semidefinite Programs -/

section SDPFormulations

/-- Primal feasibility in the $k$-means SDP relaxation Eq. (3):
`X ⪰ 0`, `Tr(X) = k`, `X 1 = 1`, and `X ≥ 0` entrywise. -/
def IsPrimalFeasible {ι : Type*} [Fintype ι] (k : ℕ) (X : Matrix ι ι ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = (k : ℝ) ∧ X *ᵥ onesVec ι = onesVec ι ∧ ∀ i j, 0 ≤ X i j

theorem isPrimalFeasible_def {ι : Type*} [Fintype ι] (k : ℕ) (X : Matrix ι ι ℝ) :
    IsPrimalFeasible k X ↔
      X.PosSemidef ∧ X.trace = (k : ℝ) ∧ X *ᵥ onesVec ι = onesVec ι ∧ ∀ i j, 0 ≤ X i j := by
  unfold IsPrimalFeasible; rfl

/-- Primal optimality in the $k$-means SDP relaxation Eq. (3): `X` is primal feasible and
maximizes `-Tr(D X)` over all primal feasible matrices. -/
def IsPrimalOptimal {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (k : ℕ) (X : Matrix ι ι ℝ) :
    Prop :=
  IsPrimalFeasible k X ∧ ∀ Y : Matrix ι ι ℝ, IsPrimalFeasible k Y → -(D * Y).trace ≤ -(D * X).trace

theorem isPrimalOptimal_def {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (k : ℕ)
    (X : Matrix ι ι ℝ) :
    IsPrimalOptimal D k X ↔
      IsPrimalFeasible k X ∧
        ∀ Y : Matrix ι ι ℝ, IsPrimalFeasible k Y → -(D * Y).trace ≤ -(D * X).trace := by
  unfold IsPrimalOptimal; rfl

/-- Dual slack matrix `Q(z, α, β) = z I + \frac{1}{2}(α 1ᵀ + 1 αᵀ) - β + D` from Eq. (6). -/
def dualSlackMatrix {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (z : ℝ) (α : ι → ℝ)
    (β : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  z • (1 : Matrix ι ι ℝ) +
    (1 / 2 : ℝ) • (Matrix.vecMulVec α (onesVec ι) + Matrix.vecMulVec (onesVec ι) α) - β + D

theorem dualSlackMatrix_def {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (z : ℝ) (α : ι → ℝ)
    (β : Matrix ι ι ℝ) :
    dualSlackMatrix D z α β = z • (1 : Matrix ι ι ℝ) +
      (1 / 2 : ℝ) • (Matrix.vecMulVec α (onesVec ι) + Matrix.vecMulVec (onesVec ι) α) - β + D := by
  unfold dualSlackMatrix; rfl

@[simp]
theorem dualSlackMatrix_apply {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (z : ℝ) (α : ι → ℝ)
    (β : Matrix ι ι ℝ) (i j : ι) :
    dualSlackMatrix D z α β i j =
      (if i = j then z else 0) + (1 / 2 : ℝ) * (α i + α j) - β i j + D i j := by
  simp only [dualSlackMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, onesVec_apply, smul_eq_mul, mul_one, one_mul]
  split_ifs <;> ring

/-- Dual feasibility in the $k$-means dual SDP Eq. (6):
`β` is symmetric with nonnegative entries and `dualSlackMatrix D z α β ⪰ 0`. -/
def IsDualFeasible {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (z : ℝ) (α : ι → ℝ)
    (β : Matrix ι ι ℝ) : Prop :=
  β.IsSymm ∧ (∀ i j, 0 ≤ β i j) ∧ (dualSlackMatrix D z α β).PosSemidef

theorem isDualFeasible_def {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (z : ℝ) (α : ι → ℝ)
    (β : Matrix ι ι ℝ) :
    IsDualFeasible D z α β ↔
      β.IsSymm ∧ (∀ i j, 0 ≤ β i j) ∧ (dualSlackMatrix D z α β).PosSemidef := by
  unfold IsDualFeasible; rfl

/-- Dual objective `k z + \sum_{i=1}^N α_i` from Eq. (6). -/
def dualObj {ι : Type*} [Fintype ι] (k : ℕ) (z : ℝ) (α : ι → ℝ) : ℝ :=
  (k : ℝ) * z + ∑ i : ι, α i

theorem dualObj_def {ι : Type*} [Fintype ι] (k : ℕ) (z : ℝ) (α : ι → ℝ) :
    dualObj k z α = (k : ℝ) * z + ∑ i : ι, α i := by
  unfold dualObj; rfl

/-- Dual optimality in the $k$-means dual SDP Eq. (6). -/
def IsDualOptimal {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ) (k : ℕ)
    (z : ℝ) (α : ι → ℝ) (β : Matrix ι ι ℝ) : Prop :=
  IsDualFeasible D z α β ∧
    ∀ z' : ℝ, ∀ α' : ι → ℝ, ∀ β' : Matrix ι ι ℝ,
      IsDualFeasible D z' α' β' → dualObj k z α ≤ dualObj k z' α'

theorem isDualOptimal_def {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ) (k : ℕ)
    (z : ℝ) (α : ι → ℝ) (β : Matrix ι ι ℝ) :
    IsDualOptimal D k z α β ↔
      IsDualFeasible D z α β ∧
        ∀ z' : ℝ, ∀ α' : ι → ℝ, ∀ β' : Matrix ι ι ℝ,
          IsDualFeasible D z' α' β' → dualObj k z α ≤ dualObj k z' α' := by
  unfold IsDualOptimal; rfl

end SDPFormulations

/-! ### 3. Block Decomposition and Dual Certificate Construction -/

section DualCertificateDefs

/-- Extract the `(a, b)` cluster block `A^{(a,b)} : Matrix (Fin (n a)) (Fin (n b)) ℝ`
of a block-indexed matrix `A`. -/
def blockOf {k : ℕ} {n : Fin k → ℕ}
    (A : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (a b : Fin k) :
    Matrix (Fin (n a)) (Fin (n b)) ℝ :=
  fun i j ↦ A ⟨a, i⟩ ⟨b, j⟩

@[simp]
theorem blockOf_apply {k : ℕ} {n : Fin k → ℕ}
    (A : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (a b : Fin k)
    (i : Fin (n a)) (j : Fin (n b)) :
    blockOf A a b i j = A ⟨a, i⟩ ⟨b, j⟩ := by
  unfold blockOf; rfl

/-- Embed an `(a, b)` block matrix `C : Matrix (Fin (n a)) (Fin (n b)) ℝ` into the full
block-indexed matrix space with zeros outside block `(a, b)` (operator `H_{(a,b)}` in Section 3). -/
def embedBlock {k : ℕ} {n : Fin k → ℕ} (a b : Fin k)
    (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) :
    Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ :=
  fun p q ↦ if h : p.1 = a ∧ q.1 = b then C (h.1 ▸ p.2) (h.2 ▸ q.2) else 0

theorem embedBlock_def {k : ℕ} {n : Fin k → ℕ} (a b : Fin k)
    (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) :
    embedBlock a b C =
      fun p q ↦ if h : p.1 = a ∧ q.1 = b then C (h.1 ▸ p.2) (h.2 ▸ q.2) else 0 := by
  unfold embedBlock; rfl

@[simp]
theorem embedBlock_apply_same {k : ℕ} {n : Fin k → ℕ} (a b : Fin k)
    (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) (i : Fin (n a)) (j : Fin (n b)) :
    embedBlock a b C ⟨a, i⟩ ⟨b, j⟩ = C i j := by
  simp [embedBlock_def]

theorem embedBlock_apply_ne {k : ℕ} {n : Fin k → ℕ} (a b : Fin k)
    (C : Matrix (Fin (n a)) (Fin (n b)) ℝ) {p q : Σ t : Fin k, Fin (n t)}
    (h : ¬ (p.1 = a ∧ q.1 = b)) :
    embedBlock a b C p q = 0 := by
  simp [embedBlock_def, h]

/-- Rank-at-most-2 matrix `E` with `(a, b)` block `\frac{1}{2}(n_a^{-1} + n_b^{-1}) 1 1ᵀ`
from Eq. (10). -/
def blockRankTwoMatrix {k : ℕ} (n : Fin k → ℕ) :
    Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ :=
  fun p q ↦ (1 / 2 : ℝ) * (((n p.1 : ℝ))⁻¹ + ((n q.1 : ℝ))⁻¹)

@[simp]
theorem blockRankTwoMatrix_apply {k : ℕ} (n : Fin k → ℕ) (p q : Σ t : Fin k, Fin (n t)) :
    blockRankTwoMatrix n p q = (1 / 2 : ℝ) * (((n p.1 : ℝ))⁻¹ + ((n q.1 : ℝ))⁻¹) := by
  unfold blockRankTwoMatrix; rfl

/-- Centered block distance matrix `M` defined by Eq. (11). -/
def blockSlackMatrix {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) :
    Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ :=
  fun p q ↦
    D p q +
      (1 / 2 : ℝ) * ((((n p.1 : ℝ)) ^ 2)⁻¹ *
        (onesVec (Fin (n p.1)) ⬝ᵥ (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1)))) -
        2 * ((n p.1 : ℝ))⁻¹ * (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1))) p.2) +
      (1 / 2 : ℝ) * ((((n q.1 : ℝ)) ^ 2)⁻¹ *
        (onesVec (Fin (n q.1)) ⬝ᵥ (blockOf D q.1 q.1 *ᵥ onesVec (Fin (n q.1)))) -
        2 * ((n q.1 : ℝ))⁻¹ * (blockOf D q.1 q.1 *ᵥ onesVec (Fin (n q.1))) q.2)

theorem blockSlackMatrix_apply {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ)
    (p q : Σ t : Fin k, Fin (n t)) :
    blockSlackMatrix D p q =
      D p q +
        (1 / 2 : ℝ) * ((((n p.1 : ℝ)) ^ 2)⁻¹ *
          (onesVec (Fin (n p.1)) ⬝ᵥ (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1)))) -
          2 * ((n p.1 : ℝ))⁻¹ * (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1))) p.2) +
        (1 / 2 : ℝ) * ((((n q.1 : ℝ)) ^ 2)⁻¹ *
          (onesVec (Fin (n q.1)) ⬝ᵥ (blockOf D q.1 q.1 *ᵥ onesVec (Fin (n q.1)))) -
          2 * ((n q.1 : ℝ))⁻¹ * (blockOf D q.1 q.1 *ᵥ onesVec (Fin (n q.1))) q.2) := by
  unfold blockSlackMatrix; rfl

/-- Optimal dual vector `α_{a,r}` as a function of `z` from Theorem 4(c). -/
def optimalAlpha {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (z : ℝ) :
    (Σ t : Fin k, Fin (n t)) → ℝ :=
  fun p ↦ -((n p.1 : ℝ))⁻¹ * z +
    (((n p.1 : ℝ)) ^ 2)⁻¹ *
      (onesVec (Fin (n p.1)) ⬝ᵥ (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1)))) -
    2 * ((n p.1 : ℝ))⁻¹ * (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1))) p.2

theorem optimalAlpha_apply {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (z : ℝ)
    (p : Σ t : Fin k, Fin (n t)) :
    optimalAlpha D z p = -((n p.1 : ℝ))⁻¹ * z +
      (((n p.1 : ℝ)) ^ 2)⁻¹ *
        (onesVec (Fin (n p.1)) ⬝ᵥ (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1)))) -
      2 * ((n p.1 : ℝ))⁻¹ * (blockOf D p.1 p.1 *ᵥ onesVec (Fin (n p.1))) p.2 := by
  unfold optimalAlpha; rfl

/-- Dual scalar `z = \min_{a \ne b} \frac{2 n_a}{n_a + n_b} \min(M^{(a,b)} 1)` from Eq. (13)
(with equality, defaulting to `0` when no off-diagonal pair exists). -/
def certificateZ {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) : ℝ :=
  let S := (Finset.univ.filter fun p : Σ a : Fin k, Σ _b : Fin k, Fin (n a) ↦ p.1 ≠ p.2.1)
  if hS : S.Nonempty then
    S.inf' hS fun p ↦
      (2 * (n p.1 : ℝ) / ((n p.1 : ℝ) + (n p.2.1 : ℝ))) *
        (blockOf (blockSlackMatrix D) p.1 p.2.1 *ᵥ onesVec (Fin (n p.2.1))) p.2.2
  else 0

theorem certificateZ_def {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) :
    certificateZ D =
      let S := (Finset.univ.filter fun p : Σ a : Fin k, Σ _b : Fin k, Fin (n a) ↦ p.1 ≠ p.2.1)
      if hS : S.Nonempty then
        S.inf' hS fun p ↦
          (2 * (n p.1 : ℝ) / ((n p.1 : ℝ) + (n p.2.1 : ℝ))) *
            (blockOf (blockSlackMatrix D) p.1 p.2.1 *ᵥ onesVec (Fin (n p.2.1))) p.2.2
      else 0 := by
  unfold certificateZ; rfl

/-- Certificate margin vector `u_{(a,b)} = M^{(a,b)} 1 - z \frac{n_a + n_b}{2 n_a} 1`
from Eq. (14). -/
def certificateVec {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (a b : Fin k) :
    Fin (n a) → ℝ :=
  fun i ↦ (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b))) i -
    certificateZ D * (((n a : ℝ) + (n b : ℝ)) / (2 * (n a : ℝ)))

theorem certificateVec_apply {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ)
    (a b : Fin k) (i : Fin (n a)) :
    certificateVec D a b i =
      (blockOf (blockSlackMatrix D) a b *ᵥ onesVec (Fin (n b))) i -
        certificateZ D * (((n a : ℝ) + (n b : ℝ)) / (2 * (n a : ℝ))) := by
  unfold certificateVec; rfl

/-- Normalization scalar `\rho_{(a,b)} = u_{(a,b)}ᵀ 1` from Eq. (14). -/
def certificateRho {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (a b : Fin k) : ℝ :=
  certificateVec D a b ⬝ᵥ onesVec (Fin (n a))

theorem certificateRho_def {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (a b : Fin k) :
    certificateRho D a b = certificateVec D a b ⬝ᵥ onesVec (Fin (n a)) := by
  unfold certificateRho; rfl

/-- Off-diagonal dual certificate matrix `B` with `B^{(a,a)} = 0` and
`B^{(a,b)} = \rho_{(b,a)}^{-1} u_{(a,b)} u_{(b,a)}ᵀ` for `a ≠ b` from Eq. (14). -/
def certificateOffDiag {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) :
    Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ :=
  fun p q ↦
    if p.1 = q.1 then 0
    else (certificateRho D q.1 p.1)⁻¹ * certificateVec D p.1 q.1 p.2 * certificateVec D q.1 p.1 q.2

theorem certificateOffDiag_apply {k : ℕ} {n : Fin k → ℕ}
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ)
    (p q : Σ t : Fin k, Fin (n t)) :
    certificateOffDiag D p q =
      if p.1 = q.1 then 0
      else (certificateRho D q.1 p.1)⁻¹ *
        certificateVec D p.1 q.1 p.2 * certificateVec D q.1 p.1 q.2 := by
  unfold certificateOffDiag; rfl

/-- Orthogonal projection `P_1 = d^{-1} 1 1ᵀ` onto `span{1}` in `ℝ^d`. -/
def projSpanOnes (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun _ _ ↦ ((d : ℝ))⁻¹

@[simp]
theorem projSpanOnes_apply (d : ℕ) (i j : Fin d) :
    projSpanOnes d i j = ((d : ℝ))⁻¹ := by
  unfold projSpanOnes; rfl

/-- Orthogonal projection `P_{1^\perp} = I - d^{-1} 1 1ᵀ` onto `1^\perp` in `ℝ^d`. -/
def projOrthOnes (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) - projSpanOnes d

theorem projOrthOnes_def (d : ℕ) :
    projOrthOnes d = (1 : Matrix (Fin d) (Fin d) ℝ) - projSpanOnes d := by
  unfold projOrthOnes; rfl

@[simp]
theorem projOrthOnes_apply (d : ℕ) (i j : Fin d) :
    projOrthOnes d i j = (if i = j then 1 else 0) - ((d : ℝ))⁻¹ := by
  simp [projOrthOnes_def, Matrix.one_apply]

/-- Orthogonal projection `P_\Lambda` onto `\Lambda = \mathrm{span}\{1_a\}_{a=1}^k`. -/
def projClusterSpan {k : ℕ} (n : Fin k → ℕ) :
    Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ :=
  plantedPartitionMatrix n

theorem projClusterSpan_def {k : ℕ} (n : Fin k → ℕ) :
    projClusterSpan n = plantedPartitionMatrix n := by
  unfold projClusterSpan; rfl

@[simp]
theorem projClusterSpan_apply {k : ℕ} (n : Fin k → ℕ) (p q : Σ t : Fin k, Fin (n t)) :
    projClusterSpan n p q = if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0 := by
  simp [projClusterSpan_def]

/-- Orthogonal projection `P_{\Lambda^\perp} = I - P_\Lambda` onto `\Lambda^\perp`. -/
def projClusterOrth {k : ℕ} (n : Fin k → ℕ) :
    Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ :=
  (1 : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) - projClusterSpan n

theorem projClusterOrth_def {k : ℕ} (n : Fin k → ℕ) :
    projClusterOrth n =
      (1 : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) - projClusterSpan n := by
  unfold projClusterOrth; rfl

@[simp]
theorem projClusterOrth_apply {k : ℕ} (n : Fin k → ℕ) (p q : Σ t : Fin k, Fin (n t)) :
    projClusterOrth n p q =
      (if p = q then 1 else 0) - (if p.1 = q.1 then ((n p.1 : ℝ))⁻¹ else 0) := by
  simp [projClusterOrth_def, Matrix.one_apply]

/-- Centered sample matrix `\Psi` whose `(a, i)`-th column is `x_{a,i} - c_a`
(Corollary 7). -/
def centeredPointMatrix {k m : ℕ} {n : Fin k → ℕ}
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Σ t : Fin k, Fin (n t)) ℝ :=
  fun coord p ↦ (x p - clusterCentroid (fun i : Fin (n p.1) ↦ x ⟨p.1, i⟩) Finset.univ).ofLp coord

theorem centeredPointMatrix_apply {k m : ℕ} {n : Fin k → ℕ}
    (x : (Σ t : Fin k, Fin (n t)) → EuclideanSpace ℝ (Fin m))
    (coord : Fin m) (p : Σ t : Fin k, Fin (n t)) :
    centeredPointMatrix x coord p =
      (x p - clusterCentroid (fun i : Fin (n p.1) ↦ x ⟨p.1, i⟩) Finset.univ).ofLp coord := by
  unfold centeredPointMatrix; rfl

end DualCertificateDefs

/-! ### 4. Center Separation, Condition Number, and Stochastic Ball Model -/

section StochasticBallDefs

/-- Minimum pairwise distance `\Delta = \min_{a \ne b} ‖\gamma_a - \gamma_b‖` between distinct
ball centers (`0` if `k < 2`). -/
def minCenterDist {k m : ℕ} (γ : Fin k → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let S := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
  if hS : S.Nonempty then S.inf' hS fun p ↦ ‖γ p.1 - γ p.2‖ else 0

theorem minCenterDist_def {k m : ℕ} (γ : Fin k → EuclideanSpace ℝ (Fin m)) :
    minCenterDist γ =
      let S := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
      if hS : S.Nonempty then S.inf' hS fun p ↦ ‖γ p.1 - γ p.2‖ else 0 := by
  unfold minCenterDist; rfl

/-- Maximum pairwise distance `\max_{a \ne b} ‖\gamma_a - \gamma_b‖` between distinct
ball centers (`0` if `k < 2`). -/
def maxCenterDist {k m : ℕ} (γ : Fin k → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let S := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
  if hS : S.Nonempty then S.sup' hS fun p ↦ ‖γ p.1 - γ p.2‖ else 0

theorem maxCenterDist_def {k m : ℕ} (γ : Fin k → EuclideanSpace ℝ (Fin m)) :
    maxCenterDist γ =
      let S := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
      if hS : S.Nonempty then S.sup' hS fun p ↦ ‖γ p.1 - γ p.2‖ else 0 := by
  unfold maxCenterDist; rfl

/-- Condition number `\mathrm{Cond}(\gamma) = \max_{a \ne b} ‖\gamma_a - \gamma_b‖^2 /
\min_{a \ne b} ‖\gamma_a - \gamma_b‖^2` from Theorem 2. -/
def centerCond {k m : ℕ} (γ : Fin k → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (maxCenterDist γ) ^ 2 / (minCenterDist γ) ^ 2

theorem centerCond_def {k m : ℕ} (γ : Fin k → EuclideanSpace ℝ (Fin m)) :
    centerCond γ = (maxCenterDist γ) ^ 2 / (minCenterDist γ) ^ 2 := by
  unfold centerCond; rfl

/-- A probability distribution `\mathcal{D}` on `\mathbb{R}^m` is an admissible ball
distribution (Definition 1) if it is a probability measure supported on the closed unit ball
`‖r‖ ≤ 1` a.s., invariant under orthogonal transformations `O(m)`, and assigns positive
probability to every boundary shell `1 - \varepsilon ≤ ‖r‖` (`\varepsilon > 0`). -/
def IsStochasticBallLaw {m : ℕ} (D : Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsProbabilityMeasure D ∧
    (∀ᵐ r ∂D, ‖r‖ ≤ 1) ∧
    (∀ U : Matrix.orthogonalGroup (Fin m) ℝ, D.map (Matrix.toEuclideanLin U.1) = D) ∧
    (∀ ε : ℝ, 0 < ε → 0 < D.real {r | 1 - ε ≤ ‖r‖})

theorem isStochasticBallLaw_def {m : ℕ} (D : Measure (EuclideanSpace ℝ (Fin m))) :
    IsStochasticBallLaw D ↔
      IsProbabilityMeasure D ∧
        (∀ᵐ r ∂D, ‖r‖ ≤ 1) ∧
        (∀ U : Matrix.orthogonalGroup (Fin m) ℝ, D.map (Matrix.toEuclideanLin U.1) = D) ∧
        (∀ ε : ℝ, 0 < ε → 0 < D.real {r | 1 - ε ≤ ‖r‖}) := by
  unfold IsStochasticBallLaw; rfl

/-- Sample realization `(r_{a,i})_{a \in \mathrm{Fin}\,k,\, i \in \mathrm{Fin}\,n}` of the
`(\mathcal{D}, \gamma, n)`-stochastic ball model on a probability space `(\Omega, \mathbb{P})`
(Definition 1). -/
def IsStochasticBallSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k m n : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin m)))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsProbabilityMeasure P ∧
    IsStochasticBallLaw D ∧
    (∀ a : Fin k, ∀ i : Fin n, Measurable (r a i)) ∧
    (∀ a : Fin k, ∀ i : Fin n, P.map (r a i) = D) ∧
    ProbabilityTheory.iIndepFun (fun p : Fin k × Fin n ↦ r p.1 p.2) P

theorem isStochasticBallSample_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k m n : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin m)))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) :
    IsStochasticBallSample P D r ↔
      IsProbabilityMeasure P ∧
        IsStochasticBallLaw D ∧
        (∀ a : Fin k, ∀ i : Fin n, Measurable (r a i)) ∧
        (∀ a : Fin k, ∀ i : Fin n, P.map (r a i) = D) ∧
        ProbabilityTheory.iIndepFun (fun p : Fin k × Fin n ↦ r p.1 p.2) P := by
  unfold IsStochasticBallSample; rfl

/-- Planted data points `x_{a,i}(\omega) = r_{a,i}(\omega) + \gamma_a` of the
`(\mathcal{D}, \gamma, n)`-stochastic ball model (Definition 1). -/
def stochasticBallPoint {Ω : Type*} {k m n : ℕ} (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    (Σ _ : Fin k, Fin n) → EuclideanSpace ℝ (Fin m) :=
  fun p ↦ r p.1 p.2 ω + γ p.1

@[simp]
theorem stochasticBallPoint_apply {Ω : Type*} {k m n : ℕ}
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) (p : Σ _ : Fin k, Fin n) :
    stochasticBallPoint γ r ω p = r p.1 p.2 ω + γ p.1 := by
  unfold stochasticBallPoint; rfl

end StochasticBallDefs

end Papers.arxiv_1505_04778
