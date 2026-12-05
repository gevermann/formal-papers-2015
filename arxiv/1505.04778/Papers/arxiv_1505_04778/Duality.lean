/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Iguchi, Dustin G. Mixon, Jesse
   Peterson, Soledad Villar, "On the tightness of an SDP relaxation of k-means",
   arXiv:1505.04778 (v1), https://arxiv.org/abs/1505.04778. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
module

public import Papers.arxiv_1505_04778.Defs
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Data.List.TFAE

/-!
# SDP Relaxation Duality and Integral Optimality for $k$-Means

Formalization of Section 2 (`\ref{sec:background}`) of Takayuki Iguchi, Dustin G. Mixon,
Jesse Peterson, and Soledad Villar, *On the tightness of an SDP relaxation of $k$-means*
(`arXiv:1505.04778v1`), establishing:

1. **Objective equivalence & SDP relaxation feasibility (Eqs. (1)–(3))**:
   `kmeansPairwiseObj_eq_two_mul_kmeansObj`, `isPrimalFeasible_partitionMatrix`,
   `neg_trace_sqDistMatrix_mul_partitionMatrix`, and `isPrimalFeasible_plantedPartitionMatrix`.
2. **Weak duality & complementary slackness (Eqs. (3)–(6), Theorem 3)**:
   `weak_duality`, `complementary_slackness_iff`, `dualObj_optimalAlpha_eq`, and
   `isPrimalOptimal_of_dualFeasible_optimalAlpha`.
3. **Strong duality (Theorem 3) & Theorem 4**:
   `strong_duality_exists_dualOptimal` and `integral_optimality_tfae`.

## Main declarations

- `kmeansPairwiseObj_eq_two_mul_kmeansObj`
- `isPrimalFeasible_partitionMatrix`
- `neg_trace_sqDistMatrix_mul_partitionMatrix`
- `isPrimalFeasible_plantedPartitionMatrix`
- `weak_duality`
- `complementary_slackness_iff`
- `dualObj_optimalAlpha_eq`
- `isPrimalOptimal_of_dualFeasible_optimalAlpha`
- `strong_duality_exists_dualOptimal`
- `integral_optimality_tfae`

## Source correspondence

- `clustering_2015_05_16.tex`:
  - Eqs. (1)–(2) (`\eqref{kmeans}` and `\eqref{eq.kmeans}`):
    `kmeansPairwiseObj_eq_two_mul_kmeansObj`.
  - Eq. (3) (`\eqref{eq.kmeansSDP}`): `isPrimalFeasible_partitionMatrix`,
    `neg_trace_sqDistMatrix_mul_partitionMatrix`, `isPrimalFeasible_plantedPartitionMatrix`.
  - Eqs. (4)–(6) (`\eqref{eq.primal}`, `\eqref{eq.dual}`, `\eqref{eq.kmeansSDPdual}`) and
    Theorem 3 (Section 2 conic duality theorem): `weak_duality`, `complementary_slackness_iff`,
    `dualObj_optimalAlpha_eq`, `isPrimalOptimal_of_dualFeasible_optimalAlpha`,
    `strong_duality_exists_dualOptimal`.
  - Theorem 4: `integral_optimality_tfae`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_1505_04778

/-! ### 1. Objective Equivalence and SDP Relaxation Feasibility (Eqs. (1)–(3)) -/

section ObjectiveAndRelaxation

private lemma sum_sub_clusterCentroid_eq_zero {ι : Type*} {m : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin m)) {S : Finset ι} (hS : S.Nonempty) :
    ∑ i ∈ S, (x i - clusterCentroid x S) = 0 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ S.card,
    clusterCentroid_def, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

private lemma sum_pairwise_sq_dist_eq_two_mul_sum_centroid {ι : Type*} {m : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin m)) (S : Finset ι) :
    ((S.card : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ S, ‖x i - x j‖ ^ 2 =
      2 * ∑ i ∈ S, ‖x i - clusterCentroid x S‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    set c := clusterCentroid x S
    set y : ι → EuclideanSpace ℝ (Fin m) := fun i ↦ x i - c
    have hy_sum : ∑ i ∈ S, y i = 0 := sum_sub_clusterCentroid_eq_zero x hS
    have hdiff : ∀ i j : ι, ‖x i - x j‖ ^ 2 = ‖y i‖ ^ 2 - 2 * inner ℝ (y i) (y j) + ‖y j‖ ^ 2 := by
      intro i j
      have hsub : x i - x j = y i - y j := by simp [y, sub_sub_sub_cancel_right]
      rw [hsub, norm_sub_sq_real]
    have hsum_ij : ∑ i ∈ S, ∑ j ∈ S, ‖x i - x j‖ ^ 2 =
        2 * (S.card : ℝ) * ∑ i ∈ S, ‖y i‖ ^ 2 := by
      simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i ∈ S, ∑ _j ∈ S, ‖y i‖ ^ 2 = (S.card : ℝ) * ∑ i ∈ S, ‖y i‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      have h2 : ∑ _i ∈ S, ∑ j ∈ S, ‖y j‖ ^ 2 = (S.card : ℝ) * ∑ i ∈ S, ‖y i‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h3 : ∑ i ∈ S, ∑ j ∈ S, 2 * inner ℝ (y i) (y j) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← inner_sum, hy_sum, inner_zero_right, mul_zero]
      rw [h1, h2, h3]
      ring
    rw [hsum_ij]
    dsimp [y]
    field_simp [hcard]

/-- Equivalence between the pairwise squared-distance $k$-means objective Eq. (2) and twice
the centroid-based $k$-means objective Eq. (1). -/
theorem kmeansPairwiseObj_eq_two_mul_kmeansObj {ι : Type*} {m : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin m)) {k : ℕ} (A : Fin k → Finset ι) :
    kmeansPairwiseObj x A = 2 * kmeansObj x A := by
  rw [kmeansPairwiseObj_def, kmeansObj_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ sum_pairwise_sq_dist_eq_two_mul_sum_centroid x (A a)

private lemma partitionMatrix_apply {ι : Type*} [DecidableEq ι] {k : ℕ} (A : Fin k → Finset ι)
    (i j : ι) :
    partitionMatrix A i j =
      ∑ a : Fin k, (((A a).card : ℝ))⁻¹ *
        ((if i ∈ A a then (1 : ℝ) else 0) * (if j ∈ A a then (1 : ℝ) else 0)) := by
  simp [partitionMatrix_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Set.indicator_apply, smul_eq_mul]

/-- The normalized cluster-indicator matrix `partitionMatrix A` of any partition `A` of `ι`
into `k` nonempty pairwise-disjoint clusters is primal feasible in Eq. (3). -/
theorem isPrimalFeasible_partitionMatrix {ι : Type*} [Fintype ι]
    {k : ℕ} (A : Fin k → Finset ι)
    (hne : ∀ a, (A a).Nonempty)
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hcover : ∀ i : ι, ∃ a : Fin k, i ∈ A a) :
    IsPrimalFeasible k (partitionMatrix A) := by
  classical
  let v : Fin k → ι → ℝ := fun a ↦ Set.indicator (A a : Set ι) fun _ ↦ (1 : ℝ)
  have hv_card : ∀ a : Fin k, ∑ i : ι, v a i * v a i = (A a).card := by
    intro a
    have hterm : ∀ i : ι, v a i * v a i = if i ∈ A a then (1 : ℝ) else 0 := fun i ↦ by
      simp only [v, Set.indicator_apply, Finset.mem_coe]
      split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hv_sum : ∀ a : Fin k, ∑ i : ι, v a i = (A a).card := by
    intro a
    have hterm : ∀ i : ι, v a i = if i ∈ A a then (1 : ℝ) else 0 := fun i ↦ by
      simp only [v, Set.indicator_apply, Finset.mem_coe]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard_ne : ∀ a : Fin k, ((A a).card : ℝ) ≠ 0 := fun a ↦
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hne a))
  rw [isPrimalFeasible_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partitionMatrix_def]
    refine Matrix.posSemidef_sum Finset.univ fun a _ ↦ ?_
    exact (Matrix.posSemidef_vecMulVec_self_star (v a)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  · rw [partitionMatrix_def, Matrix.trace_sum]
    have htr : ∀ a : Fin k,
        ((((A a).card : ℝ))⁻¹ • Matrix.vecMulVec (v a) (v a)).trace = 1 := fun a ↦ by
      rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct, hv_card a, smul_eq_mul,
        inv_mul_cancel₀ (hcard_ne a)]
    refine (Finset.sum_congr rfl fun a _ ↦ htr a).trans ?_
    simp
  · ext i
    obtain ⟨a₀, ha₀⟩ := hcover i
    simp only [Matrix.mulVec, dotProduct, partitionMatrix_apply, onesVec_apply, mul_one]
    rw [Finset.sum_comm]
    have hterm : ∀ a : Fin k,
        (∑ j : ι, (((A a).card : ℝ))⁻¹ *
          ((if i ∈ A a then (1 : ℝ) else 0) * (if j ∈ A a then (1 : ℝ) else 0))) =
        if a = a₀ then 1 else 0 := by
      intro a
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hsumj : (∑ j : ι, if j ∈ A a then (1 : ℝ) else 0) = (A a).card := by
        simp
      rw [hsumj]
      by_cases ha : a = a₀
      · subst ha
        simp [ha₀, inv_mul_cancel₀ (hcard_ne a)]
      · have hnot : i ∉ A a := fun hia ↦
          Finset.disjoint_left.mp (hdisj ha) hia ha₀
        simp [ha, hnot]
    simp_rw [hterm]
    simp
  · intro i j
    rw [partitionMatrix_apply]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have h1 : 0 ≤ (((A a).card : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have h2 : 0 ≤ (if i ∈ A a then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h3 : 0 ≤ (if j ∈ A a then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact mul_nonneg h1 (mul_nonneg h2 h3)

/-- Evaluating the primal SDP objective `-\mathrm{Tr}(D X)` at `partitionMatrix A` equals
`-kmeansPairwiseObj x A` (Eq. (3) relaxation property). -/
theorem neg_trace_sqDistMatrix_mul_partitionMatrix {ι : Type*} [Fintype ι]
    {m : ℕ} (x : ι → EuclideanSpace ℝ (Fin m)) {k : ℕ} (A : Fin k → Finset ι) :
    -(sqDistMatrix x * partitionMatrix A).trace = -kmeansPairwiseObj x A := by
  classical
  congr 1
  rw [partitionMatrix_def, Finset.mul_sum, Matrix.trace_sum, kmeansPairwiseObj_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Set.indicator_apply, Finset.mem_coe, sqDistMatrix_apply]
  have hswap : ∀ i j : ι,
      ‖x i - x j‖ ^ 2 * ((if j ∈ A a then (1 : ℝ) else 0) * (if i ∈ A a then (1 : ℝ) else 0)) =
      if i ∈ A a then (if j ∈ A a then ‖x i - x j‖ ^ 2 else 0) else 0 := by
    intro i j
    split_ifs <;> ring
  have hfilter : ∀ i : ι,
      (∑ j : ι, if i ∈ A a then (if j ∈ A a then ‖x i - x j‖ ^ 2 else 0) else 0) =
      if i ∈ A a then ∑ j ∈ A a, ‖x i - x j‖ ^ 2 else 0 := fun i ↦ by
    by_cases hi : i ∈ A a
    · simp [hi]
    · simp [hi]
  simp_rw [hswap, hfilter]
  simp

/-- For positive cluster sizes `n : Fin k → ℕ` (`1 ≤ n a`), the planted cluster matrix
`plantedPartitionMatrix n` is primal feasible in the $k$-means SDP relaxation Eq. (3). -/
theorem isPrimalFeasible_plantedPartitionMatrix {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a) :
    IsPrimalFeasible k (plantedPartitionMatrix n) := by
  have hdecomp : plantedPartitionMatrix n =
      ∑ a : Fin k, ((n a : ℝ))⁻¹ •
        Matrix.vecMulVec (clusterIndicator n a) (clusterIndicator n a) := by
    ext p q
    simp only [plantedPartitionMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, clusterIndicator_apply, smul_eq_mul]
    by_cases hpq : p.1 = q.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq h, Finset.sum_eq_single p.1]
      · simp [hpq]
      · intro a _ ha
        have hpa : p.1 ≠ a := ha.symm
        simp [hpa]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p.1))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hpa : p.1 = a
      · have hqa : q.1 ≠ a := fun hqa ↦ hpq (hpa.trans hqa.symm)
        simp [hpa, hqa]
      · simp [hpa]
  have hcard_ne : ∀ a : Fin k, (n a : ℝ) ≠ 0 := fun a ↦
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hn a))
  rw [isPrimalFeasible_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdecomp]
    refine Matrix.posSemidef_sum Finset.univ fun a _ ↦ ?_
    exact (Matrix.posSemidef_vecMulVec_self_star (clusterIndicator n a)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  · rw [hdecomp, Matrix.trace_sum]
    have htr : ∀ a : Fin k,
        (((n a : ℝ))⁻¹ • Matrix.vecMulVec (clusterIndicator n a) (clusterIndicator n a)).trace =
          1 := fun a ↦ by
      rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct]
      have hdot : ∑ p : Σ t : Fin k, Fin (n t),
          clusterIndicator n a p * clusterIndicator n a p = (n a : ℝ) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single a]
        · simp [clusterIndicator_apply]
        · intro b _ hba
          simp [clusterIndicator_apply, hba]
        · intro ha
          exact False.elim (ha (Finset.mem_univ a))
      rw [hdot, smul_eq_mul, inv_mul_cancel₀ (hcard_ne a)]
    simp [htr]
  · ext p
    simp only [Matrix.mulVec, dotProduct, plantedPartitionMatrix_apply, onesVec_apply, mul_one]
    rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
    · simp [mul_inv_cancel₀ (hcard_ne p.1)]
    · intro b _ hba
      have hpb : p.1 ≠ b := hba.symm
      simp [hpb]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p.1))
  · intro p q
    rw [plantedPartitionMatrix_apply]
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl

end ObjectiveAndRelaxation

/-! ### 2. Weak Duality and Complementary Slackness (Eqs. (3)–(6), Theorem 3) -/

section WeakDualityAndComplementarySlackness

private lemma trace_dualSlackMatrix_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {k : ℕ} {X : Matrix ι ι ℝ} (hX : IsPrimalFeasible k X)
    (z : ℝ) (α : ι → ℝ) (β : Matrix ι ι ℝ) :
    (dualSlackMatrix D z α β * X).trace =
      dualObj k z α + (D * X).trace - ∑ i : ι, ∑ j : ι, β i j * X i j := by
  obtain ⟨hXpsd, hXtr, hXones, _⟩ := (isPrimalFeasible_def k X).mp hX
  have hXsymm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hXpsd.isHermitian
  have hXrow : ∀ i : ι, ∑ j : ι, X i j = 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hXones i
  have hXcol : ∀ j : ι, ∑ i : ι, X i j = 1 := fun j ↦ by
    have hsymm_col : ∀ i : ι, X i j = X j i := fun i ↦ by
      simpa using congrFun (congrFun hXsymm j) i
    simp_rw [hsymm_col]
    exact hXrow j
  have htr_z : ((z • (1 : Matrix ι ι ℝ)) * X).trace = (k : ℝ) * z := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hXtr, smul_eq_mul, mul_comm]
  have htr_α1 : (Matrix.vecMulVec α (onesVec ι) * X).trace = ∑ i : ι, α i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      onesVec_apply, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, hXcol i, mul_one]
  have htr_α2 : (Matrix.vecMulVec (onesVec ι) α * X).trace = ∑ i : ι, α i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      onesVec_apply, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, hXrow j, mul_one]
  have htr_β : (β * X).trace = ∑ i : ι, ∑ j : ι, β i j * X i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : X j i = X i j := by simpa using congrFun (congrFun hXsymm i) j
    rw [hji]
  have hexp : dualSlackMatrix D z α β * X =
      (z • (1 : Matrix ι ι ℝ)) * X +
        (1 / 2 : ℝ) • (Matrix.vecMulVec α (onesVec ι) * X +
          Matrix.vecMulVec (onesVec ι) α * X) - β * X + D * X := by
    rw [dualSlackMatrix_def, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.add_mul]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_add, htr_z, htr_α1, htr_α2, htr_β, dualObj_def, smul_eq_mul]
  ring

/-- Weak duality for the $k$-means SDP relaxation Eq. (3) and its dual Eq. (6):
for every primal feasible `X` and dual feasible `(z, α, β)`,
`-\mathrm{Tr}(D X) ≤ k z + \sum_i α_i`. -/
theorem weak_duality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {k : ℕ} {X : Matrix ι ι ℝ}
    (hX : IsPrimalFeasible k X) {z : ℝ} {α : ι → ℝ} {β : Matrix ι ι ℝ}
    (hD : IsDualFeasible D z α β) :
    -(D * X).trace ≤ dualObj k z α := by
  obtain ⟨hXpsd, _, _, hXnonneg⟩ := (isPrimalFeasible_def k X).mp hX
  obtain ⟨_, hβnonneg, hQpsd⟩ := (isDualFeasible_def D z α β).mp hD
  have hgap := trace_dualSlackMatrix_mul_eq D hX z α β
  have hQ_nonneg : 0 ≤ (dualSlackMatrix D z α β * X).trace := hQpsd.trace_mul_nonneg hXpsd
  have hβ_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, β i j * X i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hβnonneg i j) (hXnonneg i j)
  linarith

/-- Complementary slackness characterization of primal–dual optimality for Eqs. (3) and (6):
for primal feasible `X` and dual feasible `(z, α, β)`, `-\mathrm{Tr}(D X) = k z + \sum_i α_i`
if and only if `\mathrm{Tr}(Q X) = 0` and `\beta_{ij} X_{ij} = 0` for all `i, j`. -/
theorem complementary_slackness_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) {k : ℕ} {X : Matrix ι ι ℝ}
    (hX : IsPrimalFeasible k X) {z : ℝ} {α : ι → ℝ} {β : Matrix ι ι ℝ}
    (hD : IsDualFeasible D z α β) :
    -(D * X).trace = dualObj k z α ↔
      (dualSlackMatrix D z α β * X).trace = 0 ∧ ∀ i j, β i j * X i j = 0 := by
  obtain ⟨hXpsd, _, _, hXnonneg⟩ := (isPrimalFeasible_def k X).mp hX
  obtain ⟨_, hβnonneg, hQpsd⟩ := (isDualFeasible_def D z α β).mp hD
  have hgap := trace_dualSlackMatrix_mul_eq D hX z α β
  have hQ_nonneg : 0 ≤ (dualSlackMatrix D z α β * X).trace := hQpsd.trace_mul_nonneg hXpsd
  have hβ_term_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ ∑ j : ι, β i j * X i j := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβnonneg i j) (hXnonneg i j)
  have hβ_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, β i j * X i j :=
    Finset.sum_nonneg hβ_term_nonneg
  refine ⟨fun heq ↦ ?_, fun ⟨hQ0, hβ0⟩ ↦ ?_⟩
  · have hsum0 : (dualSlackMatrix D z α β * X).trace +
        ∑ i : ι, ∑ j : ι, β i j * X i j = 0 := by linarith
    have hQ0 : (dualSlackMatrix D z α β * X).trace = 0 := by linarith
    have hβsum0 : ∑ i : ι, ∑ j : ι, β i j * X i j = 0 := by linarith
    refine ⟨hQ0, fun i j ↦ ?_⟩
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hβ_term_nonneg).mp hβsum0 i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      mul_nonneg (hβnonneg i l) (hXnonneg i l)).mp hi0 j (Finset.mem_univ j)
  · have hβsum0 : ∑ i : ι, ∑ j : ι, β i j * X i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hβ0 i j
    linarith

/-- Evaluation of the dual objective at `α = optimalAlpha D z`:
`k z + \sum_{a, r} \alpha_{a,r} = -\mathrm{Tr}(D X)` for `X = plantedPartitionMatrix n`
when all cluster sizes satisfy `1 ≤ n a`. -/
theorem dualObj_optimalAlpha_eq {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (z : ℝ) :
    dualObj k z (optimalAlpha D z) = -(D * plantedPartitionMatrix n).trace := by
  have hcard_ne : ∀ a : Fin k, (n a : ℝ) ≠ 0 := fun a ↦
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hn a))
  have hsum_block : ∀ a : Fin k,
      ∑ r : Fin (n a), optimalAlpha D z ⟨a, r⟩ =
        -z - ((n a : ℝ))⁻¹ *
          (onesVec (Fin (n a)) ⬝ᵥ (blockOf D a a *ᵥ onesVec (Fin (n a)))) := by
    intro a
    have hrow : ∑ r : Fin (n a), (blockOf D a a *ᵥ onesVec (Fin (n a))) r =
        onesVec (Fin (n a)) ⬝ᵥ (blockOf D a a *ᵥ onesVec (Fin (n a))) := by
      simp [dotProduct, onesVec_apply]
    have hna : (n a : ℝ) ≠ 0 := hcard_ne a
    simp only [optimalAlpha_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hrow]
    field_simp [hna]
    have hconst : (∑ _i : Fin (n a),
        (onesVec (Fin (n a)) ⬝ᵥ (blockOf D a a *ᵥ onesVec (Fin (n a))))) =
        (n a : ℝ) * (onesVec (Fin (n a)) ⬝ᵥ (blockOf D a a *ᵥ onesVec (Fin (n a)))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    ring
  have htr : (D * plantedPartitionMatrix n).trace =
      ∑ a : Fin k, ((n a : ℝ))⁻¹ *
        (onesVec (Fin (n a)) ⬝ᵥ (blockOf D a a *ᵥ onesVec (Fin (n a)))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, plantedPartitionMatrix_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [Fintype.sum_sigma]
    have hinner : ∀ r : Fin (n a),
        (∑ b : Fin k, ∑ s : Fin (n b),
          D ⟨a, r⟩ ⟨b, s⟩ * (if b = a then ((n b : ℝ))⁻¹ else 0)) =
        ((n a : ℝ))⁻¹ * ∑ s : Fin (n a), D ⟨a, r⟩ ⟨a, s⟩ := fun r ↦ by
      rw [Finset.sum_eq_single a]
      · simp [mul_comm, Finset.mul_sum]
      · intro b _ hba
        simp [hba]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    simp_rw [hinner, ← Finset.mul_sum]
    simp [dotProduct, Matrix.mulVec, onesVec_apply, blockOf_apply]
  rw [dualObj_def, Fintype.sum_sigma]
  simp_rw [hsum_block, htr, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Sufficient dual-certificate optimality criterion: if `(z, optimalAlpha D z, β)` is dual
feasible for some `z` and `β`, then `plantedPartitionMatrix n` is primal optimal in Eq. (3). -/
theorem isPrimalOptimal_of_dualFeasible_optimalAlpha {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) {z : ℝ}
    {β : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ}
    (hD : IsDualFeasible D z (optimalAlpha D z) β) :
    IsPrimalOptimal D k (plantedPartitionMatrix n) := by
  rw [isPrimalOptimal_def]
  refine ⟨isPrimalFeasible_plantedPartitionMatrix hn, fun Y hY ↦ ?_⟩
  exact (weak_duality D hY hD).trans_eq (dualObj_optimalAlpha_eq hn D z)

end WeakDualityAndComplementarySlackness

/-! ### 3. Strong Duality (Theorem 3) and Integral Optimality Characterization (Theorem 4) -/

section StrongDualityAndIntegralOptimality

private lemma posSemidef_eq_zero_of_trace_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  classical
  have hMsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hdiag_nonneg : ∀ i : ι, 0 ≤ M i i := fun i ↦ by
    have h := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hdiag_zero : ∀ i : ι, M i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiag_nonneg j).mp htr i (Finset.mem_univ i)
  ext i j
  simp only [Matrix.zero_apply]
  let v : ι → ℝ := Pi.single i (1 : ℝ) + (-M i j) • Pi.single j (1 : ℝ)
  have hquad := hM.dotProduct_mulVec_nonneg v
  have hji : M j i = M i j := by simpa using congrFun (congrFun hMsymm i) j
  have hexp : v ⬝ᵥ (M *ᵥ v) = -2 * M i j ^ 2 := by
    simp only [v, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      add_mul, mul_add]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hdiag_zero i, hdiag_zero j, hji]
    ring
  rw [star_trivial, hexp] at hquad
  have hsq : M i j ^ 2 = 0 := by linarith [sq_nonneg (M i j)]
  exact sq_eq_zero_iff.mp hsq

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {v : ι → ℝ} (hv : v ⬝ᵥ (Q *ᵥ v) = 0) :
    Q *ᵥ v = 0 := by
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  set w : ι → ℝ := Q *ᵥ v
  have hsymm_vw : v ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
    simp only [dotProduct, Matrix.mulVec, w]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hqji : Q j i = Q i j := by simpa using congrFun (congrFun hQsymm i) j
    rw [hqji]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hwQv : w ⬝ᵥ (Q *ᵥ v) = w ⬝ᵥ w := rfl
  have hcross : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) := by
    intro t
    have h := hQ.dotProduct_mulVec_nonneg (v + t • w)
    have hexp : (v + t • w) ⬝ᵥ (Q *ᵥ (v + t • w)) =
        v ⬝ᵥ (Q *ᵥ v) + t * (w ⬝ᵥ (Q *ᵥ v)) + t * (v ⬝ᵥ (Q *ᵥ w)) +
          t ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) := by
      simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
      ring
    rw [star_trivial, hexp, hv, hsymm_vw, hwQv] at h
    linarith
  by_contra hw0
  have hex : ∃ i : ι, w i ≠ 0 := by
    by_contra! hall
    exact hw0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have ha : 0 < w ⬝ᵥ w := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let a : ℝ := w ⬝ᵥ w
  let b : ℝ := |w ⬝ᵥ (Q *ᵥ w)| + 1
  have hb : 0 < b := by positivity
  let t : ℝ := -a / b
  have ht_spec : 0 ≤ 2 * t * a + t ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) := hcross t
  have hquad_le : t ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) ≤ t ^ 2 * b :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (sq_nonneg t)
  have h1 : t ^ 2 * b = a ^ 2 / b := by
    have hb0 : b ≠ 0 := hb.ne'
    dsimp [t]
    field_simp [hb0]
  have h2 : 2 * t * a = -2 * (a ^ 2 / b) := by
    have hb0 : b ≠ 0 := hb.ne'
    dsimp [t]
    field_simp [hb0]
  have ha2 : 0 < a ^ 2 / b := div_pos (sq_pos_of_pos ha) hb
  linarith

private lemma posSemidef_of_abs_sum_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hDsymm : D.IsSymm) {z : ℝ}
    (hz : ∑ a : ι, ∑ b : ι, |D a b| ≤ z) :
    (z • (1 : Matrix ι ι ℝ) + D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isSymm_one.smul z).add hDsymm
  · rw [star_trivial]
    have hexp : v ⬝ᵥ ((z • (1 : Matrix ι ι ℝ) + D) *ᵥ v) =
        z * (∑ i : ι, v i ^ 2) + ∑ i : ι, ∑ j : ι, D i j * (v i * v j) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, smul_eq_mul, ← sq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp]
    have hbound : -(∑ i : ι, ∑ j : ι, |D i j| * ((1 / 2 : ℝ) * (v i ^ 2 + v j ^ 2))) ≤
        ∑ i : ι, ∑ j : ι, D i j * (v i * v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have habs : |D i j * (v i * v j)| ≤ |D i j| * ((1 / 2 : ℝ) * (v i ^ 2 + v j ^ 2)) := by
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      linarith [(abs_le.mp habs).1]
    have hsum_v : ∑ i : ι, ∑ j : ι, |D i j| * ((1 / 2 : ℝ) * (v i ^ 2 + v j ^ 2)) ≤
        (∑ a : ι, ∑ b : ι, |D a b|) * (∑ l : ι, v l ^ 2) := by
      have hterm : ∀ i j : ι,
          |D i j| * ((1 / 2 : ℝ) * (v i ^ 2 + v j ^ 2)) ≤
            |D i j| * (∑ l : ι, v l ^ 2) := fun i j ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hvi : v i ^ 2 ≤ ∑ l : ι, v l ^ 2 :=
          Finset.single_le_sum (fun l _ ↦ sq_nonneg (v l)) (Finset.mem_univ i)
        have hvj : v j ^ 2 ≤ ∑ l : ι, v l ^ 2 :=
          Finset.single_le_sum (fun l _ ↦ sq_nonneg (v l)) (Finset.mem_univ j)
        linarith
      calc ∑ i : ι, ∑ j : ι, |D i j| * ((1 / 2 : ℝ) * (v i ^ 2 + v j ^ 2))
        _ ≤ ∑ i : ι, ∑ j : ι, |D i j| * (∑ l : ι, v l ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (∑ a : ι, ∑ b : ι, |D a b|) * (∑ l : ι, v l ^ 2) := by
            simp_rw [← Finset.sum_mul]
    have hv_nonneg : 0 ≤ ∑ l : ι, v l ^ 2 := Finset.sum_nonneg fun l _ ↦ sq_nonneg _
    nlinarith

private lemma strong_duality_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hDsymm : D.IsSymm) {k : ℕ} (hkN : k = Fintype.card ι)
    {X : Matrix ι ι ℝ} (hX : IsPrimalOptimal D k X) :
    ∃ z α β, IsDualOptimal D k z α β ∧ dualObj k z α = -(D * X).trace := by
  obtain ⟨hXfeas, _⟩ := (isPrimalOptimal_def D k X).mp hX
  obtain ⟨_, hXtr, hXones, hXnonneg⟩ := (isPrimalFeasible_def k X).mp hXfeas
  have hXrow : ∀ i : ι, ∑ j : ι, X i j = 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hXones i
  have hXdiag_le : ∀ i : ι, X i i ≤ 1 := fun i ↦ by
    calc X i i ≤ ∑ j : ι, X i j :=
          Finset.single_le_sum (fun j _ ↦ hXnonneg i j) (Finset.mem_univ i)
      _ = 1 := hXrow i
  have hXdiag_eq : ∀ i : ι, X i i = 1 := by
    intro i
    by_contra hne
    have hlt : X i i < 1 := lt_of_le_of_ne (hXdiag_le i) hne
    have hsum_lt : X.trace < ∑ _j : ι, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ ↦ hXdiag_le j) ⟨i, Finset.mem_univ i, hlt⟩
    simp [hXtr, hkN] at hsum_lt
  have hXeq_one : X = (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hXdiag_eq i]
    · simp only [Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hle : X i i + X i j ≤ ∑ l : ι, X i l :=
        Finset.add_le_sum (fun l _ ↦ hXnonneg i l) (Finset.mem_univ i) (Finset.mem_univ j) hij
      linarith [hXdiag_eq i, hXrow i, hXnonneg i j]
  let C : ℝ := ∑ a : ι, ∑ b : ι, |D a b|
  let z : ℝ := -C
  let α : ι → ℝ := fun i ↦ -z - D i i
  let β : Matrix ι ι ℝ := fun i j ↦
    if i = j then 0 else -z + D i j - (1 / 2 : ℝ) * (D i i + D j j)
  have hβsymm : β.IsSymm := by
    ext i j
    change β j i = β i j
    dsimp [β]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hdij : D j i = D i j := by simpa using congrFun (congrFun hDsymm i) j
      simp only [hij, hji, ite_false, hdij]
      ring
  have hβnonneg : ∀ i j : ι, 0 ≤ β i j := by
    intro i j
    dsimp [β]
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hrow_i : |D i i| + |D i j| ≤ ∑ b : ι, |D i b| :=
        Finset.add_le_sum (f := fun b ↦ |D i b|) (fun b _ ↦ abs_nonneg _)
          (Finset.mem_univ i) (Finset.mem_univ j) hij
      have hrow_j : |D j j| ≤ ∑ b : ι, |D j b| :=
        Finset.single_le_sum (f := fun b ↦ |D j b|) (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hC_ge : (∑ b : ι, |D i b|) + (∑ b : ι, |D j b|) ≤ C :=
        Finset.add_le_sum (f := fun a ↦ ∑ b : ι, |D a b|)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _)
          (Finset.mem_univ i) (Finset.mem_univ j) hij
      have h1 : -|D i j| ≤ D i j := (abs_le.mp le_rfl).1
      have h2 : D i i ≤ |D i i| := le_abs_self _
      have h3 : D j j ≤ |D j j| := le_abs_self _
      dsimp [z]
      rw [neg_neg]
      linarith [abs_nonneg (D i i), abs_nonneg (D j j)]
  have hQzero : dualSlackMatrix D z α β = 0 := by
    ext i j
    rw [dualSlackMatrix_apply]
    dsimp [α, β]
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      ring
  have hDfeas : IsDualFeasible D z α β := by
    rw [isDualFeasible_def]
    refine ⟨hβsymm, hβnonneg, ?_⟩
    rw [hQzero]
    exact Matrix.PosSemidef.zero
  have hobj : dualObj k z α = -(D * X).trace := by
    rw [dualObj_def, hXeq_one, Matrix.mul_one, hkN]
    dsimp [α]
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Matrix.trace, Matrix.diag_apply]
    ring
  refine ⟨z, α, β, ?_, hobj⟩
  rw [isDualOptimal_def]
  refine ⟨hDfeas, fun z' α' β' hD' ↦ ?_⟩
  exact hobj.trans_le (weak_duality D hXfeas hD')

private lemma strong_duality_k_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hDsymm : D.IsSymm) {k : ℕ} (hk1 : k = 1) (h1N : 1 < Fintype.card ι)
    {X : Matrix ι ι ℝ} (hX : IsPrimalOptimal D k X) :
    ∃ z α β, IsDualOptimal D k z α β ∧ dualObj k z α = -(D * X).trace := by
  obtain ⟨hXfeas, _⟩ := (isPrimalOptimal_def D k X).mp hX
  obtain ⟨hXpsd, hXtr, hXones, _⟩ := (isPrimalFeasible_def k X).mp hXfeas
  have hXsymm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hXpsd.isHermitian
  let N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (lt_trans zero_lt_one h1N)
  have hNne : N ≠ 0 := hNpos.ne'
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let P : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - N⁻¹ • J
  have hPsymm : P.IsSymm := by
    ext i j
    simp [P, J, Matrix.one_apply, eq_comm]
  have hJX : J * X = J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]
    have hsum : ∑ l : ι, X l j = ∑ l : ι, X j l := Finset.sum_congr rfl fun l _ ↦ by
      simpa using congrFun (congrFun hXsymm j) l
    rw [hsum]
    simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hXones j
  have hXJ : X * J = J := by
    calc X * J = Xᵀ * Jᵀ := by rw [hXsymm]; rfl
      _ = (J * X)ᵀ := (Matrix.transpose_mul J X).symm
      _ = Jᵀ := by rw [hJX]
      _ = J := rfl
  have hJJ : J * J = N • J := by
    ext i j
    simp [Matrix.mul_apply, J, N]
  have hJP : J * P = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hJJ, smul_smul,
      inv_mul_cancel₀ hNne, one_smul, sub_self]
  have hPXP : P * X * P = X - N⁻¹ • J := by
    have hPX : P * X = X - N⁻¹ • J := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJX]
    rw [hPX, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hXJ,
      Matrix.smul_mul, hJP, smul_zero, sub_zero]
  have hPXP_psd : (P * X * P).PosSemidef := by
    have h := hXpsd.conjTranspose_mul_mul_same P
    have hPT : Pᵀ = P := hPsymm
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPT] at h
    exact h
  have hPXP_tr : (P * X * P).trace = 0 := by
    rw [hPXP, Matrix.trace_sub, Matrix.trace_smul, hXtr, hk1]
    have hJtr : J.trace = N := by simp [Matrix.trace, J, N]
    rw [hJtr, smul_eq_mul, inv_mul_cancel₀ hNne]
    norm_num
  have hXeq : X = N⁻¹ • J :=
    sub_eq_zero.mp (hPXP.symm.trans (posSemidef_eq_zero_of_trace_eq_zero hPXP_psd hPXP_tr))
  let sD : ℝ := ∑ a : ι, ∑ b : ι, D a b
  let rD : ι → ℝ := fun i ↦ ∑ j : ι, D i j
  let C : ℝ := ∑ a : ι, ∑ b : ι, |D a b|
  let z : ℝ := C + 1
  let α : ι → ℝ := fun i ↦ -N⁻¹ * z + (N ^ 2)⁻¹ * sD - 2 * N⁻¹ * rD i
  let β : Matrix ι ι ℝ := 0
  have hQ_eq : dualSlackMatrix D z α β = P * (z • (1 : Matrix ι ι ℝ) + D) * P := by
    ext i j
    rw [dualSlackMatrix_apply]
    have hP_entry : ∀ a b : ι, P a b = (if a = b then 1 else 0) - N⁻¹ := fun a b ↦ by
      simp [P, J, Matrix.one_apply]
    have hPDP : (P * (z • (1 : Matrix ι ι ℝ) + D) * P) i j =
        (if i = j then z else 0) - N⁻¹ * z + D i j - N⁻¹ * rD i - N⁻¹ * rD j + (N ^ 2)⁻¹ * sD := by
      have hsum_row : ∀ a c : ι,
          (∑ b : ι, ((if a = b then (1 : ℝ) else 0) - N⁻¹) *
            ((if b = c then z else 0) + D b c)) =
          (if a = c then z else 0) + D a c - N⁻¹ * z - N⁻¹ * rD c := by
        intro a c
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum,
          Finset.sum_add_distrib]
        have hcol_c : (∑ b : ι, D b c) = rD c := by
          dsimp [rD]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact congrFun (congrFun hDsymm c) b
        rw [hcol_c]
        ring
      have hmul_left : ∀ a c : ι,
          (P * (z • (1 : Matrix ι ι ℝ) + D)) a c =
            (if a = c then z else 0) + D a c - N⁻¹ * z - N⁻¹ * rD c := fun a c ↦ by
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, hP_entry]
        exact hsum_row a c
      simp only [Matrix.mul_apply, hmul_left, hP_entry]
      simp only [sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hNN : N * N⁻¹ = 1 := mul_inv_cancel₀ hNne
      have hsum1 : (∑ x : ι, D i x * ((if x = j then (1 : ℝ) else 0) - N⁻¹)) =
          D i j - rD i * N⁻¹ := by
        simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
        rfl
      have hsum3 : (∑ x : ι, N⁻¹ * rD x * ((if x = j then (1 : ℝ) else 0) - N⁻¹)) =
          N⁻¹ * rD j - N⁻¹ * sD * N⁻¹ := by
        simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      have hN_cast : (Fintype.card ι : ℝ) = N := rfl
      rw [hsum1, hsum3, hN_cast, sq, mul_inv]
      calc z * ((if i = j then 1 else 0) - N⁻¹) + (D i j - rD i * N⁻¹) -
            N⁻¹ * z * (1 - N * N⁻¹) - (N⁻¹ * rD j - N⁻¹ * sD * N⁻¹)
        _ = z * ((if i = j then 1 else 0) - N⁻¹) + (D i j - rD i * N⁻¹) -
              N⁻¹ * z * (1 - 1) - (N⁻¹ * rD j - N⁻¹ * sD * N⁻¹) := by rw [hNN]
        _ = (if i = j then z else 0) - N⁻¹ * z + D i j - N⁻¹ * rD i - N⁻¹ * rD j +
              (N⁻¹ * N⁻¹) * sD := by
            split_ifs <;> ring
    rw [hPDP]
    dsimp [α, β]
    simp only [sub_zero]
    ring
  have hQpsd : (dualSlackMatrix D z α β).PosSemidef := by
    rw [hQ_eq]
    have hinner : (z • (1 : Matrix ι ι ℝ) + D).PosSemidef :=
      posSemidef_of_abs_sum_bound D hDsymm (le_add_of_nonneg_right zero_le_one)
    have hPT : Pᵀ = P := hPsymm
    have h := hinner.conjTranspose_mul_mul_same P
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPT] at h
    exact h
  have hDfeas : IsDualFeasible D z α β := by
    rw [isDualFeasible_def]
    exact ⟨Matrix.isSymm_zero, fun _ _ ↦ le_rfl, hQpsd⟩
  have hobj : dualObj k z α = -(D * X).trace := by
    rw [dualObj_def, hk1, hXeq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hDJ : (D * J).trace = sD := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, J, sD]
    rw [hDJ]
    dsimp [α]
    have hrsum : (∑ i : ι, rD i) = sD := rfl
    simp only [Nat.cast_one, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hrsum]
    change z + (N * (-N⁻¹ * z) + N * ((N ^ 2)⁻¹ * sD) - 2 * N⁻¹ * sD) = -(N⁻¹ * sD)
    rw [sq, mul_inv]
    calc z + (N * (-N⁻¹ * z) + N * ((N⁻¹ * N⁻¹) * sD) - 2 * N⁻¹ * sD)
      _ = z - (N * N⁻¹) * z + (N * N⁻¹) * N⁻¹ * sD - 2 * N⁻¹ * sD := by ring
      _ = -(N⁻¹ * sD) := by rw [mul_inv_cancel₀ hNne]; ring
  refine ⟨z, α, β, ?_, hobj⟩
  rw [isDualOptimal_def]
  refine ⟨hDfeas, fun z' α' β' hD' ↦ ?_⟩
  exact hobj.trans_le (weak_duality D hXfeas hD')

private lemma strong_duality_interior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hDsymm : D.IsSymm) {k : ℕ} (hk2 : 2 ≤ k) (hkN : k < Fintype.card ι)
    {X : Matrix ι ι ℝ} (hX : IsPrimalOptimal D k X) :
    ∃ z α β, IsDualOptimal D k z α β ∧ dualObj k z α = -(D * X).trace := by
  obtain ⟨hXfeas, hXmax⟩ := (isPrimalOptimal_def D k X).mp hX
  obtain ⟨hXpsd, hXtr, hXones, hXnonneg⟩ := (isPrimalFeasible_def k X).mp hXfeas
  have hXsymm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hXpsd.isHermitian
  let E := WithLp 2 (Matrix.SymmFrobenius ι × EuclideanSpace ℝ (ι × ι))
  let F := WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι)))
  let K : ProperCone ℝ E := (ProperCone.psdCone ι).prodLp (ProperCone.nonnegOrthant (ι × ι))
  have hK_selfDual : K.IsSelfDual :=
    ProperCone.isSelfDual_prodLp_iff.mpr
      ⟨ProperCone.isSelfDual_psdCone ι, ProperCone.isSelfDual_nonnegOrthant (ι × ι)⟩
  let A_lin : E →ₗ[ℝ] F :=
    { toFun w := WithLp.toLp 2
        (w.fst.toMatrix.trace,
         WithLp.toLp 2
           (WithLp.toLp 2 (w.fst.toMatrix *ᵥ onesVec ι),
            WithLp.toLp 2 fun p : ι × ι ↦ w.fst.toMatrix p.1 p.2 - w.snd.ofLp p))
      map_add' w₁ w₂ := by
        dsimp only [E, F]
        apply (WithLp.equiv 2
          (ℝ × WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι)))).injective
        refine Prod.ext ?_ ?_
        · simp [-WithLp.ofLp_fst, WithLp.fst, WithLp.equiv_apply, WithLp.ofLp_add,
            Matrix.trace_add]
        · apply (WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι))).injective
          refine Prod.ext ?_ ?_
          · apply (WithLp.equiv 2 (ι → ℝ)).injective
            ext i
            simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, WithLp.fst, WithLp.snd,
              WithLp.equiv_apply, WithLp.ofLp_add, Matrix.add_mulVec]
          · apply (WithLp.equiv 2 (ι × ι → ℝ)).injective
            ext p
            simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, WithLp.fst, WithLp.snd,
              WithLp.equiv_apply, WithLp.ofLp_add, sub_add_sub_comm]
      map_smul' r w := by
        dsimp only [E, F]
        apply (WithLp.equiv 2
          (ℝ × WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι)))).injective
        refine Prod.ext ?_ ?_
        · simp [-WithLp.ofLp_fst, WithLp.fst, WithLp.equiv_apply, WithLp.ofLp_smul,
            Matrix.trace_smul]
        · apply (WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι))).injective
          refine Prod.ext ?_ ?_
          · apply (WithLp.equiv 2 (ι → ℝ)).injective
            ext i
            simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, WithLp.fst, WithLp.snd,
              WithLp.equiv_apply, WithLp.ofLp_smul, Matrix.smul_mulVec]
          · apply (WithLp.equiv 2 (ι × ι → ℝ)).injective
            ext p
            simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, WithLp.fst, WithLp.snd,
              WithLp.equiv_apply, WithLp.ofLp_smul, mul_sub] }
  let A : E →L[ℝ] F :=
    { toLinearMap := A_lin
      cont := LinearMap.continuous_of_finiteDimensional A_lin }
  let b : F := WithLp.toLp 2 ((k : ℝ), WithLp.toLp 2 (WithLp.toLp 2 (onesVec ι), 0))
  let c : E := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm D hDsymm, 0)
  let N : ℝ := (Fintype.card ι : ℝ)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
  have hk_ltN : (k : ℝ) < N := Nat.cast_lt.mpr hkN
  have hN_gt2 : (2 : ℝ) < N := lt_of_le_of_lt hk_ge2 hk_ltN
  have hN_pos : 0 < N := by linarith
  have hNm1_pos : 0 < N - 1 := by linarith
  let a : ℝ := ((k : ℝ) - 1) / (N - 1)
  let d : ℝ := (N - (k : ℝ)) / (N * (N - 1))
  have ha_pos : 0 < a := div_pos (by linarith) hNm1_pos
  have hd_pos : 0 < d := div_pos (by linarith) (mul_pos hN_pos hNm1_pos)
  let X₀ : Matrix ι ι ℝ := fun i j ↦ (if i = j then a else 0) + d
  have hX₀symm : X₀.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    dsimp [X₀]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hX₀posDef : X₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hX₀symm) fun v hv0 ↦ ?_
    rw [star_trivial]
    have hexp : v ⬝ᵥ (X₀ *ᵥ v) = a * (∑ i : ι, v i ^ 2) + d * (∑ i : ι, v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, X₀, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have h1 : (∑ x : ι, v x * (a * v x)) = ∑ x : ι, a * (v x * v x) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, ← Finset.mul_sum]
      ring
    rw [hexp]
    have hex : ∃ i : ι, v i ≠ 0 := by
      by_contra! hall
      exact hv0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum_pos : 0 < ∑ i : ι, v i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    nlinarith [sq_nonneg (∑ i : ι, v i)]
  let S₀ : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 fun p : ι × ι ↦ X₀ p.1 p.2
  let w₀ : E := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm X₀ hX₀symm, S₀)
  have hw₀_int : w₀ ∈ interior (K : Set E) := by
    rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
      ProperCone.mem_interior_nonnegOrthant_iff]
    refine ⟨?_, fun p ↦ ?_⟩
    · simpa [w₀] using hX₀posDef
    · dsimp [w₀, S₀, X₀]
      split_ifs <;> linarith
  have hAw₀ : A w₀ = b := by
    have hN0 : N ≠ 0 := hN_pos.ne'
    have hNm0 : N - 1 ≠ 0 := hNm1_pos.ne'
    have h1 : X₀.trace = (k : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, X₀, ite_true, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * a + N * d = (k : ℝ)
      dsimp [a, d]
      field_simp [hN0, hNm0]
      ring
    have h2 : X₀ *ᵥ onesVec ι = onesVec ι := by
      ext i
      dsimp [X₀]
      simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change a + N * d = 1
      dsimp [a, d]
      field_simp [hN0, hNm0]
      ring
    have h3 : (fun p : ι × ι ↦ X₀ p.1 p.2 - S₀.ofLp p) = 0 := by
      ext p
      simp [S₀]
    change WithLp.toLp 2
      (X₀.trace,
       WithLp.toLp 2
         (WithLp.toLp 2 (X₀ *ᵥ onesVec ι),
          WithLp.toLp 2 fun p : ι × ι ↦ X₀ p.1 p.2 - S₀.ofLp p)) =
      WithLp.toLp 2 ((k : ℝ), WithLp.toLp 2 (WithLp.toLp 2 (onesVec ι), 0))
    rw [h1, h2, h3]
    rfl
  have hP : K.HasPrimalSlater A b := ⟨w₀, hw₀_int, hAw₀⟩
  let C : ℝ := ∑ i : ι, ∑ j : ι, |D i j|
  let y₀ : F := WithLp.toLp 2 (-(C + 1), 0)
  have hy₀_mem : y₀ ∈ K.dualFeasible A c := by
    rw [ProperCone.mem_dualFeasible_iff]
    rw [hK_selfDual.innerDual_eq, hK_selfDual.mem_iff_forall_inner_nonneg]
    intro w hw
    obtain ⟨hw_psd, _⟩ := ProperCone.mem_prodLp_iff.mp hw
    rw [inner_sub_left, A.adjoint_inner_left, real_inner_comm (A w) y₀]
    have hcw : inner ℝ c w = (D * w.fst.toMatrix).trace := by
      change inner ℝ (Matrix.SymmFrobenius.ofIsSymm D hDsymm) w.fst +
        inner ℝ (0 : EuclideanSpace ℝ (ι × ι)) w.snd = (D * w.fst.toMatrix).trace
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        inner_zero_left, add_zero]
    have hAwy : inner ℝ (A w) y₀ = -(C + 1) * w.fst.toMatrix.trace := by
      change inner ℝ w.fst.toMatrix.trace (-(C + 1)) +
        inner ℝ (A w).snd (0 : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι))) = _
      rw [inner_zero_right, add_zero, RCLike.inner_apply, conj_trivial]
    rw [hcw, hAwy]
    have hQ0 : ((C + 1) • (1 : Matrix ι ι ℝ) + D).PosSemidef :=
      posSemidef_of_abs_sum_bound D hDsymm (le_add_of_nonneg_right zero_le_one)
    have htr_eq : (((C + 1) • (1 : Matrix ι ι ℝ) + D) * w.fst.toMatrix).trace =
        (D * w.fst.toMatrix).trace - -(C + 1) * w.fst.toMatrix.trace := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul]
      ring
    rw [← htr_eq]
    exact hQ0.trace_mul_nonneg hw_psd
  obtain ⟨y, hyOpt, hyVal⟩ :=
    hP.exists_isDualOptimal_of_dualFeasible_nonempty ⟨y₀, hy₀_mem⟩
  let z : ℝ := -y.fst
  let α : ι → ℝ := fun i ↦ -y.snd.fst.ofLp i
  let β : Matrix ι ι ℝ := fun i j ↦ (1 / 2 : ℝ) * (y.snd.snd.ofLp (i, j) + y.snd.snd.ofLp (j, i))
  have hβsymm : β.IsSymm := by
    ext i j
    change (1 / 2 : ℝ) * (y.snd.snd.ofLp (j, i) + y.snd.snd.ofLp (i, j)) =
      (1 / 2 : ℝ) * (y.snd.snd.ofLp (i, j) + y.snd.snd.ofLp (j, i))
    ring
  have hslack_id : ∀ w : E,
      inner ℝ (c - A.adjoint y) w =
        (dualSlackMatrix D z α β * w.fst.toMatrix).trace +
          ∑ p : ι × ι, y.snd.snd.ofLp p * w.snd.ofLp p := by
    intro w
    have hw_symm : w.fst.toMatrix.IsSymm := w.fst.isSymm_toMatrix
    rw [inner_sub_left, A.adjoint_inner_left, real_inner_comm (A w) y]
    have hcw : inner ℝ c w = ∑ i : ι, ∑ j : ι, D i j * w.fst.toMatrix i j := by
      change inner ℝ (Matrix.SymmFrobenius.ofIsSymm D hDsymm) w.fst +
        inner ℝ (0 : EuclideanSpace ℝ (ι × ι)) w.snd = _
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        inner_zero_left, add_zero, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : w.fst.toMatrix j i = w.fst.toMatrix i j := by
        simpa using congrFun (congrFun hw_symm i) j
      rw [hji]
    have hAwy : inner ℝ (A w) y =
        y.fst * w.fst.toMatrix.trace +
          (∑ i : ι, y.snd.fst.ofLp i * (w.fst.toMatrix *ᵥ onesVec ι) i) +
          (∑ p : ι × ι, y.snd.snd.ofLp p * (w.fst.toMatrix p.1 p.2 - w.snd.ofLp p)) := by
      change inner ℝ w.fst.toMatrix.trace y.fst +
        (inner ℝ (WithLp.toLp 2 (w.fst.toMatrix *ᵥ onesVec ι)) y.snd.fst +
         inner ℝ (WithLp.toLp 2 fun p : ι × ι ↦ w.fst.toMatrix p.1 p.2 - w.snd.ofLp p)
           y.snd.snd) = _
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      ring
    have hQtr : (dualSlackMatrix D z α β * w.fst.toMatrix).trace =
        ∑ i : ι, ∑ j : ι, dualSlackMatrix D z α β i j * w.fst.toMatrix i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : w.fst.toMatrix j i = w.fst.toMatrix i j := by
        simpa using congrFun (congrFun hw_symm i) j
      rw [hji]
    rw [hcw, hAwy, hQtr]
    have hterm_z : ∑ i : ι, ∑ j : ι, (if i = j then z else 0) * w.fst.toMatrix i j =
        -(y.fst * w.fst.toMatrix.trace) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, z]
      ring
    have hterm_α : ∑ i : ι, ∑ j : ι, ((1 / 2 : ℝ) * (α i + α j)) * w.fst.toMatrix i j =
        -(∑ i : ι, y.snd.fst.ofLp i * (w.fst.toMatrix *ᵥ onesVec ι) i) := by
      have h1 : ∑ i : ι, ∑ j : ι, α i * w.fst.toMatrix i j =
          -(∑ i : ι, y.snd.fst.ofLp i * (w.fst.toMatrix *ᵥ onesVec ι) i) := by
        simp only [α, Matrix.mulVec, dotProduct, onesVec_apply, mul_one, ← Finset.mul_sum,
          neg_mul, Finset.sum_neg_distrib]
      have h2 : ∑ i : ι, ∑ j : ι, α j * w.fst.toMatrix i j =
          -(∑ i : ι, y.snd.fst.ofLp i * (w.fst.toMatrix *ᵥ onesVec ι) i) := by
        rw [Finset.sum_comm]
        simp only [α, Matrix.mulVec, dotProduct, onesVec_apply, mul_one, ← Finset.mul_sum,
          neg_mul, Finset.sum_neg_distrib]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
        refine congrArg (y.snd.fst.ofLp j * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        simpa using congrFun (congrFun hw_symm j) i
      have hsplit : ∑ i : ι, ∑ j : ι, ((1 / 2 : ℝ) * (α i + α j)) * w.fst.toMatrix i j =
          (1 / 2 : ℝ) * ((∑ i : ι, ∑ j : ι, α i * w.fst.toMatrix i j) +
            (∑ i : ι, ∑ j : ι, α j * w.fst.toMatrix i j)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, h1, h2]
      ring
    have hterm_β : ∑ i : ι, ∑ j : ι, β i j * w.fst.toMatrix i j =
        ∑ p : ι × ι, y.snd.snd.ofLp p * w.fst.toMatrix p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∑ i : ι, ∑ j : ι, y.snd.snd.ofLp (i, j) * w.fst.toMatrix i j =
          ∑ i : ι, ∑ j : ι, y.snd.snd.ofLp (j, i) * w.fst.toMatrix i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hji : w.fst.toMatrix i j = w.fst.toMatrix j i := by
          simpa using congrFun (congrFun hw_symm j) i
        rw [hji]
      have hsplit : ∑ i : ι, ∑ j : ι, β i j * w.fst.toMatrix i j =
          (1 / 2 : ℝ) * ((∑ i : ι, ∑ j : ι, y.snd.snd.ofLp (i, j) * w.fst.toMatrix i j) +
            (∑ i : ι, ∑ j : ι, y.snd.snd.ofLp (j, i) * w.fst.toMatrix i j)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [β]
        ring
      rw [hsplit, ← h1]
      ring
    have hsumQ : ∑ i : ι, ∑ j : ι, dualSlackMatrix D z α β i j * w.fst.toMatrix i j =
        (∑ i : ι, ∑ j : ι, (if i = j then z else 0) * w.fst.toMatrix i j) +
        (∑ i : ι, ∑ j : ι, ((1 / 2 : ℝ) * (α i + α j)) * w.fst.toMatrix i j) -
        (∑ i : ι, ∑ j : ι, β i j * w.fst.toMatrix i j) +
        (∑ i : ι, ∑ j : ι, D i j * w.fst.toMatrix i j) := by
      simp only [dualSlackMatrix_apply, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    rw [hsumQ, hterm_z, hterm_α, hterm_β]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type]
    ring
  have hy_cone : c - A.adjoint y ∈ K := by
    have hmem := ProperCone.mem_dualFeasible_iff.mp hyOpt.1
    rwa [hK_selfDual.innerDual_eq] at hmem
  have hB_nonneg : ∀ p : ι × ι, 0 ≤ y.snd.snd.ofLp p := by
    intro p
    let s : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 (Pi.single p (1 : ℝ))
    have hs_mem : WithLp.toLp 2 ((0 : Matrix.SymmFrobenius ι), s) ∈ K := by
      rw [ProperCone.mem_prodLp_iff]
      refine ⟨(ProperCone.psdCone ι).zero_mem, fun q ↦ ?_⟩
      simp only [WithLp.toLp_snd, s, WithLp.ofLp_toLp, Pi.single_apply]
      split_ifs <;> norm_num
    have hnonneg := (hK_selfDual.mem_iff_forall_inner_nonneg.mp hy_cone) _ hs_mem
    rw [hslack_id] at hnonneg
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, Matrix.trace_zero,
      zero_add, s, WithLp.ofLp_toLp, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hnonneg
    exact hnonneg
  have hβnonneg : ∀ i j : ι, 0 ≤ β i j := fun i j ↦ by
    dsimp [β]
    linarith [hB_nonneg (i, j), hB_nonneg (j, i)]
  have hQpsd : (dualSlackMatrix D z α β).PosSemidef := by
    have hQsymm : (dualSlackMatrix D z α β).IsSymm := by
      ext i j
      rw [Matrix.transpose_apply, dualSlackMatrix_apply, dualSlackMatrix_apply]
      have hβji : β j i = β i j := by simpa using congrFun (congrFun hβsymm i) j
      have hDji : D j i = D i j := by simpa using congrFun (congrFun hDsymm i) j
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij, hβji, hDji]
        ring
    let Qsym : Matrix.SymmFrobenius ι := Matrix.SymmFrobenius.ofIsSymm _ hQsymm
    suffices hQmem : Qsym ∈ ProperCone.psdCone ι from ProperCone.mem_psdCone_iff.mp hQmem
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro M hM
    have hw_mem : WithLp.toLp 2 (M, (0 : EuclideanSpace ℝ (ι × ι))) ∈ K :=
      ProperCone.mem_prodLp_iff.mpr ⟨hM, (ProperCone.nonnegOrthant (ι × ι)).zero_mem⟩
    have hnonneg := (hK_selfDual.mem_iff_forall_inner_nonneg.mp hy_cone) _ hw_mem
    rw [hslack_id] at hnonneg
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero] at hnonneg
    simpa [Matrix.SymmFrobenius.inner_eq_trace_mul, Qsym] using hnonneg
  have hDfeas : IsDualFeasible D z α β := by
    rw [isDualFeasible_def]
    exact ⟨hβsymm, hβnonneg, hQpsd⟩
  let wX : E := WithLp.toLp 2
    (Matrix.SymmFrobenius.ofIsSymm X hXsymm, WithLp.toLp 2 fun p : ι × ι ↦ X p.1 p.2)
  have hwX_feas : wX ∈ K.primalFeasible A b := by
    rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_prodLp_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [wX] using hXpsd
    · intro p
      simpa [wX] using hXnonneg p.1 p.2
    · apply (WithLp.equiv 2
        (ℝ × WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι)))).injective
      refine Prod.ext hXtr ?_
      apply (WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι))).injective
      refine Prod.ext ?_ ?_
      · apply (WithLp.equiv 2 (ι → ℝ)).injective
        ext i
        exact congrFun hXones i
      · apply (WithLp.equiv 2 (ι × ι → ℝ)).injective
        ext p
        simp [A, A_lin, wX, b]
  have hprimal_eq : K.primalOptVal A b c = (((D * X).trace : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · have hle := ProperCone.primalOptVal_le_of_mem (K := K) (A := A) (b := b) (c := c) hwX_feas
      have hcwX : inner ℝ c wX = (D * X).trace := by
        change inner ℝ (Matrix.SymmFrobenius.ofIsSymm D hDsymm)
          (Matrix.SymmFrobenius.ofIsSymm X hXsymm) +
          inner ℝ (0 : EuclideanSpace ℝ (ι × ι)) _ = _
        rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, inner_zero_left, add_zero]
      rwa [hcwX] at hle
    · rw [ProperCone.le_primalOptVal_iff]
      intro w hw
      obtain ⟨⟨hw_psd, hw_nonneg⟩, hAw⟩ := ProperCone.mem_primalFeasible_iff.mp hw
      have hw_tr : w.fst.toMatrix.trace = (k : ℝ) := congrArg (fun u : F ↦ u.fst) hAw
      have hw_ones : w.fst.toMatrix *ᵥ onesVec ι = onesVec ι :=
        congrArg WithLp.ofLp (congrArg (fun u : F ↦ u.snd.fst) hAw)
      have hw_entry : ∀ i j : ι, 0 ≤ w.fst.toMatrix i j := fun i j ↦ by
        have hdiff : w.fst.toMatrix i j - w.snd.ofLp (i, j) = 0 :=
          congrFun (congrArg WithLp.ofLp (congrArg (fun u : F ↦ u.snd.snd) hAw)) (i, j)
        linarith [hw_nonneg (i, j)]
      have hw_feas : IsPrimalFeasible k w.fst.toMatrix := by
        rw [isPrimalFeasible_def]
        exact ⟨hw_psd, hw_tr, hw_ones, hw_entry⟩
      have hle_X := hXmax w.fst.toMatrix hw_feas
      have hcw : inner ℝ c w = (D * w.fst.toMatrix).trace := by
        change inner ℝ (Matrix.SymmFrobenius.ofIsSymm D hDsymm) w.fst +
          inner ℝ (0 : EuclideanSpace ℝ (ι × ι)) w.snd = _
        rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          inner_zero_left, add_zero]
      rw [hcw, EReal.coe_le_coe_iff]
      linarith
  have hby_eq : inner ℝ b y = (D * X).trace :=
    EReal.coe_eq_coe_iff.mp (hyVal.trans hprimal_eq)
  have hobj : dualObj k z α = -(D * X).trace := by
    have hby_expand : inner ℝ b y = (k : ℝ) * y.fst + ∑ i : ι, y.snd.fst.ofLp i := by
      change inner ℝ (k : ℝ) y.fst +
        (inner ℝ (WithLp.toLp 2 (onesVec ι)) y.snd.fst +
         inner ℝ (0 : EuclideanSpace ℝ (ι × ι)) y.snd.snd) = _
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, inner_zero_left, add_zero,
        onesVec_apply, mul_one]
      ring
    rw [dualObj_def]
    dsimp [z, α]
    simp only [Finset.sum_neg_distrib]
    linarith [hby_eq, hby_expand]
  refine ⟨z, α, β, ?_, hobj⟩
  rw [isDualOptimal_def]
  refine ⟨hDfeas, fun z' α' β' hD' ↦ ?_⟩
  exact hobj.trans_le (weak_duality D hXfeas hD')

/-- Strong duality (Theorem 3) for the $k$-means SDP relaxation Eq. (3) and its dual Eq. (6):
for any symmetric matrix `D` and `1 ≤ k ≤ |ι|`, if `X` is primal optimal in Eq. (3), then there
exists a dual optimal triple `(z, α, β)` with zero duality gap. -/
theorem strong_duality_exists_dualOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hDsymm : D.IsSymm) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    {X : Matrix ι ι ℝ} (hX : IsPrimalOptimal D k X) :
    ∃ z α β, IsDualOptimal D k z α β ∧ dualObj k z α = -(D * X).trace := by
  rcases eq_or_lt_of_le hkn with hkN | hk_ltN
  · exact strong_duality_card_eq D hDsymm hkN hX
  · rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
    · have h1N : 1 < Fintype.card ι := hk_eq1 ▸ hk_ltN
      exact strong_duality_k_eq_one D hDsymm hk_eq1.symm h1N hX
    · exact strong_duality_interior D hDsymm hk_gt1 hk_ltN hX

private lemma continuous_sum_of_continuous {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert i s hi ih =>
    have hhead : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have htail : Continuous fun a ↦ ∑ j ∈ s, f j a :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [heq]
    exact hhead.add htail

private lemma continuous_matrix_entry {ι : Type*} (i j : ι) :
    Continuous fun X : Matrix ι ι ℝ ↦ X i j :=
  (continuous_apply j).comp (continuous_apply i)

private lemma isCompact_primalFeasible {ι : Type*} [Fintype ι] (k : ℕ) :
    IsCompact {X : Matrix ι ι ℝ | IsPrimalFeasible k X} := by
  have hset : {X : Matrix ι ι ℝ | IsPrimalFeasible k X} =
      ({X : Matrix ι ι ℝ | X.PosSemidef} ∩
       {X : Matrix ι ι ℝ | X.trace = (k : ℝ)} ∩
       {X : Matrix ι ι ℝ | X *ᵥ onesVec ι = onesVec ι}) ∩
      ⋂ i : ι, ⋂ j : ι, {X : Matrix ι ι ℝ | 0 ≤ X i j} := by
    ext X
    simp [isPrimalFeasible_def, and_assoc]
  have hclosed : IsClosed {X : Matrix ι ι ℝ | IsPrimalFeasible k X} := by
    rw [hset]
    refine (((isClosed_setOfPred_posSemidef.inter ?_).inter ?_).inter ?_)
    · have htr_cont : Continuous fun X : Matrix ι ι ℝ ↦ X.trace :=
        continuous_sum_of_continuous Finset.univ (fun i (X : Matrix ι ι ℝ) ↦ X i i)
          fun i _ ↦ continuous_matrix_entry i i
      exact isClosed_singleton.preimage htr_cont
    · have hmul_cont : Continuous fun X : Matrix ι ι ℝ ↦ X *ᵥ onesVec ι := by
        refine continuous_pi fun i ↦ ?_
        have hrow_eq : (fun X : Matrix ι ι ℝ ↦ (X *ᵥ onesVec ι) i) =
            fun X ↦ ∑ j : ι, X i j * 1 :=
          funext fun X ↦ by simp [Matrix.mulVec, dotProduct, onesVec_apply]
        rw [hrow_eq]
        exact continuous_sum_of_continuous Finset.univ (fun j (X : Matrix ι ι ℝ) ↦ X i j * 1)
          fun j _ ↦ (continuous_matrix_entry i j).mul continuous_const
      exact isClosed_singleton.preimage hmul_cont
    · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
      exact isClosed_Ici.preimage (continuous_matrix_entry i j)
  let B : Set (Matrix ι ι ℝ) :=
    {X | ∀ i : ι, X i ∈ {r : ι → ℝ | ∀ j : ι, r j ∈ Set.Icc (0 : ℝ) 1}}
  have hB_comp : IsCompact B :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hsub : {X : Matrix ι ι ℝ | IsPrimalFeasible k X} ⊆ B := by
    intro X hX i j
    obtain ⟨_, _, hXones, hXnonneg⟩ := (isPrimalFeasible_def k X).mp hX
    have hrow : ∑ l : ι, X i l = 1 := by
      simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hXones i
    refine ⟨hXnonneg i j, ?_⟩
    calc X i j ≤ ∑ l : ι, X i l :=
          Finset.single_le_sum (fun l _ ↦ hXnonneg i l) (Finset.mem_univ j)
      _ = 1 := hrow
  exact hB_comp.of_isClosed_subset hclosed hsub

private lemma integral_optimality_a_imp_b {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (hD : D.IsSymm)
    (ha : IsPrimalOptimal D k (plantedPartitionMatrix n)) :
    ∀ z α β, IsDualOptimal D k z α β →
      ∀ a : Fin k, blockOf (dualSlackMatrix D z α β) a a *ᵥ onesVec (Fin (n a)) = 0 ∧
        blockOf β a a = 0 := by
  intro z α β hdual a
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 a
  have hkn : k ≤ Fintype.card (Σ t : Fin k, Fin (n t)) := by
    rw [Fintype.card_sigma]
    calc k = ∑ _t : Fin k, 1 := by simp
      _ ≤ ∑ t : Fin k, n t := Finset.sum_le_sum fun t _ ↦ hn t
      _ = ∑ t : Fin k, Fintype.card (Fin (n t)) := by simp
  obtain ⟨z₀, α₀, β₀, hdual₀, _⟩ := strong_duality_exists_dualOptimal D hD hk1 hkn ha
  obtain ⟨hDfeas, hDmin⟩ := (isDualOptimal_def D k z α β).mp hdual
  obtain ⟨hDfeas₀, hDmin₀⟩ := (isDualOptimal_def D k z₀ α₀ β₀).mp hdual₀
  have hobj_eq : -(D * plantedPartitionMatrix n).trace = dualObj k z α := by
    have h1 := hDmin z₀ α₀ β₀ hDfeas₀
    have h2 := hDmin₀ z α β hDfeas
    linarith
  have hXfeas := isPrimalFeasible_plantedPartitionMatrix hn
  obtain ⟨hQtr0, hβX0⟩ := (complementary_slackness_iff D hXfeas hDfeas).mp hobj_eq
  obtain ⟨_, _, hQpsd⟩ := (isDualFeasible_def D z α β).mp hDfeas
  have hQsymm : (dualSlackMatrix D z α β).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hQpsd.isHermitian
  set Q := dualSlackMatrix D z α β
  have hna_pos : (0 : ℝ) < (n a : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hn a))
  have hna_ne : (n a : ℝ) ≠ 0 := hna_pos.ne'
  refine ⟨?_, ?_⟩
  · have hdecomp : plantedPartitionMatrix n =
        ∑ t : Fin k, ((n t : ℝ))⁻¹ •
          Matrix.vecMulVec (clusterIndicator n t) (clusterIndicator n t) := by
      ext p q
      simp only [plantedPartitionMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, clusterIndicator_apply, smul_eq_mul]
      by_cases hpq : p.1 = q.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq h, Finset.sum_eq_single p.1]
        · simp [hpq]
        · intro t _ ht
          have hpt : p.1 ≠ t := ht.symm
          simp [hpt]
        · intro hp
          exact False.elim (hp (Finset.mem_univ p.1))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
        symm
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases hpt : p.1 = t
        · have hqt : q.1 ≠ t := fun hqt ↦ hpq (hpt.trans hqt.symm)
          simp [hpt, hqt]
        · simp [hpt]
    have htr_sum : (Q * plantedPartitionMatrix n).trace =
        ∑ t : Fin k, ((n t : ℝ))⁻¹ *
          (clusterIndicator n t ⬝ᵥ (Q *ᵥ clusterIndicator n t)) := by
      rw [hdecomp, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hqp : Q q p = Q p q := by simpa using congrFun (congrFun hQsymm p) q
      rw [hqp]
      ring
    rw [htr_sum] at hQtr0
    have hterm_nonneg : ∀ t ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ ((n t : ℝ))⁻¹ * (clusterIndicator n t ⬝ᵥ (Q *ᵥ clusterIndicator n t)) := by
      intro t _
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      simpa [star_trivial] using hQpsd.dotProduct_mulVec_nonneg (clusterIndicator n t)
    have ha_term := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hQtr0 a (Finset.mem_univ a)
    have hquad0 : clusterIndicator n a ⬝ᵥ (Q *ᵥ clusterIndicator n a) = 0 :=
      (mul_eq_zero.mp ha_term).resolve_left (inv_ne_zero hna_ne)
    have hQvec0 := posSemidef_mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hQpsd hquad0
    ext i
    have hi := congrFun hQvec0 ⟨a, i⟩
    simp only [Matrix.mulVec, dotProduct, clusterIndicator_apply, Pi.zero_apply] at hi
    rw [Fintype.sum_sigma, Finset.sum_eq_single a] at hi
    · simpa [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply] using hi
    · intro b _ hba
      simp [hba]
    · intro ha'
      exact False.elim (ha' (Finset.mem_univ a))
  · ext i j
    have h0 := hβX0 ⟨a, i⟩ ⟨a, j⟩
    simp only [plantedPartitionMatrix_apply, ↓reduceIte, mul_eq_zero, inv_eq_zero, hna_ne,
      or_false] at h0
    simpa [blockOf_apply] using h0

private lemma integral_optimality_b_imp_c {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ)
    (hb : ∀ z α β, IsDualOptimal D k z α β →
      ∀ a : Fin k, blockOf (dualSlackMatrix D z α β) a a *ᵥ onesVec (Fin (n a)) = 0 ∧
        blockOf β a a = 0) :
    ∀ z α β, IsDualOptimal D k z α β → α = optimalAlpha D z := by
  intro z α β hdual
  ext ⟨a, r⟩
  obtain ⟨hQaa, hβaa⟩ := hb z α β hdual a
  have hna_ne : (n a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hn a))
  have hβ0 : ∀ i j : Fin (n a), β ⟨a, i⟩ ⟨a, j⟩ = 0 := fun i j ↦ by
    simpa [blockOf_apply] using congrFun (congrFun hβaa i) j
  have hrow : ∀ i : Fin (n a),
      z + ((n a : ℝ) / 2) * α ⟨a, i⟩ + (1 / 2 : ℝ) * (∑ j : Fin (n a), α ⟨a, j⟩) +
        (blockOf D a a *ᵥ onesVec (Fin (n a))) i = 0 := by
    intro i
    have hi := congrFun hQaa i
    simp only [Matrix.mulVec, dotProduct, blockOf_apply, dualSlackMatrix_apply, onesVec_apply,
      mul_one, Pi.zero_apply, hβ0, sub_zero, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hi
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hi
    have hdi : (blockOf D a a *ᵥ onesVec (Fin (n a))) i = ∑ j : Fin (n a), D ⟨a, i⟩ ⟨a, j⟩ := by
      simp [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply]
    rw [hdi]
    linarith
  have hsum_row : ∑ i : Fin (n a),
      (z + ((n a : ℝ) / 2) * α ⟨a, i⟩ + (1 / 2 : ℝ) * (∑ j : Fin (n a), α ⟨a, j⟩) +
        (blockOf D a a *ᵥ onesVec (Fin (n a))) i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hrow i
  set S : ℝ := onesVec (Fin (n a)) ⬝ᵥ (blockOf D a a *ᵥ onesVec (Fin (n a)))
  have hS_eq : ∑ i : Fin (n a), (blockOf D a a *ᵥ onesVec (Fin (n a))) i = S := by
    simp [S, dotProduct, onesVec_apply]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hS_eq] at hsum_row
  have hsum_α : ∑ j : Fin (n a), α ⟨a, j⟩ = -z - ((n a : ℝ))⁻¹ * S := by
    have hlin : (n a : ℝ) * (∑ j : Fin (n a), α ⟨a, j⟩) = -(n a : ℝ) * z - S := by linarith
    calc ∑ j : Fin (n a), α ⟨a, j⟩
      _ = ((n a : ℝ))⁻¹ * ((n a : ℝ) * (∑ j : Fin (n a), α ⟨a, j⟩)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hna_ne, one_mul]
      _ = ((n a : ℝ))⁻¹ * (-(n a : ℝ) * z - S) := by rw [hlin]
      _ = -((n a : ℝ) * ((n a : ℝ))⁻¹) * z - ((n a : ℝ))⁻¹ * S := by ring
      _ = -z - ((n a : ℝ))⁻¹ * S := by rw [mul_inv_cancel₀ hna_ne]; ring
  have hr := hrow r
  rw [hsum_α] at hr
  rw [optimalAlpha_apply]
  have hmul : (n a : ℝ) * α ⟨a, r⟩ =
      -z + ((n a : ℝ))⁻¹ * S - 2 * (blockOf D a a *ᵥ onesVec (Fin (n a))) r := by
    linarith
  calc α ⟨a, r⟩
    _ = ((n a : ℝ))⁻¹ * ((n a : ℝ) * α ⟨a, r⟩) := by
        rw [← mul_assoc, inv_mul_cancel₀ hna_ne, one_mul]
    _ = ((n a : ℝ))⁻¹ *
        (-z + ((n a : ℝ))⁻¹ * S - 2 * (blockOf D a a *ᵥ onesVec (Fin (n a))) r) := by
        rw [hmul]
    _ = -((n a : ℝ))⁻¹ * z + (((n a : ℝ)) ^ 2)⁻¹ * S -
        2 * ((n a : ℝ))⁻¹ * (blockOf D a a *ᵥ onesVec (Fin (n a))) r := by
        rw [sq, mul_inv]
        ring

private lemma integral_optimality_c_imp_a {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (hD : D.IsSymm)
    (hc : ∀ z α β, IsDualOptimal D k z α β → α = optimalAlpha D z) :
    IsPrimalOptimal D k (plantedPartitionMatrix n) := by
  have hXfeas := isPrimalFeasible_plantedPartitionMatrix hn
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [isPrimalOptimal_def]
    refine ⟨hXfeas, fun Y _ ↦ ?_⟩
    have hYeq : Y = plantedPartitionMatrix n := by
      ext p
      exact Fin.elim0 p.1
    rw [hYeq]
  · let P : Set (Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) :=
      {Y | IsPrimalFeasible k Y}
    have hP_ne : P.Nonempty := ⟨plantedPartitionMatrix n, hXfeas⟩
    have hP_comp : IsCompact P := isCompact_primalFeasible k
    have hobj_cont : ContinuousOn
        (fun Y : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ ↦
          -(D * Y).trace) P := by
      refine Continuous.continuousOn (Continuous.neg ?_)
      refine continuous_sum_of_continuous Finset.univ
        (fun p (Y : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) ↦
          ∑ q, D p q * Y q p) fun p _ ↦ ?_
      refine continuous_sum_of_continuous Finset.univ
        (fun q (Y : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) ↦ D p q * Y q p)
        fun q _ ↦ ?_
      exact continuous_const.mul (continuous_matrix_entry q p)
    obtain ⟨Ystar, hYstar_mem, hYstar_max⟩ := hP_comp.exists_isMaxOn hP_ne hobj_cont
    have hYstar_opt : IsPrimalOptimal D k Ystar := by
      rw [isPrimalOptimal_def]
      exact ⟨hYstar_mem, fun Y hY ↦ hYstar_max hY⟩
    have hkn : k ≤ Fintype.card (Σ t : Fin k, Fin (n t)) := by
      rw [Fintype.card_sigma]
      calc k = ∑ _t : Fin k, 1 := by simp
        _ ≤ ∑ t : Fin k, n t := Finset.sum_le_sum fun t _ ↦ hn t
        _ = ∑ t : Fin k, Fintype.card (Fin (n t)) := by simp
    obtain ⟨z, α, β, hdual, hobj_eq⟩ := strong_duality_exists_dualOptimal D hD hk1 hkn hYstar_opt
    have hα_eq : α = optimalAlpha D z := hc z α β hdual
    have hval_eq : -(D * Ystar).trace = -(D * plantedPartitionMatrix n).trace := by
      calc -(D * Ystar).trace = dualObj k z α := hobj_eq.symm
        _ = dualObj k z (optimalAlpha D z) := by rw [hα_eq]
        _ = -(D * plantedPartitionMatrix n).trace := dualObj_optimalAlpha_eq hn D z
    rw [isPrimalOptimal_def]
    refine ⟨hXfeas, fun Y hY ↦ ?_⟩
    exact (hYstar_max hY).trans_eq hval_eq

/-- Theorem 4: for symmetric `D` and positive cluster sizes
`n : Fin k → ℕ` (`1 ≤ n a`), the following are equivalent for the planted cluster matrix
`X = plantedPartitionMatrix n`:
- `(a)` `X` is primal optimal in the $k$-means SDP relaxation Eq. (3);
- `(b)` every dual optimal `(z, α, β)` in Eq. (6) satisfies `Q^{(a,a)} 1 = 0` and `β^{(a,a)} = 0`
  for every cluster `a`;
- `(c)` every dual optimal `(z, α, β)` in Eq. (6) satisfies `α = optimalAlpha D z`. -/
theorem integral_optimality_tfae {k : ℕ} {n : Fin k → ℕ} (hn : ∀ a, 1 ≤ n a)
    (D : Matrix (Σ t : Fin k, Fin (n t)) (Σ t : Fin k, Fin (n t)) ℝ) (hD : D.IsSymm) :
    [ IsPrimalOptimal D k (plantedPartitionMatrix n),
      ∀ z α β, IsDualOptimal D k z α β →
        ∀ a : Fin k, blockOf (dualSlackMatrix D z α β) a a *ᵥ onesVec (Fin (n a)) = 0 ∧
          blockOf β a a = 0,
      ∀ z α β, IsDualOptimal D k z α β → α = optimalAlpha D z ].TFAE := by
  tfae_have 1 → 2 := integral_optimality_a_imp_b hn D hD
  tfae_have 2 → 3 := integral_optimality_b_imp_c hn D
  tfae_have 3 → 1 := integral_optimality_c_imp_a hn D hD
  tfae_finish

end StrongDualityAndIntegralOptimality

end Papers.arxiv_1505_04778
