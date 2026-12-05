module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Walter Murray, "Finding
   a Hamiltonian cycle by finding the global minimizer of a linearly constrained problem",
   arXiv:1503.01815, https://arxiv.org/abs/1503.01815. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1503_01815.Defs
public import Papers.arxiv_1503_01815.ObjectiveAndBarrier
public import PaperLib.Optimization.IntegerProgramming.GhouilaHouri
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null-Space Bases and Total Unimodularity of Constraint Matrices

Formalization of Haythorpe and Murray (`dipa_algorithm_revised_final.tex:528-600`):
1. **Block null space** (`530-532`): `blockNullSpace B S = [-B⁻¹ S; I]` for `A = [B | S]` with
   nonsingular `B` (`A Z = 0`, `range Z = ker A`, `IsUnit [Aᵀ | Z]`, `submatrix` pullbacks).
2. **Stochastic constraint matrix & sparse null space** (`536-550`): `rowConstraintMatrix G`
   with `A_r A_rᵀ = diag(deg)`, Rayleigh bounds `[dMin, dMax]`, `κ₂(A_r A_rᵀ) = dMax / dMin ≤
   N - 1 < N`, and `stochasticNullSpace G pivot` (`{-1, 0, 1}` entries, matvec,
   `Zᵀ Z = I + Sᵀ S`, `[1, dMax]`, attainment at `dMax` and `1` giving `κ₂(Zᵀ Z) = dMax` when
   `∃ i, 3 ≤ G.degree i`, `Zᵀ Z = 2 I` on 2-regular graphs, and Rayleigh-scaled negative
   curvature bounds).
3. **Doubly stochastic constraint matrix & TU** (`552-600`): `dsConstraintMatrix G` has
   rank `≤ 2N - 1 < 2N`, equitable row bicoloring, and TU (`GhouilaHouri`), giving `det B = 1`
   and `{-1, 0, 1}` entries in `Z = [-B⁻¹ S; I]` for any lower-unitriangular basis `B`.

## Source correspondence

* Section "Definition of the null space $Z$" (`dipa_algorithm_revised_final.tex:528-600`)

## Formalization notes

* `dipa_algorithm_revised_final.tex:495, 502-506` forms `Z^T H Z + δ I` (`0 < δ`) and claims
  `d^T H d ≤ -δ d^T d` for `d = Z d_z`; on `K₃`, `stochasticNullSpace` satisfies `Zᵀ Z = 2 • 1`,
  giving `counterexample_stochasticNullSpace_negative_curvature_fin_three` and Rayleigh-scaled
  bound `-δ / G.maxDegree` (`stochasticNullSpace_negative_curvature_bound`).
* `dipa_algorithm_revised_final.tex:475, 530` write "`A^T Z` is full rank" where the
  rank-complementary full-rank matrix is `[A^T | Z]` (`isUnit_fromCols_transpose_blockNullSpace`,
  `rank_fromCols_transpose_stochasticNullSpace`).
* `dipa_algorithm_revised_final.tex:540` writes "condition number of `A`" for `d_max / d_min`,
  which is `κ₂(A_r A_rᵀ) = (κ₂(A_r))²` (so `κ₂(A_r) = √(d_max / d_min)`, strictly distinct on
  non-regular graphs; see `rowConstraintMatrix_gram_cond_discrepancy`).
* `dipa_algorithm_revised_final.tex:550` claims `κ₂(Z) = max_i d_i`; when `∃ i, 3 ≤ d_i`,
  `κ₂(Zᵀ Z) = max_i d_i` and `κ₂(Z) = √(max_i d_i)`, while on nonempty 2-regular graphs
  `Zᵀ Z = 2 • 1` so `κ₂(Z) = κ₂(Zᵀ Z) = 1 ≠ 2 = max_i d_i`
  (`stochasticNullSpace_cond_discrepancy_of_two_regular`,
  `stochasticNullSpace_cond_discrepancy_completeGraph_fin_three`).
-/

public section

namespace Papers.arxiv_1503_01815

open Matrix SimpleGraph Finset

section BlockNullSpace

variable {m s ι : Type*}

/-- Block null-space matrix `Z = [-B⁻¹ S; I]` for `A = [B | S]`
(`dipa_algorithm_revised_final.tex:530-532`). -/
noncomputable def blockNullSpace [Fintype m] [DecidableEq m] [DecidableEq s]
    (B : Matrix m m ℝ) (S : Matrix m s ℝ) : Matrix (m ⊕ s) s ℝ := Matrix.fromRows (-B⁻¹ * S) 1

/-- Top row block of `blockNullSpace B S`. -/
@[simp] theorem toRows₁_blockNullSpace [Fintype m] [DecidableEq m] [DecidableEq s]
    (B : Matrix m m ℝ) (S : Matrix m s ℝ) : (blockNullSpace B S).toRows₁ = -(B⁻¹ * S) := by
  dsimp only [blockNullSpace]
  rw [Matrix.toRows₁_fromRows, Matrix.neg_mul]

/-- Bottom row block of `blockNullSpace B S`. -/
@[simp] theorem toRows₂_blockNullSpace [Fintype m] [DecidableEq m] [DecidableEq s]
    (B : Matrix m m ℝ) (S : Matrix m s ℝ) : (blockNullSpace B S).toRows₂ = 1 := by
  dsimp only [blockNullSpace]
  rw [Matrix.toRows₂_fromRows]

/-- Top-block entry of `blockNullSpace B S`. -/
@[simp] theorem blockNullSpace_apply_inl [Fintype m] [DecidableEq m] [DecidableEq s]
    (B : Matrix m m ℝ) (S : Matrix m s ℝ) (i : m) (j : s) :
    blockNullSpace B S (Sum.inl i) j = -((B⁻¹ * S) i j) := by
  dsimp only [blockNullSpace]
  rw [Matrix.fromRows_apply_inl, Matrix.neg_mul, Matrix.neg_apply]

/-- Bottom-block entry of `blockNullSpace B S`. -/
@[simp] theorem blockNullSpace_apply_inr [Fintype m] [DecidableEq m] [DecidableEq s]
    (B : Matrix m m ℝ) (S : Matrix m s ℝ) (k j : s) :
    blockNullSpace B S (Sum.inr k) j = if k = j then 1 else 0 := by
  dsimp only [blockNullSpace]
  rw [Matrix.fromRows_apply_inr, Matrix.one_apply]

/-- Null-space identity `[B | S] * [-B⁻¹ S; I] = 0` when `B` is nonsingular. -/
theorem fromCols_mul_blockNullSpace [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s]
    {B : Matrix m m ℝ} (hB : IsUnit B) (S : Matrix m s ℝ) :
    Matrix.fromCols B S * blockNullSpace B S = 0 := by
  dsimp only [blockNullSpace]
  rw [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB),
    Matrix.one_mul, Matrix.mul_one, neg_add_cancel]

/-- The columns of `blockNullSpace B S` are linearly independent (`mulVec` is injective). -/
theorem blockNullSpace_mulVec_injective [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s]
    (B : Matrix m m ℝ) (S : Matrix m s ℝ) : Function.Injective (blockNullSpace B S).mulVec := by
  intro v w hvw; ext j
  dsimp only [blockNullSpace] at hvw
  simpa [Matrix.fromRows_mulVec] using congr_fun hvw (Sum.inr j)

/-- `range (blockNullSpace B S).mulVecLin = ker [B | S].mulVecLin` when `B` is nonsingular. -/
theorem range_blockNullSpace_eq_ker [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s]
    {B : Matrix m m ℝ} (hB : IsUnit B) (S : Matrix m s ℝ) :
    LinearMap.range (blockNullSpace B S).mulVecLin =
      LinearMap.ker (Matrix.fromCols B S).mulVecLin := by
  ext w; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨v, hv⟩ ↦ by rw [← hv, Matrix.mulVec_mulVec, fromCols_mul_blockNullSpace hB S,
    Matrix.zero_mulVec], fun hw ↦ ⟨w ∘ Sum.inr, ?_⟩⟩
  rw [Matrix.fromCols_mulVec, add_eq_zero_iff_eq_neg] at hw
  dsimp only [blockNullSpace]
  rw [Matrix.fromRows_mulVec, Matrix.neg_mul, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_neg, ← hw, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB), Matrix.one_mulVec,
    Matrix.one_mulVec]; ext x; cases x <;> rfl

/-- Full rank of `[Aᵀ | Z]` for `A = [B | S]` and `Z = blockNullSpace B S` (`IsUnit [Aᵀ | Z]`). -/
theorem isUnit_fromCols_transpose_blockNullSpace [Fintype m] [DecidableEq m]
    [Fintype s] [DecidableEq s] {B : Matrix m m ℝ} (hB : IsUnit B) (S : Matrix m s ℝ) :
    IsUnit (Matrix.fromCols (Matrix.fromCols B S)ᵀ (blockNullSpace B S)) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ sub_eq_zero.mp ?_
  let w := x - y; let A := Matrix.fromCols B S
  have hw : Matrix.fromCols Aᵀ (blockNullSpace B S) *ᵥ w = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [Matrix.fromCols_mulVec] at hw
  have h2 : (Aᵀ *ᵥ (w ∘ Sum.inl)) ⬝ᵥ (Aᵀ *ᵥ (w ∘ Sum.inl)) = 0 := by
    have h1 : (w ∘ Sum.inl) ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ (w ∘ Sum.inl) +
        blockNullSpace B S *ᵥ (w ∘ Sum.inr))) = 0 := by rw [hw, Matrix.mulVec_zero, dotProduct_zero]
    rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      fromCols_mul_blockNullSpace hB S, Matrix.zero_mulVec, add_zero, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
  have hu : w ∘ Sum.inl = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr <| by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det B).mp hB) <| by
    ext i; simpa [A, Matrix.transpose_fromCols, Matrix.fromRows_mulVec] using
      congr_fun (dotProduct_self_eq_zero.mp h2) (Sum.inl i)
  have hv : w ∘ Sum.inr = 0 := blockNullSpace_mulVec_injective B S <| by
    rw [Matrix.mulVec_zero]; rwa [hu, Matrix.mulVec_zero, zero_add] at hw
  ext z; cases z with | inl i => exact congr_fun hu i | inr j => exact congr_fun hv j

/-- Column-permutation pullback of `A * Z = 0`. -/
theorem mul_submatrix_blockNullSpace [Fintype m] [DecidableEq m] [DecidableEq s]
    [Fintype ι] (σ : (m ⊕ s) ≃ ι) {A : Matrix m ι ℝ} {B : Matrix m m ℝ} {S : Matrix m s ℝ}
    (hA : A.submatrix id σ = Matrix.fromCols B S) (hB : IsUnit B) :
    A * (blockNullSpace B S).submatrix σ.symm id = 0 := by
  let _ : Finite s := Finite.of_injective (σ ∘ Sum.inr) (σ.injective.comp Sum.inr_injective)
  let _ : Fintype s := Fintype.ofFinite s
  rw [show A * (blockNullSpace B S).submatrix σ.symm id = Matrix.fromCols B S * blockNullSpace B S
    by ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]; rw [← Equiv.sum_comp σ]
       exact Finset.sum_congr rfl fun k _ ↦ by
         have hk := congr_fun (congr_fun hA i) k
         simp only [Matrix.submatrix_apply, id_eq] at hk; rw [hk, Equiv.symm_apply_apply],
    fromCols_mul_blockNullSpace hB S]

/-- Column-permutation pullback of injectivity of `Z.mulVec`. -/
theorem submatrix_blockNullSpace_mulVec_injective [Fintype m] [DecidableEq m]
    [Fintype s] [DecidableEq s] (σ : (m ⊕ s) ≃ ι)
    (B : Matrix m m ℝ) (S : Matrix m s ℝ) :
    Function.Injective ((blockNullSpace B S).submatrix σ.symm id).mulVec := by
  intro v w hvw; apply blockNullSpace_mulVec_injective B S; ext x
  simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congr_fun hvw (σ x)

/-- Column-permutation pullback of `range Z = ker A`. -/
theorem range_submatrix_blockNullSpace_eq_ker [Fintype m] [DecidableEq m]
    [Fintype s] [DecidableEq s] [Fintype ι] (σ : (m ⊕ s) ≃ ι)
    {A : Matrix m ι ℝ} {B : Matrix m m ℝ} {S : Matrix m s ℝ}
    (hA : A.submatrix id σ = Matrix.fromCols B S) (hB : IsUnit B) :
    LinearMap.range ((blockNullSpace B S).submatrix σ.symm id).mulVecLin =
      LinearMap.ker A.mulVecLin := by
  ext w; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hAw : A *ᵥ w = Matrix.fromCols B S *ᵥ (w ∘ σ) := by
    ext i; simp only [Matrix.mulVec, dotProduct]; rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hk := congr_fun (congr_fun hA i) k
      simp only [Matrix.submatrix_apply, id_eq] at hk; rw [hk, Function.comp_apply]
  have hZw : ∀ v : s → ℝ,
      ((blockNullSpace B S).submatrix σ.symm id) *ᵥ v = (blockNullSpace B S *ᵥ v) ∘ σ.symm :=
    fun v ↦ by ext x; simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  refine ⟨by rintro ⟨v, rfl⟩; rw [hAw, hZw v, show ((blockNullSpace B S *ᵥ v) ∘ σ.symm) ∘ σ =
    blockNullSpace B S *ᵥ v by ext k; simp, Matrix.mulVec_mulVec,
    fromCols_mul_blockNullSpace hB S, Matrix.zero_mulVec], fun hw ↦ ?_⟩
  have hw' : w ∘ σ ∈ LinearMap.ker (Matrix.fromCols B S).mulVecLin := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, hAw] using hw
  obtain ⟨v, hv⟩ := (range_blockNullSpace_eq_ker hB S).symm ▸ hw'
  exact ⟨v, by simp only [Matrix.mulVecLin_apply] at hv; rw [hZw v, hv]; ext x; simp⟩

/-- Column-permutation pullback of `IsUnit [Aᵀ | Z]` (reindexed to square `Matrix ι ι ℝ`). -/
theorem isUnit_fromCols_transpose_submatrix_blockNullSpace [Fintype m] [DecidableEq m]
    [DecidableEq s] [Fintype ι] [DecidableEq ι] (σ : (m ⊕ s) ≃ ι)
    {A : Matrix m ι ℝ} {B : Matrix m m ℝ} {S : Matrix m s ℝ}
    (hA : A.submatrix id σ = Matrix.fromCols B S) (hB : IsUnit B) :
    IsUnit ((Matrix.fromCols Aᵀ ((blockNullSpace B S).submatrix σ.symm id)).submatrix
      id σ.symm) := by
  let _ : Finite s := Finite.of_injective (σ ∘ Sum.inr) (σ.injective.comp Sum.inr_injective)
  let _ : Fintype s := Fintype.ofFinite s
  have heq : (Matrix.fromCols Aᵀ ((blockNullSpace B S).submatrix σ.symm id)).submatrix id σ.symm =
      (Matrix.fromCols (Matrix.fromCols B S)ᵀ (blockNullSpace B S)).submatrix σ.symm σ.symm := by
    ext x y; rcases hxy : σ.symm y with a | b
    · have ha := congr_fun (congr_fun hA a) (σ.symm x)
      simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] at ha
      simp [Matrix.submatrix_apply, hxy, ha]
    · simp [Matrix.submatrix_apply, hxy]
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fromCols_transpose_blockNullSpace hB S)

/-- Full rank of `[Aᵀ | Z]` after column permutation (`rank = |ι|`). -/
theorem rank_fromCols_transpose_submatrix_blockNullSpace [Fintype m] [DecidableEq m]
    [Fintype s] [DecidableEq s] [Fintype ι] (σ : (m ⊕ s) ≃ ι)
    {A : Matrix m ι ℝ} {B : Matrix m m ℝ} {S : Matrix m s ℝ}
    (hA : A.submatrix id σ = Matrix.fromCols B S) (hB : IsUnit B) :
    (Matrix.fromCols Aᵀ ((blockNullSpace B S).submatrix σ.symm id)).rank = Fintype.card ι := by
  classical
  rw [← Matrix.rank_submatrix (A := Matrix.fromCols Aᵀ _) (Equiv.refl ι) σ.symm]
  exact Matrix.rank_of_isUnit _ (isUnit_fromCols_transpose_submatrix_blockNullSpace σ hA hB)

end BlockNullSpace

section StochasticConstraints

variable {V : Type*}

/-- Row-stochastic constraint matrix `A_r : Matrix V G.Dart ℝ`
(`dipa_algorithm_revised_final.tex:536-540`). -/
def rowConstraintMatrix (G : SimpleGraph V) [DecidableEq V] : Matrix V G.Dart ℝ :=
  Matrix.of fun i d ↦ if d.fst = i then 1 else 0

/-- Entrywise evaluation of `rowConstraintMatrix`. -/
@[simp] theorem rowConstraintMatrix_apply (G : SimpleGraph V) [DecidableEq V] (i : V)
    (d : G.Dart) : rowConstraintMatrix G i d = if d.fst = i then 1 else 0 := by rfl

private lemma rowConstraintMatrix_mulVec_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.Dart → ℝ) (i : V) :
    (rowConstraintMatrix G *ᵥ x) i =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i), x d := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]

/-- `x ≥ 0` and `rowConstraintMatrix G *ᵥ x = 1` characterize `stochasticFeasible G`. -/
theorem rowConstraintMatrix_mulVec_one_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.Dart → ℝ) :
    ((∀ d : G.Dart, 0 ≤ x d) ∧ rowConstraintMatrix G *ᵥ x = 1) ↔ x ∈ stochasticFeasible G := by
  rw [mem_stochasticFeasible_iff]; exact and_congr_right fun _ ↦
    ⟨fun hx i ↦ by rw [← rowConstraintMatrix_mulVec_apply, hx, Pi.one_apply],
     fun hx ↦ by ext i; rw [rowConstraintMatrix_mulVec_apply, hx i, Pi.one_apply]⟩

/-- Gram matrix `A_r * A_rᵀ = diag(d₁, ..., d_N)` (`dipa_algorithm_revised_final.tex:540`). -/
theorem rowConstraintMatrix_mul_transpose [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    rowConstraintMatrix G * (rowConstraintMatrix G)ᵀ =
      Matrix.diagonal fun i ↦ (G.degree i : ℝ) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Matrix.transpose_apply, rowConstraintMatrix_apply]
    rw [show (∑ d : G.Dart, (if d.fst = i then (1 : ℝ) else 0) * (if d.fst = i then 1 else 0)) =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i), (1 : ℝ) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, G.dart_fst_fiber_card_eq_degree i]
  · simp only [hij, ↓reduceIte, Matrix.transpose_apply, rowConstraintMatrix_apply]
    exact Finset.sum_eq_zero fun d _ ↦ by by_cases hdi : d.fst = i <;> simp [hdi, hij]

/-- `G.minDegree` equals `Finset.univ.inf' Finset.univ_nonempty (fun v ↦ G.degree v)`. -/
theorem minDegree_eq_inf' [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree = Finset.univ.inf' Finset.univ_nonempty (fun v ↦ G.degree v) := by
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ G.minDegree_le_degree v) ?_
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex; exact hv ▸ Finset.inf'_le _ (Finset.mem_univ v)

/-- `G.maxDegree` equals `Finset.univ.sup' Finset.univ_nonempty (fun v ↦ G.degree v)`. -/
theorem maxDegree_eq_sup' [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree = Finset.univ.sup' Finset.univ_nonempty (fun v ↦ G.degree v) := by
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ G.degree_le_maxDegree v)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact hv ▸ Finset.le_sup' (fun v ↦ G.degree v) (Finset.mem_univ v)

/-- Rayleigh bounds `dMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((A_r * A_rᵀ) *ᵥ u) ≤ dMax * (u ⬝ᵥ u)`. -/
theorem rowConstraintMatrix_gram_rayleigh_bounds [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    (G.minDegree : ℝ) * (u ⬝ᵥ u) ≤
        u ⬝ᵥ ((rowConstraintMatrix G * (rowConstraintMatrix G)ᵀ) *ᵥ u) ∧
      u ⬝ᵥ ((rowConstraintMatrix G * (rowConstraintMatrix G)ᵀ) *ᵥ u) ≤
        (G.maxDegree : ℝ) * (u ⬝ᵥ u) := by
  rw [rowConstraintMatrix_mul_transpose, show u ⬝ᵥ (Matrix.diagonal
      (fun i ↦ (G.degree i : ℝ)) *ᵥ u) = ∑ i : V, (G.degree i : ℝ) * (u i * u i) by
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast G.minDegree_le_degree i) (mul_self_nonneg (u i)),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast G.degree_le_maxDegree i) (mul_self_nonneg (u i))⟩

/-- Condition-number bound `κ₂(A_r A_rᵀ) = dMax / dMin ≤ N - 1 < N` when `∀ i, 1 ≤ G.degree i`
(`dipa_algorithm_revised_final.tex:540`, where the paper writes "condition number of `A`" for
`κ₂(A_r A_rᵀ)`). -/
theorem rowConstraintMatrix_gram_cond_bounds [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ i : V, 1 ≤ G.degree i) :
    (G.maxDegree : ℝ) / (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 ∧
      (G.maxDegree : ℝ) / (G.minDegree : ℝ) < (Fintype.card V : ℝ) := by
  obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
  obtain ⟨vmax, hvmax⟩ := G.exists_maximal_degree_vertex
  have hmax_lt : G.maxDegree < Fintype.card V := hvmax ▸ G.degree_lt_card_verts vmax
  have hdiv : (G.maxDegree : ℝ) / G.minDegree ≤ G.maxDegree :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hvmin ▸ hdeg vmin)
  have hmax_r : (G.maxDegree : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hmax_lt
  exact ⟨hdiv.trans (by linarith), hdiv.trans_lt (by exact_mod_cast hmax_lt)⟩

/-- Concrete discrepancy theorem for `dipa_algorithm_revised_final.tex:540`: on `pathGraph 3`
(degrees `1, 2, 1`), `A_r * A_rᵀ = diag(1, 2, 1)` satisfies `G.minDegree = 1`, `G.maxDegree = 2`,
`κ₂(A_r A_rᵀ) = G.maxDegree / G.minDegree = 2`, and `Real.sqrt (G.maxDegree / G.minDegree) ≠
G.maxDegree / G.minDegree` (`κ₂(A_r) = √2 ≠ 2`). -/
theorem rowConstraintMatrix_gram_cond_discrepancy :
    let G := SimpleGraph.pathGraph 3
    (∀ i : Fin 3, 1 ≤ G.degree i) ∧
      rowConstraintMatrix G * (rowConstraintMatrix G)ᵀ = Matrix.diagonal ![1, 2, 1] ∧
      G.minDegree = 1 ∧ G.maxDegree = 2 ∧
      (G.maxDegree : ℝ) / (G.minDegree : ℝ) = 2 ∧
      Real.sqrt ((G.maxDegree : ℝ) / (G.minDegree : ℝ)) ≠
        (G.maxDegree : ℝ) / (G.minDegree : ℝ) := by
  intro G
  have hdeg : ∀ i : Fin 3, G.degree i = ![1, 2, 1] i := fun i ↦ by
    have hcard : G.degree i = ∑ j : Fin 3, if G.Adj i j then 1 else 0 := by
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1; ext w; simp
    rw [hcard]
    fin_cases i <;> rw [Fin.sum_univ_three] <;> simp [G, SimpleGraph.pathGraph_adj]
  have hmin : G.minDegree = 1 := by
    rw [minDegree_eq_inf']
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
      fin_cases i <;> simp [hdeg])
    exact (Finset.inf'_le (fun i ↦ G.degree i) (Finset.mem_univ (0 : Fin 3))).trans_eq (hdeg 0)
  have hmax : G.maxDegree = 2 := by
    rw [maxDegree_eq_sup']
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
      fin_cases i <;> simp [hdeg]) ?_
    exact (hdeg 1).symm.trans_le
      (Finset.le_sup' (fun i ↦ G.degree i) (Finset.mem_univ (1 : Fin 3)))
  have hratio : (G.maxDegree : ℝ) / (G.minDegree : ℝ) = 2 := by rw [hmin, hmax]; norm_num
  refine ⟨fun i ↦ by fin_cases i <;> simp [hdeg], ?_, hmin, hmax, hratio, ?_⟩
  · rw [rowConstraintMatrix_mul_transpose]; ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [hdeg]
    · simp [hij]
  · rw [hratio]
    exact (Real.sqrt_lt_self_iff.mpr (by norm_num)).ne

/-- If every vertex has positive degree, there exists a pivot dart at each vertex. -/
theorem exists_pivot_of_degree_pos [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ i : V, 0 < G.degree i) : ∃ pivot : V → G.Dart, ∀ i : V, (pivot i).fst = i := by
  have hex : ∀ i : V, ∃ d : G.Dart, d.fst = i := fun i ↦ by
    obtain ⟨j, hij⟩ := (G.degree_pos_iff_exists_adj i).mp (hdeg i); exact ⟨⟨(i, j), hij⟩, rfl⟩
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩

/-- Sparse null-space matrix `Z` for `rowConstraintMatrix G`
(`dipa_algorithm_revised_final.tex:542-550`). -/
noncomputable def stochasticNullSpace (G : SimpleGraph V) (pivot : V → G.Dart) :
    Matrix G.Dart {d : G.Dart // d ≠ pivot d.fst} ℝ :=
  let := Classical.decEq G.Dart
  Matrix.of fun r c ↦ if r = c.1 then 1 else if r = pivot c.1.fst then -1 else 0

/-- Entry of `stochasticNullSpace G pivot` at row `c.1` is `1`. -/
@[simp] theorem stochasticNullSpace_apply_self (G : SimpleGraph V) (pivot : V → G.Dart)
    (c : {d : G.Dart // d ≠ pivot d.fst}) :
    stochasticNullSpace G pivot c.1 c = 1 := by
  dsimp only [stochasticNullSpace]
  simp

/-- Entry of `stochasticNullSpace G pivot` at row `pivot c.1.fst` is `-1`. -/
@[simp] theorem stochasticNullSpace_apply_pivot (G : SimpleGraph V) (pivot : V → G.Dart)
    (c : {d : G.Dart // d ≠ pivot d.fst}) :
    stochasticNullSpace G pivot (pivot c.1.fst) c = -1 := by
  dsimp only [stochasticNullSpace]
  simp [c.2.symm]

/-- Off-support entries of `stochasticNullSpace G pivot` are `0`. -/
theorem stochasticNullSpace_apply_ne (G : SimpleGraph V) (pivot : V → G.Dart)
    {r : G.Dart} {c : {d : G.Dart // d ≠ pivot d.fst}} (h₁ : r ≠ c.1)
    (h₂ : r ≠ pivot c.1.fst) :
    stochasticNullSpace G pivot r c = 0 := by
  dsimp only [stochasticNullSpace]
  simp [h₁, h₂]

/-- Every entry of `stochasticNullSpace G pivot` lies in `{-1, 0, 1}`. -/
theorem stochasticNullSpace_apply_mem (G : SimpleGraph V) (pivot : V → G.Dart)
    (r : G.Dart) (c : {d : G.Dart // d ≠ pivot d.fst}) :
    stochasticNullSpace G pivot r c ∈ ({-1, 0, 1} : Set ℝ) := by
  dsimp only [stochasticNullSpace]
  simp only [Matrix.of_apply]
  split_ifs <;> simp

/-- Incidence matrix `S` of non-pivot outgoing darts appearing in `Â = [I | S]`. -/
def nonPivotColMatrix (G : SimpleGraph V) [DecidableEq V] (pivot : V → G.Dart) :
    Matrix V {d : G.Dart // d ≠ pivot d.fst} ℝ :=
  Matrix.of fun i c ↦ if c.1.fst = i then 1 else 0

/-- Entrywise evaluation of `nonPivotColMatrix`. -/
@[simp] theorem nonPivotColMatrix_apply (G : SimpleGraph V) [DecidableEq V] (pivot : V → G.Dart)
    (i : V) (c : {d : G.Dart // d ≠ pivot d.fst}) :
    nonPivotColMatrix G pivot i c = if c.1.fst = i then 1 else 0 := by rfl

/-- Partition equivalence `G.Dart ≃ V ⊕ {d : G.Dart // d ≠ pivot d.fst}` placing pivot darts
first and non-pivot darts second (`dipa_algorithm_revised_final.tex:542`). -/
def dartPivotEquiv (G : SimpleGraph V) [DecidableEq V] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) :
    G.Dart ≃ V ⊕ {d : G.Dart // d ≠ pivot d.fst} where
  toFun d := if h : d = pivot d.fst then Sum.inl d.fst else Sum.inr ⟨d, h⟩
  invFun := Sum.elim pivot Subtype.val
  left_inv d := by
    dsimp only; split_ifs with h
    · exact h.symm
    · rfl
  right_inv x := by
    cases x with
    | inl i =>
      dsimp only [Sum.elim]; split_ifs with h
      · exact congrArg Sum.inl (hpivot i)
      · exact absurd (by rw [hpivot i]) h
    | inr c =>
      dsimp only [Sum.elim]; split_ifs with h
      · exact absurd h c.2
      · rfl

private lemma dartPivotEquiv_apply_of_eq [DecidableEq V] (G : SimpleGraph V) (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) {d : G.Dart} (hd : d = pivot d.fst) :
    dartPivotEquiv G pivot hpivot d = Sum.inl d.fst := by
  dsimp only [dartPivotEquiv, Equiv.coe_fn_mk]; split_ifs; rfl

private lemma dartPivotEquiv_apply_of_ne [DecidableEq V] (G : SimpleGraph V) (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) {d : G.Dart} (hd : d ≠ pivot d.fst) :
    dartPivotEquiv G pivot hpivot d = Sum.inr ⟨d, hd⟩ := by
  dsimp only [dartPivotEquiv, Equiv.coe_fn_mk]; split_ifs with h
  · exact absurd h hd
  · rfl

private lemma rowConstraintMatrix_submatrix_dartPivotEquiv (G : SimpleGraph V) [DecidableEq V]
    (pivot : V → G.Dart) (hpivot : ∀ i : V, (pivot i).fst = i) :
    (rowConstraintMatrix G).submatrix id (dartPivotEquiv G pivot hpivot).symm =
      Matrix.fromCols (1 : Matrix V V ℝ) (nonPivotColMatrix G pivot) := by
  ext i x; cases x with
  | inl j => simp [Matrix.submatrix_apply, hpivot j, Matrix.one_apply, eq_comm, dartPivotEquiv]
  | inr c => simp [Matrix.submatrix_apply, dartPivotEquiv]

private lemma stochasticNullSpace_eq_submatrix_blockNullSpace [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (pivot : V → G.Dart) (hpivot : ∀ i : V, (pivot i).fst = i)
    [DecidableEq {d : G.Dart // d ≠ pivot d.fst}] :
    stochasticNullSpace G pivot = (blockNullSpace (1 : Matrix V V ℝ)
      (nonPivotColMatrix G pivot)).submatrix (dartPivotEquiv G pivot hpivot) id := by
  ext r c; rw [Matrix.submatrix_apply, id_eq]
  rcases eq_or_ne r (pivot r.fst) with hr | hr
  · rw [dartPivotEquiv_apply_of_eq G pivot hpivot hr, blockNullSpace_apply_inl, inv_one,
      Matrix.one_mul, nonPivotColMatrix_apply]
    by_cases hrc : c.1.fst = r.fst
    · have hval : stochasticNullSpace G pivot r c = -1 := by
        rw [show r = pivot c.1.fst from by rw [hr, hrc], stochasticNullSpace_apply_pivot]
      rw [hval, ite_eq_left_iff.mpr fun h ↦ absurd hrc h]
    · rw [stochasticNullSpace_apply_ne G pivot (fun h ↦ c.2 (h ▸ hr))
        (fun h ↦ hrc (by rw [← hpivot c.1.fst, ← h])),
        ite_eq_right_iff.mpr fun h ↦ absurd h hrc, neg_zero]
  · rw [dartPivotEquiv_apply_of_ne G pivot hpivot hr, blockNullSpace_apply_inr]
    by_cases hrc : r = c.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Subtype.ext hrc) h,
        show stochasticNullSpace G pivot r c = stochasticNullSpace G pivot c.1 c from
          congrArg (fun x ↦ stochasticNullSpace G pivot x c) hrc, stochasticNullSpace_apply_self]
    · rw [stochasticNullSpace_apply_ne G pivot hrc (fun h ↦ hr (by rw [h, hpivot c.1.fst])),
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) hrc]

/-- Null-space equation `rowConstraintMatrix G * stochasticNullSpace G pivot = 0`. -/
theorem rowConstraintMatrix_mul_stochasticNullSpace [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) :
    rowConstraintMatrix G * stochasticNullSpace G pivot = 0 := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  exact mul_submatrix_blockNullSpace (dartPivotEquiv G pivot hpivot).symm
    (rowConstraintMatrix_submatrix_dartPivotEquiv G pivot hpivot) isUnit_one

/-- `stochasticNullSpace G pivot` has injective matrix-vector product. -/
theorem stochasticNullSpace_mulVec_injective [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) :
    Function.Injective (stochasticNullSpace G pivot).mulVec := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  exact submatrix_blockNullSpace_mulVec_injective (dartPivotEquiv G pivot hpivot).symm _ _

/-- `range (stochasticNullSpace G pivot).mulVecLin = ker (rowConstraintMatrix G).mulVecLin`. -/
theorem range_stochasticNullSpace_eq_ker [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) :
    LinearMap.range (stochasticNullSpace G pivot).mulVecLin =
      LinearMap.ker (rowConstraintMatrix G).mulVecLin := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  exact range_submatrix_blockNullSpace_eq_ker (dartPivotEquiv G pivot hpivot).symm
    (rowConstraintMatrix_submatrix_dartPivotEquiv G pivot hpivot) isUnit_one

/-- Full-rank property `IsUnit [A_rᵀ | Z]` (up to the dart partition equivalence). -/
theorem isUnit_fromCols_transpose_stochasticNullSpace [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) :
    IsUnit ((Matrix.fromCols (rowConstraintMatrix G)ᵀ
      (stochasticNullSpace G pivot)).submatrix id (dartPivotEquiv G pivot hpivot)) := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  exact isUnit_fromCols_transpose_submatrix_blockNullSpace (dartPivotEquiv G pivot hpivot).symm
    (rowConstraintMatrix_submatrix_dartPivotEquiv G pivot hpivot) isUnit_one

/-- Full rank of `[A_rᵀ | Z]` (`rank = |G.Dart|`). -/
theorem rank_fromCols_transpose_stochasticNullSpace [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) :
    (Matrix.fromCols (rowConstraintMatrix G)ᵀ (stochasticNullSpace G pivot)).rank =
      Fintype.card G.Dart := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  exact rank_fromCols_transpose_submatrix_blockNullSpace (dartPivotEquiv G pivot hpivot).symm
    (rowConstraintMatrix_submatrix_dartPivotEquiv G pivot hpivot) isUnit_one

/-- Multiplication-free action of `stochasticNullSpace G pivot` at a non-pivot dart `d`. -/
theorem stochasticNullSpace_mulVec_apply_of_ne_pivot [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (v : {d : G.Dart // d ≠ pivot d.fst} → ℝ)
    {d : G.Dart} (hd : d ≠ pivot d.fst) :
    (stochasticNullSpace G pivot *ᵥ v) d = v ⟨d, hd⟩ := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    dartPivotEquiv_apply_of_ne G pivot hpivot hd, blockNullSpace_apply_inr]
  rw [Finset.sum_eq_single ⟨d, hd⟩ (fun c _ hcd ↦ by simp [hcd.symm])
    (fun hc ↦ absurd (Finset.mem_univ _) hc)]; simp

/-- Multiplication-free action of `stochasticNullSpace G pivot` at a pivot dart `d = pivot
d.fst`: negates the sum of `v` over non-pivot darts leaving `d.fst`. -/
theorem stochasticNullSpace_mulVec_apply_of_eq_pivot [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (v : {d : G.Dart // d ≠ pivot d.fst} → ℝ)
    {d : G.Dart} (hd : d = pivot d.fst) :
    (stochasticNullSpace G pivot *ᵥ v) d =
      -∑ c ∈ Finset.univ.filter (fun c : {d' : G.Dart // d' ≠ pivot d'.fst} ↦ c.1.fst = d.fst),
        v c := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    dartPivotEquiv_apply_of_eq G pivot hpivot hd, blockNullSpace_apply_inl, inv_one,
    Matrix.one_mul, nonPivotColMatrix_apply]
  rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp

/-- Exact Gram matrix `Zᵀ * Z = 1 + Sᵀ * S` for `stochasticNullSpace G pivot`. -/
theorem stochasticNullSpace_transpose_mul_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) :
    (stochasticNullSpace G pivot)ᵀ * stochasticNullSpace G pivot =
      1 + (nonPivotColMatrix G pivot)ᵀ * nonPivotColMatrix G pivot := by
  rw [stochasticNullSpace_eq_submatrix_blockNullSpace G pivot hpivot]
  ext c₁ c₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (dartPivotEquiv G pivot hpivot).symm, Fintype.sum_sum_type]
  simp_rw [Equiv.apply_symm_apply]
  have htop : (∑ i : V, blockNullSpace (1 : Matrix V V ℝ) (nonPivotColMatrix G pivot)
      (Sum.inl i) c₁ * blockNullSpace (1 : Matrix V V ℝ) (nonPivotColMatrix G pivot)
      (Sum.inl i) c₂) = ((nonPivotColMatrix G pivot)ᵀ * nonPivotColMatrix G pivot) c₁ c₂ := by
    simp only [blockNullSpace_apply_inl, inv_one, Matrix.one_mul, neg_mul_neg]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hbot : (∑ k : {d : G.Dart // d ≠ pivot d.fst}, blockNullSpace (1 : Matrix V V ℝ)
      (nonPivotColMatrix G pivot) (Sum.inr k) c₁ * blockNullSpace (1 : Matrix V V ℝ)
      (nonPivotColMatrix G pivot) (Sum.inr k) c₂) = (1 : Matrix _ _ ℝ) c₁ c₂ := by
    simp only [blockNullSpace_apply_inr, Matrix.one_apply]; by_cases h12 : c₁ = c₂
    · subst h12; simp only [↓reduceIte]
      rw [Finset.sum_eq_single c₁] <;> simp (config := { contextual := true }) [eq_comm]
    · simp only [h12, ↓reduceIte]; exact Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) h12
        · simp
        · simp
        · simp
  rw [htop, hbot, Matrix.add_apply, add_comm]

private lemma card_nonPivot_fiber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (i : V) :
    #(Finset.univ.filter (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i)) + 1 =
      G.degree i := by
  let fib := Finset.univ.filter (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i)
  have hset : ({d : G.Dart | d.fst = i} : Finset G.Dart) =
      insert (pivot i) (fib.image Subtype.val) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, fib]
    exact ⟨fun hd ↦ if hdp : d = pivot i then Or.inl hdp else Or.inr ⟨⟨d, hd ▸ hdp⟩, hd, rfl⟩,
      by
        rintro (rfl | ⟨c, hc, rfl⟩)
        · exact hpivot i
        · exact hc⟩
  have hnot : pivot i ∉ fib.image Subtype.val := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, fib]; intro c hc hceq; exact c.2 (hc ▸ hceq)
  rw [← G.dart_fst_fiber_card_eq_degree i, hset, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective fib Subtype.val_injective]

/-- Rayleigh bounds `v ⬝ᵥ v ≤ v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) ≤ dMax * (v ⬝ᵥ v)`. -/
theorem stochasticNullSpace_gram_rayleigh_bounds [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (v : {d : G.Dart // d ≠ pivot d.fst} → ℝ) :
    v ⬝ᵥ v ≤ v ⬝ᵥ (((stochasticNullSpace G pivot)ᵀ * stochasticNullSpace G pivot) *ᵥ v) ∧
      v ⬝ᵥ (((stochasticNullSpace G pivot)ᵀ * stochasticNullSpace G pivot) *ᵥ v) ≤
        (G.maxDegree : ℝ) * (v ⬝ᵥ v) := by
  rw [stochasticNullSpace_transpose_mul_self G pivot hpivot, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _), ?_⟩
  have hfib_sum : (nonPivotColMatrix G pivot *ᵥ v) ⬝ᵥ (nonPivotColMatrix G pivot *ᵥ v) =
      ∑ i : V, (∑ c ∈ Finset.univ.filter
        (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i), v c) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, nonPivotColMatrix_apply, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_filter]
  have hpart : ∑ i : V, ∑ c ∈ Finset.univ.filter
      (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i), v c * v c = v ⬝ᵥ v := by
    simp only [dotProduct, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ by simp
  have hle : (nonPivotColMatrix G pivot *ᵥ v) ⬝ᵥ (nonPivotColMatrix G pivot *ᵥ v) ≤
      ((G.maxDegree : ℝ) - 1) * (v ⬝ᵥ v) := by
    rw [hfib_sum, ← hpart, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    let fib := Finset.univ.filter (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq fib (fun _ ↦ (1 : ℝ)) v
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard : (fib.card : ℝ) ≤ G.maxDegree - 1 := by
      have : (fib.card : ℝ) + 1 ≤ G.maxDegree := by
        exact_mod_cast (card_nonPivot_fiber G pivot hpivot i).symm ▸ G.degree_le_maxDegree i
      linarith
    rw [Finset.sum_congr rfl fun c _ ↦ sq (v c)] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  linarith

/-- Attainment of the upper Rayleigh bound `dMax * (v ⬝ᵥ v)` when `2 ≤ G.maxDegree`. -/
theorem stochasticNullSpace_gram_rayleigh_eq_maxDegree [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (hmax : 2 ≤ G.maxDegree) :
    ∃ v : {d : G.Dart // d ≠ pivot d.fst} → ℝ, v ≠ 0 ∧
      v ⬝ᵥ (((stochasticNullSpace G pivot)ᵀ * stochasticNullSpace G pivot) *ᵥ v) =
        (G.maxDegree : ℝ) * (v ⬝ᵥ v) := by
  obtain ⟨i₀, hi₀⟩ := G.exists_maximal_degree_vertex
  let fib := Finset.univ.filter (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i₀)
  have hfib_card : fib.card + 1 = G.maxDegree := hi₀ ▸ card_nonPivot_fiber G pivot hpivot i₀
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < fib.card)
  let v : {d : G.Dart // d ≠ pivot d.fst} → ℝ := fun c ↦ if c.1.fst = i₀ then 1 else 0
  refine ⟨v, fun hv0 ↦ ?_, ?_⟩
  · have hc0 := congr_fun hv0 c₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib] at hc₀; simp [v, hc₀] at hc0
  · rw [stochasticNullSpace_transpose_mul_self G pivot hpivot, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hvv : v ⬝ᵥ v = (fib.card : ℝ) := by
      have hsum : v ⬝ᵥ v = ∑ c : {d : G.Dart // d ≠ pivot d.fst},
          if c.1.fst = i₀ then (1 : ℝ) else 0 := by
        simp only [dotProduct, v]
        exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_boole]
    have hSv : nonPivotColMatrix G pivot *ᵥ v = fun i ↦ if i = i₀ then (fib.card : ℝ) else 0 := by
      ext i; by_cases hi : i = i₀
      · subst hi
        have hsum : (nonPivotColMatrix G pivot *ᵥ v) i =
            ∑ c : {d : G.Dart // d ≠ pivot d.fst}, if c.1.fst = i then (1 : ℝ) else 0 := by
          simp only [Matrix.mulVec, dotProduct, nonPivotColMatrix_apply, v]
          exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
        simpa [fib, Finset.sum_boole] using hsum
      · simp only [Matrix.mulVec, dotProduct, nonPivotColMatrix_apply, v, hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ ↦ by
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hi
          · simp
          · simp
          · simp
    have hSvv : (nonPivotColMatrix G pivot *ᵥ v) ⬝ᵥ (nonPivotColMatrix G pivot *ᵥ v) =
        (fib.card : ℝ) * (fib.card : ℝ) := by rw [hSv]; simp [dotProduct]
    have hcast : (G.maxDegree : ℝ) = (fib.card : ℝ) + 1 := by exact_mod_cast hfib_card.symm
    rw [hvv, hSvv, hcast]; ring

/-- If some vertex has degree `≥ 3`, the lower Rayleigh bound `v ⬝ᵥ v` for `Zᵀ * Z` is attained
at a nonzero vector, so `κ₂(Zᵀ Z) = dMax` (`dipa_algorithm_revised_final.tex:550`). -/
theorem stochasticNullSpace_gram_rayleigh_eq_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (hdeg3 : ∃ i : V, 3 ≤ G.degree i) :
    ∃ v : {d : G.Dart // d ≠ pivot d.fst} → ℝ, v ≠ 0 ∧
      v ⬝ᵥ (((stochasticNullSpace G pivot)ᵀ * stochasticNullSpace G pivot) *ᵥ v) = v ⬝ᵥ v := by
  obtain ⟨i₀, hi₀⟩ := hdeg3
  let fib := Finset.univ.filter (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i₀)
  have hfib_card : fib.card + 1 = G.degree i₀ := card_nonPivot_fiber G pivot hpivot i₀
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < fib.card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib] at hc₁ hc₂
  let v : {d : G.Dart // d ≠ pivot d.fst} → ℝ := Pi.single c₁ 1 - Pi.single c₂ 1
  refine ⟨v, fun hv0 ↦ by simpa [v, hne] using congr_fun hv0 c₁, ?_⟩
  rw [stochasticNullSpace_transpose_mul_self G pivot hpivot, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hSv : nonPivotColMatrix G pivot *ᵥ v = 0 := by
    ext i; dsimp only [v]; rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    have hs : ∀ c : {d : G.Dart // d ≠ pivot d.fst}, c.1.fst = i₀ →
        (nonPivotColMatrix G pivot *ᵥ Pi.single c (1 : ℝ)) i = if i₀ = i then 1 else 0 := by
      intro c hc; simp only [Matrix.mulVec, dotProduct, nonPivotColMatrix_apply]
      rw [Finset.sum_eq_single c (fun b _ hbc ↦ by simp [Pi.single_eq_of_ne hbc])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]; simp [hc]
    rw [hs c₁ hc₁, hs c₂ hc₂]
  rw [hSv, dotProduct_zero, add_zero]

/-- For a 2-regular graph, `Zᵀ * Z = 2 • 1`, so `Z` is completely well-conditioned (`κ₂ = 1`). -/
theorem stochasticNullSpace_gram_eq_two_smul_one_of_regular [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (hreg : G.IsRegularOfDegree 2) :
    (stochasticNullSpace G pivot)ᵀ * stochasticNullSpace G pivot = (2 : ℝ) • 1 := by
  rw [stochasticNullSpace_transpose_mul_self G pivot hpivot]; ext c₁ c₂
  have hSS : ((nonPivotColMatrix G pivot)ᵀ * nonPivotColMatrix G pivot) c₁ c₂ =
      (1 : Matrix _ _ ℝ) c₁ c₂ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, nonPivotColMatrix_apply, Matrix.one_apply]
    by_cases h12 : c₁ = c₂
    · subst h12; simp only [↓reduceIte]
      rw [Finset.sum_eq_single c₁.1.fst] <;> simp (config := { contextual := true }) [eq_comm]
    · simp only [h12, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi1 : c₁.1.fst = i
      · have hi2 : c₂.1.fst ≠ i := fun hi2' ↦ by
          let fib := Finset.univ.filter (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i)
          have hcard1 : fib.card + 1 = 2 :=
            (card_nonPivot_fiber G pivot hpivot i).trans (hreg.degree_eq i)
          exact h12 (Finset.card_le_one.mp (by omega : fib.card ≤ 1) c₁
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩) c₂
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2'⟩))
        simp [hi1, hi2]
      · simp [hi1]
  rw [Matrix.add_apply, hSS, Matrix.smul_apply, smul_eq_mul]; ring

/-- Sharp condition-number bound for `dipa_algorithm_revised_final.tex:550`: whenever
`∃ i, 3 ≤ G.degree i`, all Rayleigh quotients of `Zᵀ * Z` lie in `[1, G.maxDegree]` and both
endpoints are attained at nonzero vectors, giving `κ₂(Zᵀ Z) = G.maxDegree` and
`κ₂(Z) = √(G.maxDegree) ≠ G.maxDegree`. -/
theorem stochasticNullSpace_gram_cond_eq_maxDegree_of_exists_three_le
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pivot : V → G.Dart) (hpivot : ∀ i : V, (pivot i).fst = i)
    (hdeg3 : ∃ i : V, 3 ≤ G.degree i) :
    let Z := stochasticNullSpace G pivot
    2 ≤ G.maxDegree ∧
      (∀ v : {d : G.Dart // d ≠ pivot d.fst} → ℝ,
        v ⬝ᵥ v ≤ v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) ∧
          v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) ≤ (G.maxDegree : ℝ) * (v ⬝ᵥ v)) ∧
      (∃ v₁ : {d : G.Dart // d ≠ pivot d.fst} → ℝ,
        v₁ ≠ 0 ∧ v₁ ⬝ᵥ ((Zᵀ * Z) *ᵥ v₁) = v₁ ⬝ᵥ v₁) ∧
      (∃ v₂ : {d : G.Dart // d ≠ pivot d.fst} → ℝ,
        v₂ ≠ 0 ∧ v₂ ⬝ᵥ ((Zᵀ * Z) *ᵥ v₂) = (G.maxDegree : ℝ) * (v₂ ⬝ᵥ v₂)) ∧
      (G.maxDegree : ℝ) / 1 = (G.maxDegree : ℝ) ∧
      Real.sqrt (G.maxDegree : ℝ) ≠ (G.maxDegree : ℝ) := by
  intro Z
  obtain ⟨i₀, hi₀⟩ := hdeg3
  have hmax3 : 3 ≤ G.maxDegree := hi₀.trans (G.degree_le_maxDegree i₀)
  refine ⟨by omega, stochasticNullSpace_gram_rayleigh_bounds G pivot hpivot,
    stochasticNullSpace_gram_rayleigh_eq_one G pivot hpivot ⟨i₀, hi₀⟩,
    stochasticNullSpace_gram_rayleigh_eq_maxDegree G pivot hpivot (by omega),
    div_one _, (Real.sqrt_lt_self_iff.mpr (by exact_mod_cast (by omega : 1 < G.maxDegree))).ne⟩

/-- Condition-number discrepancy for `dipa_algorithm_revised_final.tex:550` on any finite
nonempty 2-regular graph: `G.maxDegree = 2`, the null-space column index type is nonempty
(`1 ≤ card`), and every `v` satisfies `(Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = 2 * (v ⬝ᵥ v)`, so every nonzero
vector has Rayleigh quotient `2` and `κ₂(Z) = κ₂(Zᵀ Z) = 1 ≠ 2 = G.maxDegree`. -/
theorem stochasticNullSpace_cond_discrepancy_of_two_regular
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pivot : V → G.Dart) (hpivot : ∀ i : V, (pivot i).fst = i)
    (hreg : G.IsRegularOfDegree 2) :
    let Z := stochasticNullSpace G pivot
    G.maxDegree = 2 ∧
      1 ≤ Fintype.card {d : G.Dart // d ≠ pivot d.fst} ∧
      (∃ v₀ : {d : G.Dart // d ≠ pivot d.fst} → ℝ, v₀ ≠ 0) ∧
      (∀ v : {d : G.Dart // d ≠ pivot d.fst} → ℝ,
        (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = 2 * (v ⬝ᵥ v)) ∧
      (1 : ℝ) ≠ (G.maxDegree : ℝ) := by
  intro Z
  have hmax : G.maxDegree = 2 := hreg.maxDegree_eq
  have hcard : 1 ≤ Fintype.card {d : G.Dart // d ≠ pivot d.fst} := by
    let i₀ := Classical.arbitrary V
    let fib := Finset.univ.filter (fun c : {d : G.Dart // d ≠ pivot d.fst} ↦ c.1.fst = i₀)
    have hfib : fib.card + 1 = 2 :=
      (card_nonPivot_fiber G pivot hpivot i₀).trans (hreg.degree_eq i₀)
    have hle : fib.card ≤ Fintype.card {d : G.Dart // d ≠ pivot d.fst} := fib.card_le_univ
    omega
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  have hgram : Zᵀ * Z = (2 : ℝ) • 1 :=
    stochasticNullSpace_gram_eq_two_smul_one_of_regular G pivot hpivot hreg
  refine ⟨hmax, hcard, ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h c₀)⟩, fun v ↦ ?_, ?_⟩
  · calc
      (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = v ⬝ᵥ (Zᵀ *ᵥ (Z *ᵥ v)) := by
        symm
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ (((2 : ℝ) • (1 : Matrix _ _ ℝ)) *ᵥ v) := by rw [hgram]
      _ = 2 * (v ⬝ᵥ v) := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [hmax]; norm_num

private lemma completeGraph_fin_three_isRegularOfDegree_two :
    (completeGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by
  have hcard : (completeGraph (Fin 3)).degree v =
      ∑ w : Fin 3, if (completeGraph (Fin 3)).Adj v w then 1 else 0 := by
    rw [← (completeGraph (Fin 3)).card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext w; simp [eq_comm]
  rw [hcard]
  fin_cases v <;> rw [Fin.sum_univ_three] <;> simp

/-- Concrete `K₃` witness refuting `κ₂(Z) = max_i d_i` (`dipa_algorithm_revised_final.tex:550`):
on `completeGraph (Fin 3)`, pivots exist (`∀ i, (pivot i).fst = i`), and for every such `pivot`,
`G.maxDegree = 2`, `Zᵀ * Z = 2 • 1`, and `(Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = 2 * (v ⬝ᵥ v)` for all `v`,
so `κ₂(Z) = κ₂(Zᵀ Z) = 1 ≠ 2 = G.maxDegree`. -/
theorem stochasticNullSpace_cond_discrepancy_completeGraph_fin_three :
    let G := completeGraph (Fin 3)
    G.IsRegularOfDegree 2 ∧ G.maxDegree = 2 ∧
      (∃ pivot : Fin 3 → G.Dart, ∀ i : Fin 3, (pivot i).fst = i) ∧
      ∀ pivot : Fin 3 → G.Dart, (∀ i : Fin 3, (pivot i).fst = i) →
        let Z := stochasticNullSpace G pivot
        Zᵀ * Z = (2 : ℝ) • (1 : Matrix _ _ ℝ) ∧
          (∃ v₀ : {d : G.Dart // d ≠ pivot d.fst} → ℝ, v₀ ≠ 0) ∧
          (∀ v : {d : G.Dart // d ≠ pivot d.fst} → ℝ,
            (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = 2 * (v ⬝ᵥ v)) ∧
          (1 : ℝ) ≠ (G.maxDegree : ℝ) := by
  intro G
  have hreg : G.IsRegularOfDegree 2 := completeGraph_fin_three_isRegularOfDegree_two
  refine ⟨hreg, hreg.maxDegree_eq,
    exists_pivot_of_degree_pos G fun i ↦ by rw [hreg.degree_eq i]; decide, ?_⟩
  intro pivot hpivot Z
  obtain ⟨_, _, hv₀, hray, hne⟩ :=
    stochasticNullSpace_cond_discrepancy_of_two_regular G pivot hpivot hreg
  exact ⟨stochasticNullSpace_gram_eq_two_smul_one_of_regular G pivot hpivot hreg, hv₀, hray, hne⟩

/-- Rayleigh-scaled ambient negative-curvature bound for `stochasticNullSpace G pivot`
(`dipa_algorithm_revised_final.tex:495, 502-506`): when `1 ≤ G.maxDegree` and `0 ≤ δ`,
`d_z ⬝ᵥ ((Zᵀ * H * Z + δ • 1) *ᵥ d_z) ≤ 0` yields `d ⬝ᵥ (H *ᵥ d) ≤ (-δ / G.maxDegree) *
(d ⬝ᵥ d)` for `d = Z *ᵥ d_z`. -/
theorem stochasticNullSpace_negative_curvature_bound [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pivot : V → G.Dart)
    (hpivot : ∀ i : V, (pivot i).fst = i) (hmax : 1 ≤ G.maxDegree)
    {H : Matrix G.Dart G.Dart ℝ} {g : G.Dart → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {d_z : {d : G.Dart // d ≠ pivot d.fst} → ℝ}
    (hcurv : d_z ⬝ᵥ (((stochasticNullSpace G pivot)ᵀ * H * stochasticNullSpace G pivot +
      δ • (1 : Matrix _ _ ℝ)) *ᵥ d_z) ≤ 0) :
    let Z := stochasticNullSpace G pivot
    let d : G.Dart → ℝ := Z *ᵥ d_z
    let d' : G.Dart → ℝ := if 0 < d ⬝ᵥ g then -d else d
    rowConstraintMatrix G *ᵥ d = 0 ∧
      d ⬝ᵥ (H *ᵥ d) ≤ (-δ / (G.maxDegree : ℝ)) * (d ⬝ᵥ d) ∧
      rowConstraintMatrix G *ᵥ d' = 0 ∧ d' ⬝ᵥ g ≤ 0 ∧
      d' ⬝ᵥ (H *ᵥ d') ≤ (-δ / (G.maxDegree : ℝ)) * (d' ⬝ᵥ d') :=
  negative_curvature_direction_bound_of_rayleigh_le
    (rowConstraintMatrix_mul_stochasticNullSpace G pivot hpivot) hδ
    (by exact_mod_cast (by omega : 0 < G.maxDegree))
    (fun v ↦ (stochasticNullSpace_gram_rayleigh_bounds G pivot hpivot v).2) hcurv

/-- Concrete `K₃` counterexample refuting the literal bound `d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)` of
`dipa_algorithm_revised_final.tex:495, 502-506` for `Z = stochasticNullSpace (completeGraph
(Fin 3)) pivot`: for every valid `pivot`, with `H = (-3 / 4 : ℝ) • 1`, `δ = 1` (`0 < δ`), and
`d_z = fun _ ↦ 1`, one has `A_r * Z = 0`, `d_z ≠ 0`,
`d_z ⬝ᵥ ((Zᵀ * H * Z + δ • 1) *ᵥ d_z) ≤ 0`, yet `¬ (d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d))`. -/
theorem counterexample_stochasticNullSpace_negative_curvature_fin_three
    (pivot : Fin 3 → (completeGraph (Fin 3)).Dart) (hpivot : ∀ i : Fin 3, (pivot i).fst = i) :
    let G := completeGraph (Fin 3)
    let Z := stochasticNullSpace G pivot
    let H : Matrix G.Dart G.Dart ℝ := (-3 / 4 : ℝ) • 1
    let δ : ℝ := 1
    let d_z : {d : G.Dart // d ≠ pivot d.fst} → ℝ := fun _ ↦ 1
    let d : G.Dart → ℝ := Z *ᵥ d_z
    rowConstraintMatrix G * Z = 0 ∧ 0 < δ ∧ d_z ≠ 0 ∧
      d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix _ _ ℝ)) *ᵥ d_z) ≤ 0 ∧
      ¬ (d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)) := by
  intro G Z H δ d_z d
  have hreg : G.IsRegularOfDegree 2 := completeGraph_fin_three_isRegularOfDegree_two
  obtain ⟨_, hcard, _, hray, _⟩ :=
    stochasticNullSpace_cond_discrepancy_of_two_regular G pivot hpivot hreg
  have hgram : Zᵀ * Z = (2 : ℝ) • 1 :=
    stochasticNullSpace_gram_eq_two_smul_one_of_regular G pivot hpivot hreg
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  have hdz_ne : d_z ≠ 0 := fun h ↦ one_ne_zero (congrFun h c₀)
  have hdz_pos : 0 < d_z ⬝ᵥ d_z := by
    have hsum : d_z ⬝ᵥ d_z = (Fintype.card {d : G.Dart // d ≠ pivot d.fst} : ℝ) := by
      simp [d_z, dotProduct]
    rw [hsum]
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hcard
  have hZHZ : Zᵀ * H * Z = (-3 / 2 : ℝ) • 1 := by
    dsimp only [H]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hgram, smul_smul]
    norm_num
  have hcurv : d_z ⬝ᵥ ((Zᵀ * H * Z + δ • (1 : Matrix _ _ ℝ)) *ᵥ d_z) ≤ 0 := by
    rw [hZHZ]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    dsimp only [δ]
    linarith
  have hd_pos : 0 < d ⬝ᵥ d := by rw [hray d_z]; linarith
  have hfail : ¬ (d ⬝ᵥ (H *ᵥ d) ≤ -δ * (d ⬝ᵥ d)) := by
    have hdH : d ⬝ᵥ (H *ᵥ d) = (-3 / 4 : ℝ) * (d ⬝ᵥ d) := by
      dsimp only [H]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hdH]
    dsimp only [δ]
    linarith
  exact ⟨rowConstraintMatrix_mul_stochasticNullSpace G pivot hpivot, by norm_num [δ],
    hdz_ne, hcurv, hfail⟩

end StochasticConstraints

section DoublyStochasticAndTU

variable {V : Type*}

/-- Column-sum constraint matrix `A_c : Matrix V G.Dart ℝ`
(`dipa_algorithm_revised_final.tex:554-557`). -/
def colConstraintMatrix (G : SimpleGraph V) [DecidableEq V] : Matrix V G.Dart ℝ :=
  Matrix.of fun j d ↦ if d.snd = j then 1 else 0

/-- Entrywise evaluation of `colConstraintMatrix`. -/
@[simp] theorem colConstraintMatrix_apply (G : SimpleGraph V) [DecidableEq V] (j : V)
    (d : G.Dart) : colConstraintMatrix G j d = if d.snd = j then 1 else 0 := by rfl

/-- Integer row-constraint matrix `A_r` over `ℤ`. -/
def rowConstraintMatrixInt (G : SimpleGraph V) [DecidableEq V] : Matrix V G.Dart ℤ :=
  Matrix.of fun i d ↦ if d.fst = i then 1 else 0

/-- Integer column-constraint matrix `A_c` over `ℤ`. -/
def colConstraintMatrixInt (G : SimpleGraph V) [DecidableEq V] : Matrix V G.Dart ℤ :=
  Matrix.of fun j d ↦ if d.snd = j then 1 else 0

/-- Integer doubly stochastic constraint matrix `[A_r; A_c]`
(`dipa_algorithm_revised_final.tex:559-561`). -/
def dsConstraintMatrixInt (G : SimpleGraph V) [DecidableEq V] : Matrix (V ⊕ V) G.Dart ℤ :=
  Matrix.fromRows (rowConstraintMatrixInt G) (colConstraintMatrixInt G)

/-- Real doubly stochastic constraint matrix `A = [A_r; A_c]`
(`dipa_algorithm_revised_final.tex:559-561`). -/
def dsConstraintMatrix (G : SimpleGraph V) [DecidableEq V] : Matrix (V ⊕ V) G.Dart ℝ :=
  (dsConstraintMatrixInt G).map Int.cast

/-- `dsConstraintMatrix G = Matrix.fromRows (rowConstraintMatrix G) (colConstraintMatrix G)`. -/
theorem dsConstraintMatrix_eq_fromRows (G : SimpleGraph V) [DecidableEq V] :
    dsConstraintMatrix G = Matrix.fromRows (rowConstraintMatrix G) (colConstraintMatrix G) := by
  ext x d; cases x <;> simp [dsConstraintMatrix, dsConstraintMatrixInt, rowConstraintMatrixInt,
    colConstraintMatrixInt]

/-- Top-block entry of `dsConstraintMatrixInt G`. -/
@[simp] theorem dsConstraintMatrixInt_apply_inl (G : SimpleGraph V) [DecidableEq V] (i : V)
    (d : G.Dart) : dsConstraintMatrixInt G (Sum.inl i) d = if d.fst = i then 1 else 0 := by rfl

/-- Bottom-block entry of `dsConstraintMatrixInt G`. -/
@[simp] theorem dsConstraintMatrixInt_apply_inr (G : SimpleGraph V) [DecidableEq V] (j : V)
    (d : G.Dart) : dsConstraintMatrixInt G (Sum.inr j) d = if d.snd = j then 1 else 0 := by rfl

/-- Top-block entry of `dsConstraintMatrix G`. -/
@[simp] theorem dsConstraintMatrix_apply_inl (G : SimpleGraph V) [DecidableEq V] (i : V)
    (d : G.Dart) : dsConstraintMatrix G (Sum.inl i) d = if d.fst = i then 1 else 0 := by
  rw [dsConstraintMatrix_eq_fromRows, Matrix.fromRows_apply_inl, rowConstraintMatrix_apply]

/-- Bottom-block entry of `dsConstraintMatrix G`. -/
@[simp] theorem dsConstraintMatrix_apply_inr (G : SimpleGraph V) [DecidableEq V] (j : V)
    (d : G.Dart) : dsConstraintMatrix G (Sum.inr j) d = if d.snd = j then 1 else 0 := by
  rw [dsConstraintMatrix_eq_fromRows, Matrix.fromRows_apply_inr, colConstraintMatrix_apply]

private lemma colConstraintMatrix_mulVec_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.Dart → ℝ) (j : V) :
    (colConstraintMatrix G *ᵥ x) j =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.snd = j), x d := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]

/-- `x ≥ 0` and `dsConstraintMatrix G *ᵥ x = 1` characterize `doublyStochasticFeasible G`. -/
theorem dsConstraintMatrix_mulVec_one_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.Dart → ℝ) :
    ((∀ d : G.Dart, 0 ≤ x d) ∧ dsConstraintMatrix G *ᵥ x = 1) ↔
      x ∈ doublyStochasticFeasible G := by
  rw [mem_doublyStochasticFeasible_iff, dsConstraintMatrix_eq_fromRows, Matrix.fromRows_mulVec]
  refine and_congr_right fun _ ↦ ?_
  have hsum : Sum.elim (rowConstraintMatrix G *ᵥ x) (colConstraintMatrix G *ᵥ x) = 1 ↔
      rowConstraintMatrix G *ᵥ x = 1 ∧ colConstraintMatrix G *ᵥ x = 1 :=
    ⟨fun h ↦ ⟨by ext i; exact congr_fun h (Sum.inl i), by ext j; exact congr_fun h (Sum.inr j)⟩,
      fun ⟨h1, h2⟩ ↦ by
        ext y; cases y
        · exact congr_fun h1 _
        · exact congr_fun h2 _⟩
  rw [hsum]; exact and_congr
    ⟨fun h i ↦ by rw [← rowConstraintMatrix_mulVec_apply, h, Pi.one_apply],
      fun h ↦ by ext i; rw [rowConstraintMatrix_mulVec_apply, h i, Pi.one_apply]⟩
    ⟨fun h j ↦ by rw [← colConstraintMatrix_mulVec_apply, h, Pi.one_apply],
      fun h ↦ by ext j; rw [colConstraintMatrix_mulVec_apply, h j, Pi.one_apply]⟩

/-- Linear dependence witness `Sum.elim 1 (-1) ᵥ* dsConstraintMatrix G = 0`. -/
theorem sumElim_one_neg_one_vecMul_dsConstraintMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (Sum.elim (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (-1 : ℝ))) ᵥ* dsConstraintMatrix G = 0 := by
  ext d; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

/-- Rank deficiency of `dsConstraintMatrix G`: `rank ≤ 2 * |V| - 1 < 2 * |V|` for nonempty `V`
(`dipa_algorithm_revised_final.tex:563`). -/
theorem dsConstraintMatrix_rank_lt [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (dsConstraintMatrix G).rank ≤ 2 * Fintype.card V - 1 ∧
      (dsConstraintMatrix G).rank < 2 * Fintype.card V := by
  have hle : (dsConstraintMatrix G).rank ≤ 2 * Fintype.card V := by
    have h := Matrix.rank_le_card_height (dsConstraintMatrix G)
    rwa [Fintype.card_sum, ← two_mul] at h
  have hlt : (dsConstraintMatrix G).rank < 2 * Fintype.card V := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let w : V ⊕ V → ℝ := Sum.elim (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (-1 : ℝ))
    obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (by rwa [Fintype.card_sum, ← two_mul] : (dsConstraintMatrix G).rank = Fintype.card (V ⊕ V))) w
    have hw0 : w ⬝ᵥ w = 0 := calc
      w ⬝ᵥ w = w ⬝ᵥ (dsConstraintMatrix G *ᵥ x) := by rw [hx]
      _ = (w ᵥ* dsConstraintMatrix G) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = 0 := by rw [sumElim_one_neg_one_vecMul_dsConstraintMatrix, zero_dotProduct]
    have hw := congr_fun (dotProduct_self_eq_zero.mp hw0) (Sum.inl (Classical.arbitrary V))
    norm_num [w] at hw
  exact ⟨Nat.le_pred_of_lt hlt, hlt⟩

/-- `dsConstraintMatrixInt G` admits the equitable row bicoloring `σ = Sum.elim 1 (-1)`. -/
theorem dsConstraintMatrixInt_hasEquitableRowBicoloring [DecidableEq V] (G : SimpleGraph V) :
    (dsConstraintMatrixInt G).HasEquitableRowBicoloring := by
  rw [Matrix.hasEquitableRowBicoloring_iff]; intro S
  let σ : V ⊕ V → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  refine ⟨σ, fun i _ ↦ by cases i <;> simp [σ], fun d ↦ ?_⟩
  have hpt : ∀ i : V ⊕ V, σ i * dsConstraintMatrixInt G i d =
      (if i = Sum.inl d.fst then (1 : ℤ) else 0) +
        (if i = Sum.inr d.snd then (-1 : ℤ) else 0) := fun i ↦ by cases i <;> simp [σ, eq_comm]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases ha : Sum.inl d.fst ∈ S <;> by_cases hb : Sum.inr d.snd ∈ S <;> simp [ha, hb]

/-- `dsConstraintMatrixInt G` is totally unimodular (Ghouila–Houri). -/
theorem dsConstraintMatrixInt_isTotallyUnimodular [DecidableEq V] (G : SimpleGraph V) :
    (dsConstraintMatrixInt G).IsTotallyUnimodular :=
  (Matrix.isTotallyUnimodular_iff_hasEquitableRowBicoloring _).mpr
    (dsConstraintMatrixInt_hasEquitableRowBicoloring G)

/-- `dsConstraintMatrix G` is totally unimodular over `ℝ`. -/
theorem dsConstraintMatrix_isTotallyUnimodular [DecidableEq V] (G : SimpleGraph V) :
    (dsConstraintMatrix G).IsTotallyUnimodular :=
  Matrix.isTotallyUnimodular_of_int_equitableRowBicoloring
    (dsConstraintMatrixInt_hasEquitableRowBicoloring G)

private lemma mem_range_signType_cast_iff (x : ℤ) :
    x ∈ Set.range (SignType.cast : SignType → ℤ) ↔ x ∈ ({-1, 0, 1} : Set ℤ) :=
  ⟨fun ⟨s, hs⟩ ↦ hs ▸ by cases s <;> simp, by
    rintro (rfl | rfl | rfl); exacts [⟨.neg, rfl⟩, ⟨.zero, rfl⟩, ⟨.pos, rfl⟩]⟩

/-- Cramer / TU integrality theorem for any totally unimodular integer matrix `A` with
`A.submatrix rowPerm colPerm = Matrix.fromCols B S` and `B.IsLowerUnitriangular`
(`dipa_algorithm_revised_final.tex:596-599`). -/
theorem lowerUnitriangular_basis_blockNullSpace_mem_of_tu
    {m n ι s : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq s]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (rowPerm : ι → m) (colPerm : ι ⊕ s → n)
    {B : Matrix ι ι ℤ} {S : Matrix ι s ℤ}
    (hsub : A.submatrix rowPerm colPerm = Matrix.fromCols B S) (hB : B.IsLowerUnitriangular) :
    B.det = 1 ∧ IsUnit (B.map (Int.cast : ℤ → ℝ)) ∧
      ((B.map (Int.cast : ℤ → ℝ))⁻¹ * (S.map (Int.cast : ℤ → ℝ)) =
        (B.adjugate * S).map (Int.cast : ℤ → ℝ)) ∧
      (∀ i : ι, ∀ j : s, (B.adjugate * S) i j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ (r : ι ⊕ s) (j : s),
        blockNullSpace (B.map (Int.cast : ℤ → ℝ)) (S.map (Int.cast : ℤ → ℝ)) r j ∈
          ({-1, 0, 1} : Set ℝ)) := by
  have hdet : B.det = 1 := hB.det_eq_one
  have hBℝ_det : (B.map (Int.cast : ℤ → ℝ)).det = 1 := by rw [← Int.cast_det, hdet, Int.cast_one]
  have hinv_mul : (B.map (Int.cast : ℤ → ℝ))⁻¹ * (S.map (Int.cast : ℤ → ℝ)) =
      (B.adjugate * S).map (Int.cast : ℤ → ℝ) := by
    rw [show (B.map (Int.cast : ℤ → ℝ))⁻¹ = B.adjugate.map (Int.cast : ℤ → ℝ) by
      rw [Matrix.inv_def, hBℝ_det, Ring.inverse_one, one_smul]
      exact (RingHom.map_adjugate (Int.castRingHom ℝ) B).symm]
    ext i j; simp [Matrix.mul_apply]
  have hentries : ∀ i : ι, ∀ j : s, (B.adjugate * S) i j ∈ ({-1, 0, 1} : Set ℤ) := fun i j ↦ by
    have hcramer : (B.adjugate * S) i j = (B.updateCol i fun k ↦ S k j).det := by
      rw [show (B.adjugate * S) i j = (B.adjugate *ᵥ fun k ↦ S k j) i by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply], ← Matrix.cramer_eq_adjugate_mulVec,
        Matrix.cramer_apply]
    have hupd : B.updateCol i (fun k ↦ S k j) =
        A.submatrix rowPerm (colPerm ∘ fun k ↦ if k = i then Sum.inr j else Sum.inl k) := by
      rw [show B.updateCol i (fun k ↦ S k j) = (Matrix.fromCols B S).submatrix id
          (fun k ↦ if k = i then Sum.inr j else Sum.inl k) by
        ext a b; by_cases hbi : b = i <;> simp [hbi], ← hsub, Matrix.submatrix_submatrix,
        Function.comp_id]
    rw [hcramer, hupd, ← mem_range_signType_cast_iff]
    exact (Matrix.isTotallyUnimodular_iff_fintype A).mp hA ι rowPerm _
  refine ⟨hdet, by rw [Matrix.isUnit_iff_isUnit_det, hBℝ_det]; exact isUnit_one,
    hinv_mul, hentries, fun r j ↦ ?_⟩
  cases r with
  | inl i =>
    rw [blockNullSpace_apply_inl, hinv_mul, Matrix.map_apply]
    have hi := hentries i j; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h | h <;> simp [h]
  | inr k => rw [blockNullSpace_apply_inr]; split_ifs <;> simp

/-- Specialization of `lowerUnitriangular_basis_blockNullSpace_mem_of_tu` to `A : Matrix
(Fin r) (Fin c) ℤ` with `rowPerm : Fin r ≃ Fin r` and `colPerm : Fin r ⊕ Fin (c - r) ≃ Fin c`
(`dipa_algorithm_revised_final.tex:596-599`). -/
theorem tu_lowerUnitriangular_blockNullSpace_mem {r c : ℕ}
    {A : Matrix (Fin r) (Fin c) ℤ} (hA : A.IsTotallyUnimodular)
    (rowPerm : Fin r ≃ Fin r) (colPerm : Fin r ⊕ Fin (c - r) ≃ Fin c)
    {B : Matrix (Fin r) (Fin r) ℤ} {S : Matrix (Fin r) (Fin (c - r)) ℤ}
    (hsub : A.submatrix rowPerm colPerm = Matrix.fromCols B S) (hB : B.IsLowerUnitriangular) :
    B.det = 1 ∧ IsUnit (B.map (Int.cast : ℤ → ℝ)) ∧
      ((B.map (Int.cast : ℤ → ℝ))⁻¹ * (S.map (Int.cast : ℤ → ℝ)) =
        (B.adjugate * S).map (Int.cast : ℤ → ℝ)) ∧
      (∀ i : Fin r, ∀ j : Fin (c - r),
        blockNullSpace (B.map (Int.cast : ℤ → ℝ)) (S.map (Int.cast : ℤ → ℝ))
          (Sum.inl i) j ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ x : Fin r ⊕ Fin (c - r), ∀ j : Fin (c - r),
        blockNullSpace (B.map (Int.cast : ℤ → ℝ)) (S.map (Int.cast : ℤ → ℝ)) x j ∈
          ({-1, 0, 1} : Set ℝ)) := by
  obtain ⟨h1, h2, h3, _, h5⟩ :=
    lowerUnitriangular_basis_blockNullSpace_mem_of_tu hA rowPerm colPerm hsub hB
  exact ⟨h1, h2, h3, fun i j ↦ h5 (Sum.inl i) j, h5⟩

/-- Application to `dsConstraintMatrixInt G`: any lower-unitriangular basis extracted from
`dsConstraintMatrixInt G` yields a sparse `{-1, 0, 1}` null-space matrix `Z`. -/
theorem dsConstraintMatrix_lowerUnitriangular_blockNullSpace_mem [DecidableEq V]
    (G : SimpleGraph V) {r : ℕ} {s : Type*} [DecidableEq s]
    (rowSel : Fin r → V ⊕ V) (colPerm : Fin r ⊕ s → G.Dart)
    {B : Matrix (Fin r) (Fin r) ℤ} {S : Matrix (Fin r) s ℤ}
    (hsub : (dsConstraintMatrixInt G).submatrix rowSel colPerm = Matrix.fromCols B S)
    (hB : B.IsLowerUnitriangular) :
    IsUnit (B.map (Int.cast : ℤ → ℝ)) ∧
      ∀ x : Fin r ⊕ s, ∀ j : s,
        blockNullSpace (B.map (Int.cast : ℤ → ℝ)) (S.map (Int.cast : ℤ → ℝ)) x j ∈
          ({-1, 0, 1} : Set ℝ) := by
  obtain ⟨_, h2, _, _, h5⟩ := lowerUnitriangular_basis_blockNullSpace_mem_of_tu
    (dsConstraintMatrixInt_isTotallyUnimodular G) rowSel colPerm hsub hB
  exact ⟨h2, h5⟩

end DoublyStochasticAndTU

end Papers.arxiv_1503_01815
