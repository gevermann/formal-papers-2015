module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Glynn, "A Basis for Slicing Birkhoff
   Polytopes", arXiv:1509.07597 (v1), https://arxiv.org/abs/1509.07597. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Analysis.PolyhedralBanach.Skeleton
public import Mathlib.Analysis.Convex.Birkhoff
public import Papers.arxiv_1509_07597.GlynnCycle
public import Papers.arxiv_1509_07597.Slicing

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.Exposed

/-!
# Birkhoff Polytope Edges, Theorem 4, and Failure of 1-General Position

Formalization of the Birkhoff polytope $\mathcal{B}_n$ in matrix and flattened coordinate spaces,
its $0$-integrality, the Brualdi–Gibson cycle characterization of its edges, Theorem 4
(`thm:vector`), and the characterization of $1$-general position for $\mathcal{B}_n$ (`n ≤ 2`) from
Trevor Glynn's *A Basis for Slicing Birkhoff Polytopes* (`arXiv:1509.07597v1`), proved under
standard Lean axioms:

- `basis.tex` (lines 78–79): row-major matrix flattening
  equivalences `flattenMatrixCLE` and `flattenMatrixIntEquiv` compatible with
  `LatticePolytope.intCast`, `matrixDot`, and `projPrefix`.
- `introduction.tex` (lines 154–160): canonical coordinate Birkhoff
  polytope `birkhoffPolytope n`, extreme points, polytope/lattice-polytope structure, and
  `birkhoffPolytope_isKIntegral_zero`.
- `introduction.tex` (lines 170–182) and `theorem.tex`
  (lines 82–85): Brualdi–Gibson edge characterizations `isEdge_doublyStochastic_segment_iff`,
  `isEdge_doublyStochastic_iff`, `isEdge_birkhoffPolytope_iff`, and correspondence with
  `IsBirkhoffCycleMatrix` / `BirkhoffCycle`.
- `definitions.tex` (lines 24–27) and `theorem.tex` (lines 81–86):
  Theorem 4 (`matrixDot_glynnMatrix_ne_zero_of_isEdge_doublyStochastic` and
  `dot_glynnMatrix_ne_zero_of_isEdge_birkhoffPolytope`).
- `introduction.tex` (lines 162–186): $1$-general position of
  `birkhoffPolytope n` holds if and only if `n ≤ 2` (`birkhoffPolytope_isKGeneralPosition_one_iff`).
-/

public section

open Set Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_1509_07597

/-! ### 1. Row-major matrix flattening -/

section Flattening

/-- Continuous linear equivalence flattening an `n × n` real matrix into `Fin (n * n) → ℝ` in
row-major order via `finProdFinEquiv`. -/
def flattenMatrixCLE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin (n * n) → ℝ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i j := v (finProdFinEquiv (i, j))
  left_inv A := by ext i j; simp
  right_inv v := by
    ext k
    exact congrArg v (by simpa only [Prod.mk.eta] using finProdFinEquiv.apply_symm_apply k)
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply_apply _ _
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (finProdFinEquiv (i, j))

/-- Definitional unfolding of `flattenMatrixCLE`. -/
theorem flattenMatrixCLE_def (n : ℕ) :
    (flattenMatrixCLE n : Matrix (Fin n) (Fin n) ℝ → (Fin (n * n) → ℝ)) =
      fun A k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Coordinate evaluation of `flattenMatrixCLE`. -/
@[simp, grind =] theorem flattenMatrixCLE_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (n * n)) :
    flattenMatrixCLE n A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Evaluation of `flattenMatrixCLE` at a row-column index `finProdFinEquiv (i, j)`. -/
theorem flattenMatrixCLE_finProdFinEquiv (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    flattenMatrixCLE n A (finProdFinEquiv (i, j)) = A i j := by simp

/-- Entry evaluation of `(flattenMatrixCLE n).symm`. -/
@[simp, grind =] theorem flattenMatrixCLE_symm_apply (n : ℕ) (v : Fin (n * n) → ℝ)
    (i j : Fin n) :
    (flattenMatrixCLE n).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Integer linear equivalence flattening an `n × n` integer matrix into `Fin (n * n) → ℤ` in
row-major order via `finProdFinEquiv`. -/
def flattenMatrixIntEquiv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ ≃ₗ[ℤ] (Fin (n * n) → ℤ) where
  toFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i j := v (finProdFinEquiv (i, j))
  left_inv M := by ext i j; simp
  right_inv v := by
    ext k
    exact congrArg v (by simpa only [Prod.mk.eta] using finProdFinEquiv.apply_symm_apply k)

/-- Definitional unfolding of `flattenMatrixIntEquiv`. -/
theorem flattenMatrixIntEquiv_def (n : ℕ) :
    (flattenMatrixIntEquiv n : Matrix (Fin n) (Fin n) ℤ → (Fin (n * n) → ℤ)) =
      fun M k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Coordinate evaluation of `flattenMatrixIntEquiv`. -/
@[simp, grind =] theorem flattenMatrixIntEquiv_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin (n * n)) :
    flattenMatrixIntEquiv n M k = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Evaluation of `flattenMatrixIntEquiv` at `finProdFinEquiv (i, j)`. -/
theorem flattenMatrixIntEquiv_finProdFinEquiv (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    flattenMatrixIntEquiv n M (finProdFinEquiv (i, j)) = M i j := by simp

/-- Entry evaluation of `(flattenMatrixIntEquiv n).symm`. -/
@[simp, grind =] theorem flattenMatrixIntEquiv_symm_apply (n : ℕ) (v : Fin (n * n) → ℤ)
    (i j : Fin n) :
    (flattenMatrixIntEquiv n).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Compatibility between `flattenMatrixIntEquiv`, `LatticePolytope.intCast`, and
`flattenMatrixCLE`. -/
theorem intCast_flattenMatrixIntEquiv (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    LatticePolytope.intCast (flattenMatrixIntEquiv n M) = flattenMatrixCLE n (M.map Int.cast) := by
  ext k; simp [LatticePolytope.intCast_apply]

/-- Row-major flattening preserves the Frobenius inner product `matrixDot`. -/
theorem sum_mul_flattenMatrixCLE (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ k : Fin (n * n), flattenMatrixCLE n A k * flattenMatrixCLE n B k) = matrixDot A B := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [flattenMatrixCLE_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type, matrixDot_def]

/-- Integer row-major flattening preserves `matrixDotInt`. -/
theorem sum_mul_flattenMatrixIntEquiv (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    (∑ k : Fin (n * n), flattenMatrixIntEquiv n A k * flattenMatrixIntEquiv n B k) =
      matrixDotInt A B := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [flattenMatrixIntEquiv_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type,
    matrixDotInt_def]

/-- First coordinate of `flattenMatrixCLE n A` when `0 < n`. -/
theorem flattenMatrixCLE_zero {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    flattenMatrixCLE n A ⟨0, Nat.mul_pos hn hn⟩ = A ⟨0, hn⟩ ⟨0, hn⟩ := by
  have h0 : finProdFinEquiv (⟨0, hn⟩, ⟨0, hn⟩) = (⟨0, Nat.mul_pos hn hn⟩ : Fin (n * n)) := by
    ext; simp
  rw [← h0, flattenMatrixCLE_finProdFinEquiv]

/-- The $1$-coordinate prefix projection of `flattenMatrixCLE n A` extracts entry `(0, 0)`. -/
theorem projPrefix_one_flattenMatrixCLE {n : ℕ} (hn : 0 < n) (hD : 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    projPrefix hD (flattenMatrixCLE n A) 0 = A ⟨0, hn⟩ ⟨0, hn⟩ := by
  rw [projPrefix_apply, show Fin.castLE hD 0 = ⟨0, Nat.mul_pos hn hn⟩ from rfl,
    flattenMatrixCLE_zero hn]

end Flattening

/-! ### 2. Canonical Birkhoff polytope carrier and 0-integrality -/

section BirkhoffPolytope

/-- The $n$-th Birkhoff polytope $\mathcal{B}_n \subseteq \mathbb{R}^{n^2}$, defined as the
row-major flattened image of `doublyStochastic ℝ (Fin n)`. -/
def birkhoffPolytope (n : ℕ) : Set (Fin (n * n) → ℝ) :=
  flattenMatrixCLE n '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `birkhoffPolytope`. -/
theorem birkhoffPolytope_def (n : ℕ) :
    birkhoffPolytope n =
      flattenMatrixCLE n '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Membership in `birkhoffPolytope n` via `(flattenMatrixCLE n).symm`. -/
@[simp, grind =] theorem mem_birkhoffPolytope_iff {n : ℕ} {x : Fin (n * n) → ℝ} :
    x ∈ birkhoffPolytope n ↔ (flattenMatrixCLE n).symm x ∈ doublyStochastic ℝ (Fin n) := by
  rw [birkhoffPolytope_def]
  exact ⟨fun ⟨M, hM, hMx⟩ ↦ by simpa [← hMx] using hM,
    fun hx ↦ ⟨(flattenMatrixCLE n).symm x, hx, (flattenMatrixCLE n).apply_symm_apply x⟩⟩

/-- Existential membership characterization for `birkhoffPolytope n`. -/
theorem mem_birkhoffPolytope_iff_exists {n : ℕ} {x : Fin (n * n) → ℝ} :
    x ∈ birkhoffPolytope n ↔
      ∃ M ∈ doublyStochastic ℝ (Fin n), flattenMatrixCLE n M = x := by
  rw [birkhoffPolytope_def]; rfl

/-- Every Birkhoff polytope `birkhoffPolytope n` is nonempty. -/
theorem birkhoffPolytope_nonempty (n : ℕ) : (birkhoffPolytope n).Nonempty :=
  ⟨flattenMatrixCLE n ((1 : Equiv.Perm (Fin n)).permMatrix ℝ), by simp⟩

/-- The set of $n \times n$ doubly stochastic matrices is a convex polytope. -/
theorem doublyStochastic_isPolytope (n : ℕ) :
    Convex.IsPolytope (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  classical
  refine ⟨Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, doublyStochastic_eq_convexHull_permMatrix]
  rfl

/-- The extreme points of `birkhoffPolytope n` are the flattened permutation matrices. -/
theorem extremePoints_birkhoffPolytope (n : ℕ) :
    (birkhoffPolytope n).extremePoints ℝ =
      flattenMatrixCLE n '' {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} := by
  rw [birkhoffPolytope_def, show (flattenMatrixCLE n : Matrix (Fin n) (Fin n) ℝ → _) =
    (flattenMatrixCLE n).toLinearEquiv.toAffineEquiv from rfl,
    ← LatticePolytope.affineEquiv_image_extremePoints, extremePoints_doublyStochastic]

/-- `birkhoffPolytope n` is the convex hull of the flattened permutation matrices. -/
theorem birkhoffPolytope_eq_convexHull (n : ℕ) :
    birkhoffPolytope n =
      convexHull ℝ (flattenMatrixCLE n '' {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)}) := by
  rw [birkhoffPolytope_def, doublyStochastic_eq_convexHull_permMatrix,
    show (flattenMatrixCLE n : Matrix (Fin n) (Fin n) ℝ → _) =
      (flattenMatrixCLE n).toLinearMap.toAffineMap from rfl, AffineMap.image_convexHull]

/-- `birkhoffPolytope n` is a convex polytope in `Fin (n * n) → ℝ`. -/
theorem birkhoffPolytope_isPolytope (n : ℕ) : Convex.IsPolytope (birkhoffPolytope n) :=
  (doublyStochastic_isPolytope n).image_affineEquiv
    (flattenMatrixCLE n).toLinearEquiv.toAffineEquiv

private lemma permMatrix_intCast_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℤ).map Int.cast = σ.permMatrix ℝ := by
  ext i j; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- `birkhoffPolytope n` is a lattice polytope in `Fin (n * n) → ℝ`. -/
theorem birkhoffPolytope_isLatticePolytope (n : ℕ) :
    LatticePolytope.IsLatticePolytope (birkhoffPolytope n) := by
  classical
  let S : Finset (Fin (n * n) → ℤ) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ flattenMatrixIntEquiv n (σ.permMatrix ℤ))
  refine LatticePolytope.isLatticePolytope_iff.mpr ⟨S, ?_⟩
  rw [birkhoffPolytope_eq_convexHull]; congr 1
  ext x; constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨flattenMatrixIntEquiv n (σ.permMatrix ℤ),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ σ)),
      by rw [intCast_flattenMatrixIntEquiv, permMatrix_intCast_eq]⟩
  · rintro ⟨_, hmem, rfl⟩
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
    exact ⟨σ.permMatrix ℝ, ⟨σ, rfl⟩,
      by rw [intCast_flattenMatrixIntEquiv, permMatrix_intCast_eq]⟩

/-- Every Birkhoff polytope `birkhoffPolytope n` is $0$-integral. -/
theorem birkhoffPolytope_isKIntegral_zero (n : ℕ) : IsKIntegral 0 (birkhoffPolytope n) :=
  (isKIntegral_zero_iff_isLatticePolytope (birkhoffPolytope_isPolytope n)).mpr
    (birkhoffPolytope_isLatticePolytope n)

end BirkhoffPolytope

/-! ### 3. Brualdi–Gibson cycle characterization of Birkhoff polytope edges -/

section BrualdiGibson

private lemma permMatrix_real_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_real_injective {n : ℕ} :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ) := by
  intro σ τ h
  dsimp only at h
  refine Equiv.ext fun i ↦ ?_
  have hi := congr_fun (congr_fun h i) (σ i)
  rw [permMatrix_real_apply, permMatrix_real_apply, ite_eq_left rfl] at hi
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at hi
  exact one_ne_zero hi

private lemma mem_segment_of_zero_off_cycle {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hcyc : (σ⁻¹ * τ).IsCycle) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n))
    (hzero : ∀ i j : Fin n, j ≠ σ i → j ≠ τ i → M i j = 0) :
    M ∈ segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ) := by
  classical
  set π : Equiv.Perm (Fin n) := σ⁻¹ * τ
  have hτ_eq : ∀ i, τ i = σ (π i) := fun i ↦ by simp [π]
  have hrow_fix : ∀ i, π i = i → M i (σ i) = 1 := fun i hfix ↦ by
    have hστ : τ i = σ i := by rw [hτ_eq, hfix]
    have hsum := sum_row_of_mem_doublyStochastic hM i
    rw [Finset.sum_eq_single (σ i)
      (fun j _ hj ↦ hzero i j hj (hστ ▸ hj)) (by simp)] at hsum
    exact hsum
  have hrow_supp : ∀ i, π i ≠ i → M i (σ i) + M i (τ i) = 1 := fun i hne ↦ by
    have hστ : σ i ≠ τ i := fun h ↦ hne (σ.injective (by rw [← hτ_eq, ← h]))
    have hsum := sum_row_of_mem_doublyStochastic hM i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ i)),
      ← Finset.add_sum_erase (Finset.univ.erase (σ i)) _
        (Finset.mem_erase.mpr ⟨hστ.symm, Finset.mem_univ (τ i)⟩)] at hsum
    have hrest : ∑ j ∈ (Finset.univ.erase (σ i)).erase (τ i), M i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hzero i j
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
    linarith
  have hstep : ∀ i, π i ≠ i → M (π i) (τ (π i)) = M i (τ i) := fun i hne ↦ by
    have hπne : π (π i) ≠ π i := fun h ↦ hne (π.injective h)
    have hr := hrow_supp (π i) hπne
    have hcol := sum_col_of_mem_doublyStochastic hM (τ i)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (π i)⟩)] at hcol
    have hc_rest : ∑ r ∈ (Finset.univ.erase i).erase (π i), M r (τ i) = 0 :=
      Finset.sum_eq_zero fun r hr' ↦ hzero r (τ i)
        (fun h ↦ (Finset.mem_erase.mp hr').1 (σ.injective (by rw [← h, hτ_eq])).symm)
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1 (τ.injective h).symm)
    rw [hc_rest, add_zero] at hcol
    have heq : M (π i) (τ i) = M (π i) (σ (π i)) := by rw [hτ_eq i]
    linarith
  obtain ⟨x₀, hx₀, -⟩ := id hcyc
  have hpow : ∀ k : ℕ, M ((π ^ k) x₀) (τ ((π ^ k) x₀)) = M x₀ (τ x₀) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk_ne : π ((π ^ k) x₀) ≠ (π ^ k) x₀ := fun h ↦ hx₀ ((π ^ k).injective (by
        have h1 : (π ^ (k + 1)) x₀ = (π ^ k) x₀ := by rwa [pow_succ', Equiv.Perm.mul_apply]
        rwa [pow_succ, Equiv.Perm.mul_apply] at h1))
      rw [pow_succ', Equiv.Perm.mul_apply, hstep _ hk_ne, ih]
  let t : ℝ := M x₀ (τ x₀)
  refine ⟨1 - t, t, sub_nonneg.mpr (le_one_of_mem_doublyStochastic hM),
    nonneg_of_mem_doublyStochastic hM, sub_add_cancel 1 t, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_real_apply]
  by_cases hπi : π i = i
  · have hστ : τ i = σ i := by rw [hτ_eq, hπi]
    by_cases hj : σ i = j
    · subst hj; rw [hστ, ite_eq_left rfl, hrow_fix i hπi]; ring
    · have hne : j ≠ σ i := Ne.symm hj
      rw [hστ, ite_eq_right hj, hzero i j hne (hστ ▸ hne)]; ring
  · have hcycOn : π.IsCycleOn π.support :=
      (by ext; simp : (π.support : Set (Fin n)) = {x | π x ≠ x}) ▸ hcyc.isCycleOn
    obtain ⟨k, _, rfl⟩ := hcycOn.exists_pow_eq (Equiv.Perm.mem_support.mpr hx₀)
      (Equiv.Perm.mem_support.mpr hπi)
    have hMt : M ((π ^ k) x₀) (τ ((π ^ k) x₀)) = t := hpow k
    have hMs : M ((π ^ k) x₀) (σ ((π ^ k) x₀)) = 1 - t := by linarith [hrow_supp _ hπi]
    have hστ : σ ((π ^ k) x₀) ≠ τ ((π ^ k) x₀) := fun h ↦
      hπi (σ.injective (by rw [← hτ_eq, ← h]))
    by_cases hjσ : σ ((π ^ k) x₀) = j
    · subst hjσ
      rw [ite_eq_left rfl, ite_eq_right hστ.symm, hMs]; ring
    · by_cases hjτ : τ ((π ^ k) x₀) = j
      · subst hjτ
        rw [ite_eq_right hjσ, ite_eq_left rfl, hMt]; ring
      · rw [ite_eq_right hjσ, ite_eq_right hjτ,
          hzero _ j (Ne.symm hjσ) (Ne.symm hjτ)]; ring

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin m, f i x) := by
  classical
  refine Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ ?_
  simp only [Finset.sum_insert hi]
  exact Continuous.add (hf i) ih

private lemma isFace_doublyStochastic_segment_of_isCycle {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hcyc : (σ⁻¹ * τ).IsCycle) :
    Convex.IsFace (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      (segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ)) := by
  classical
  rw [Convex.isFace_iff]
  intro _
  let ℓ : StrongDual ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    { toLinearMap :=
        { toFun := fun M ↦ - ∑ i : Fin n, ∑ j : Fin n, if j ≠ σ i ∧ j ≠ τ i then M i j else 0
          map_add' := fun A B ↦ by
            simp only [Matrix.add_apply, ← neg_add_rev, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
          map_smul' := fun r A ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg,
              Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring }
      cont := continuous_neg.comp (continuous_sum_fin _ fun i ↦
        continuous_sum_fin _ fun j ↦ by
          split_ifs; exacts [continuous_apply_apply i j, continuous_const]) }
  have hℓ_apply : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ℓ M = - ∑ i : Fin n, ∑ j : Fin n, if j ≠ σ i ∧ j ≠ τ i then M i j else 0 := fun _ ↦ rfl
  have hℓ_perm_σ : ℓ (σ.permMatrix ℝ) = 0 := by
    rw [hℓ_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · rw [permMatrix_real_apply, ite_eq_right h.1.symm]
    · rfl
  have hℓ_perm_τ : ℓ (τ.permMatrix ℝ) = 0 := by
    rw [hℓ_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · rw [permMatrix_real_apply, ite_eq_right h.2.symm]
    · rfl
  have hℓ_nonpos : ∀ N ∈ doublyStochastic ℝ (Fin n), ℓ N ≤ 0 := fun N hN ↦ by
    rw [hℓ_apply, Right.neg_nonpos_iff]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs; exacts [nonneg_of_mem_doublyStochastic hN, le_rfl]
  refine ⟨ℓ, Subset.antisymm ?_ ?_⟩
  · rintro M ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨convex_doublyStochastic permMatrix_mem_doublyStochastic
      permMatrix_mem_doublyStochastic ha hb hab, fun N hN ↦ ?_⟩
    rw [map_add, map_smul, map_smul, hℓ_perm_σ, hℓ_perm_τ, smul_zero, smul_zero, add_zero]
    exact hℓ_nonpos N hN
  · rintro M ⟨hM, hmax⟩
    have hℓM_ge : 0 ≤ ℓ M := hℓ_perm_σ ▸ hmax (σ.permMatrix ℝ) permMatrix_mem_doublyStochastic
    have hℓM_zero : ∑ i : Fin n, ∑ j : Fin n, (if j ≠ σ i ∧ j ≠ τ i then M i j else 0) = 0 := by
      have hle := hℓ_nonpos M hM
      rw [hℓ_apply] at hℓM_ge hle; linarith
    have hzero : ∀ i j : Fin n, j ≠ σ i → j ≠ τ i → M i j = 0 := by
      intro i₀ j₀ hjσ hjτ
      have hrow0 : (∑ j : Fin n, if j ≠ σ i₀ ∧ j ≠ τ i₀ then M i₀ j else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs; exacts [nonneg_of_mem_doublyStochastic hM, le_rfl]).mp
          hℓM_zero i₀ (Finset.mem_univ i₀)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        split_ifs; exacts [nonneg_of_mem_doublyStochastic hM, le_rfl]).mp
        hrow0 j₀ (Finset.mem_univ j₀)
      simpa [hjσ, hjτ] using hij0
    exact mem_segment_of_zero_off_cycle hcyc hM hzero

/-- **Brualdi–Gibson segment characterization**: the closed segment between two permutation
matrices `σ.permMatrix ℝ` and `τ.permMatrix ℝ` is an edge of `doublyStochastic ℝ (Fin n)` if and
only if `σ⁻¹ * τ` is a single cycle. -/
theorem isEdge_doublyStochastic_segment_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    Convex.IsEdge (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      (segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ)) ↔ (σ⁻¹ * τ).IsCycle := by
  classical
  rw [Convex.isEdge_segment_iff]
  constructor
  · rintro ⟨hne_mat, hface⟩
    set π : Equiv.Perm (Fin n) := σ⁻¹ * τ
    have hστ : σ ≠ τ := fun h ↦ hne_mat (congrArg (·.permMatrix ℝ) h)
    have hπ1 : π ≠ 1 := fun h ↦ hστ (inv_mul_eq_one.mp h)
    have ⟨x₀, hx₀⟩ : ∃ x : Fin n, π x ≠ x := by
      by_contra hall; push Not at hall; exact hπ1 (Equiv.ext hall)
    let c : Equiv.Perm (Fin n) := π.cycleOf x₀
    have hc : c.IsCycle := π.isCycle_cycleOf hx₀
    let α : Equiv.Perm (Fin n) := σ * c
    let β : Equiv.Perm (Fin n) := σ * (c⁻¹ * π)
    have hsum : α.permMatrix ℝ + β.permMatrix ℝ = σ.permMatrix ℝ + τ.permMatrix ℝ := by
      ext i j
      simp only [Matrix.add_apply, permMatrix_real_apply]
      by_cases hs : π.SameCycle x₀ i
      · have hci : c i = π i := hs.cycleOf_apply
        have hαi : α i = τ i := by simp [α, hci, π]
        have hβi : β i = σ i := by
          change σ (c⁻¹ (π i)) = σ i; rw [← hci]; simp
        rw [hαi, hβi, add_comm]
      · have hci : c i = i := Equiv.Perm.cycleOf_apply_of_not_sameCycle hs
        have hαi : α i = σ i := by simp [α, hci]
        have hns_pi : ¬ π.SameCycle x₀ (π i) := fun h ↦ hs (h.trans ⟨-1, by simp⟩)
        have hcpi : c (π i) = π i := Equiv.Perm.cycleOf_apply_of_not_sameCycle hns_pi
        have hβi : β i = τ i := by
          change σ (c⁻¹ (π i)) = τ i
          rw [Equiv.Perm.inv_eq_iff_eq.mpr hcpi.symm]; simp [π]
        rw [hαi, hβi]
    have hmid : (1 - (1 / 2 : ℝ)) • α.permMatrix ℝ + (1 / 2 : ℝ) • β.permMatrix ℝ ∈
        segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ) := by
      have heq : (1 - (1 / 2 : ℝ)) • α.permMatrix ℝ + (1 / 2 : ℝ) • β.permMatrix ℝ =
          (1 - (1 / 2 : ℝ)) • σ.permMatrix ℝ + (1 / 2 : ℝ) • τ.permMatrix ℝ := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hij := congr_fun (congr_fun hsum i) j
        simp only [Matrix.add_apply] at hij
        linarith
      rw [heq]
      exact ⟨1 - 1 / 2, 1 / 2, by norm_num, by norm_num, by ring, rfl⟩
    have hα_mem : α.permMatrix ℝ ∈ segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ) :=
      hface.mem_left_of_open_combo permMatrix_mem_doublyStochastic permMatrix_mem_doublyStochastic
        ⟨by norm_num, by norm_num⟩ hmid
    obtain ⟨a, b, _, _, hab, hcomb⟩ := hα_mem
    have hστ_x₀ : σ x₀ ≠ τ x₀ := fun h ↦ hx₀ (σ.injective (by
      change σ ((σ⁻¹ * τ) x₀) = σ x₀; simp [h]))
    have hα_x₀ : α x₀ = τ x₀ := by simp [α, c, Equiv.Perm.cycleOf_apply_self, π]
    have hb1 : b = 1 := by
      have hx := congr_fun (congr_fun hcomb x₀) (τ x₀)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_real_apply,
        ite_eq_right hστ_x₀, hα_x₀, ↓reduceIte] at hx
      linarith
    have ha0 : a = 0 := by linarith
    have hα_eq_τ : α = τ := permMatrix_real_injective (by
      dsimp only; rw [← hcomb, ha0, hb1, zero_smul, one_smul, zero_add])
    have hπ_eq_c : π = c := Equiv.ext fun y ↦ by
      have hy : σ (c y) = τ y := congrArg (· y) hα_eq_τ
      exact σ.injective (by change σ ((σ⁻¹ * τ) y) = σ (c y); simp [hy])
    exact hπ_eq_c ▸ hc
  · intro hcyc
    refine ⟨fun h ↦ hcyc.ne_one ?_, isFace_doublyStochastic_segment_of_isCycle hcyc⟩
    rw [permMatrix_real_injective h, inv_mul_cancel]

/-- Face equivalence between `doublyStochastic ℝ (Fin n)` and `birkhoffPolytope n` under
`flattenMatrixCLE n`. -/
theorem isFace_birkhoffPolytope_image_iff {n : ℕ} {F : Set (Matrix (Fin n) (Fin n) ℝ)} :
    Convex.IsFace (birkhoffPolytope n) (flattenMatrixCLE n '' F) ↔
      Convex.IsFace (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) F := by
  let Φ := (flattenMatrixCLE n).toContinuousAffineEquiv
  rw [birkhoffPolytope_def, Convex.isFace_iff, Convex.isFace_iff]
  have hΦ : (flattenMatrixCLE n : Matrix (Fin n) (Fin n) ℝ → _) = Φ := rfl
  rw [hΦ]
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_continuousAffineEquiv Φ⟩
  have hb := h.image_continuousAffineEquiv Φ.symm
  rwa [← Set.image_comp, ← Set.image_comp,
    show (Φ.symm ∘ Φ : Matrix (Fin n) (Fin n) ℝ → _) = id from funext Φ.symm_apply_apply,
    Set.image_id, Set.image_id] at hb

/-- Edge equivalence between `doublyStochastic ℝ (Fin n)` and `birkhoffPolytope n` under
`flattenMatrixCLE n`. -/
theorem isEdge_birkhoffPolytope_image_iff {n : ℕ} {F : Set (Matrix (Fin n) (Fin n) ℝ)} :
    Convex.IsEdge (birkhoffPolytope n) (flattenMatrixCLE n '' F) ↔
      Convex.IsEdge (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) F := by
  rw [Convex.isEdge_iff, Convex.isEdge_iff, Convex.isKFace_iff, Convex.isKFace_iff,
    isFace_birkhoffPolytope_image_iff, Set.image_nonempty,
    show (flattenMatrixCLE n : Matrix (Fin n) (Fin n) ℝ → _) =
      (flattenMatrixCLE n).toLinearEquiv.toAffineEquiv from rfl,
    Convex.affineDim_image_affineEquiv]

/-- Segment edge characterization on `birkhoffPolytope n`. -/
theorem isEdge_birkhoffPolytope_segment_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    Convex.IsEdge (birkhoffPolytope n)
      (segment ℝ (flattenMatrixCLE n (σ.permMatrix ℝ))
        (flattenMatrixCLE n (τ.permMatrix ℝ))) ↔ (σ⁻¹ * τ).IsCycle := by
  have himg : segment ℝ (flattenMatrixCLE n (σ.permMatrix ℝ))
      (flattenMatrixCLE n (τ.permMatrix ℝ)) =
      flattenMatrixCLE n '' segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ) := by
    simpa using (image_segment ℝ (flattenMatrixCLE n).toLinearMap.toAffineMap
      (σ.permMatrix ℝ) (τ.permMatrix ℝ)).symm
  rw [himg, isEdge_birkhoffPolytope_image_iff, isEdge_doublyStochastic_segment_iff]

/-- **Brualdi–Gibson edge characterization for `birkhoffPolytope n`**: a subset `e` of
`Fin (n * n) → ℝ` is an edge of `birkhoffPolytope n` if and only if it is the segment between two
flattened permutation matrices whose ratio `σ⁻¹ * τ` is a cycle. -/
theorem isEdge_birkhoffPolytope_iff {n : ℕ} {e : Set (Fin (n * n) → ℝ)} :
    Convex.IsEdge (birkhoffPolytope n) e ↔
      ∃ σ τ : Equiv.Perm (Fin n), (σ⁻¹ * τ).IsCycle ∧
        e = segment ℝ (flattenMatrixCLE n (σ.permMatrix ℝ))
          (flattenMatrixCLE n (τ.permMatrix ℝ)) := by
  constructor
  · intro he
    obtain ⟨u, v, _, hu, hv, rfl, -⟩ :=
      Convex.IsEdge.extremePoints_eq_pair (birkhoffPolytope_isPolytope n) he
    rw [extremePoints_birkhoffPolytope] at hu hv
    obtain ⟨_, ⟨σ, rfl⟩, rfl⟩ := hu
    obtain ⟨_, ⟨τ, rfl⟩, rfl⟩ := hv
    exact ⟨σ, τ, isEdge_birkhoffPolytope_segment_iff.mp he, rfl⟩
  · rintro ⟨σ, τ, hcyc, rfl⟩
    exact isEdge_birkhoffPolytope_segment_iff.mpr hcyc

/-- **Brualdi–Gibson edge characterization for `doublyStochastic ℝ (Fin n)`**: a subset `e` of
`Matrix (Fin n) (Fin n) ℝ` is an edge of `doublyStochastic ℝ (Fin n)` if and only if it is the
segment between two permutation matrices whose ratio `σ⁻¹ * τ` is a cycle. -/
theorem isEdge_doublyStochastic_iff {n : ℕ} {e : Set (Matrix (Fin n) (Fin n) ℝ)} :
    Convex.IsEdge (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) e ↔
      ∃ σ τ : Equiv.Perm (Fin n), (σ⁻¹ * τ).IsCycle ∧
        e = segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ) := by
  rw [← isEdge_birkhoffPolytope_image_iff, isEdge_birkhoffPolytope_iff]
  refine exists_congr fun σ ↦ exists_congr fun τ ↦ and_congr_right fun _ ↦ ?_
  have himg : segment ℝ (flattenMatrixCLE n (σ.permMatrix ℝ))
      (flattenMatrixCLE n (τ.permMatrix ℝ)) =
      flattenMatrixCLE n '' segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ) := by
    simpa using (image_segment ℝ (flattenMatrixCLE n).toLinearMap.toAffineMap
      (σ.permMatrix ℝ) (τ.permMatrix ℝ)).symm
  rw [himg, (flattenMatrixCLE n).injective.image_injective.eq_iff]

/-- Matrices in $\mathcal{M}_n$ (`IsBirkhoffCycleMatrix n`) are precisely the integer endpoint
differences of edges of `doublyStochastic ℝ (Fin n)`. -/
theorem isBirkhoffCycleMatrix_iff_exists_isEdge_doublyStochastic {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} :
    IsBirkhoffCycleMatrix n M ↔
      ∃ σ τ : Equiv.Perm (Fin n),
        Convex.IsEdge (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
          (segment ℝ (σ.permMatrix ℝ) (τ.permMatrix ℝ)) ∧
        M = τ.permMatrix ℤ - σ.permMatrix ℤ := by
  simp only [isBirkhoffCycleMatrix_iff, isEdge_doublyStochastic_segment_iff]

/-- Every edge `e` of `doublyStochastic ℝ (Fin n)` has direction `vectorSpan ℝ e` spanned by a
`BirkhoffCycle n` matrix. -/
theorem exists_birkhoffCycle_span_of_isEdge_doublyStochastic {n : ℕ}
    {e : Set (Matrix (Fin n) (Fin n) ℝ)}
    (he : Convex.IsEdge (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) e) :
    ∃ c : BirkhoffCycle n, vectorSpan ℝ e = Submodule.span ℝ {c.mat.map Int.cast} := by
  obtain ⟨σ, τ, hcyc, rfl⟩ := isEdge_doublyStochastic_iff.mp he
  refine ⟨BirkhoffCycle.ofPerms hcyc, ?_⟩
  rw [vectorSpan_segment, vsub_eq_sub]
  congr 1; ext M; simp only [Set.mem_singleton_iff]
  rw [show (BirkhoffCycle.ofPerms hcyc).mat.map Int.cast = τ.permMatrix ℝ - σ.permMatrix ℝ by
    ext i j; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]]

/-- Every edge `e` of `birkhoffPolytope n` has direction `vectorSpan ℝ e` spanned by the flattened
integer vector of a `BirkhoffCycle n`. -/
theorem exists_birkhoffCycle_span_of_isEdge_birkhoffPolytope {n : ℕ}
    {e : Set (Fin (n * n) → ℝ)} (he : Convex.IsEdge (birkhoffPolytope n) e) :
    ∃ c : BirkhoffCycle n,
      vectorSpan ℝ e =
        Submodule.span ℝ {LatticePolytope.intCast (flattenMatrixIntEquiv n c.mat)} := by
  obtain ⟨σ, τ, hcyc, rfl⟩ := isEdge_birkhoffPolytope_iff.mp he
  refine ⟨BirkhoffCycle.ofPerms hcyc, ?_⟩
  rw [vectorSpan_segment, vsub_eq_sub, intCast_flattenMatrixIntEquiv]
  congr 1; ext v; simp only [Set.mem_singleton_iff]
  rw [show (BirkhoffCycle.ofPerms hcyc).mat.map Int.cast = τ.permMatrix ℝ - σ.permMatrix ℝ by
    ext i j; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply], map_sub]

/-- Non-vacuity: for every `n ≥ 2`, `birkhoffPolytope n` admits at least one edge. -/
theorem exists_isEdge_birkhoffPolytope_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ e : Set (Fin (n * n) → ℝ), Convex.IsEdge (birkhoffPolytope n) e := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁] at h
  refine ⟨segment ℝ (flattenMatrixCLE n ((1 : Equiv.Perm (Fin n)).permMatrix ℝ))
    (flattenMatrixCLE n ((Equiv.swap i₀ i₁).permMatrix ℝ)),
    isEdge_birkhoffPolytope_segment_iff.mpr ?_⟩
  simpa using Equiv.Perm.isCycle_swap hne

/-- For `n ≤ 1`, `birkhoffPolytope n` has no edges. -/
theorem not_isEdge_birkhoffPolytope_of_le_one {n : ℕ} (hn : n ≤ 1)
    {e : Set (Fin (n * n) → ℝ)} : ¬ Convex.IsEdge (birkhoffPolytope n) e := by
  intro he
  obtain ⟨σ, τ, hcyc, -⟩ := isEdge_birkhoffPolytope_iff.mp he
  have h2 : 2 ≤ n := (BirkhoffCycle.ofPerms hcyc).two_le
  omega

/-- `birkhoffPolytope n` has at least one edge if and only if `2 ≤ n`. -/
theorem exists_isEdge_birkhoffPolytope_iff {n : ℕ} :
    (∃ e : Set (Fin (n * n) → ℝ), Convex.IsEdge (birkhoffPolytope n) e) ↔ 2 ≤ n :=
  ⟨fun ⟨_, he⟩ ↦ not_lt.mp fun hlt ↦ not_isEdge_birkhoffPolytope_of_le_one (by omega) he,
    exists_isEdge_birkhoffPolytope_of_two_le⟩

end BrualdiGibson

/-! ### 4. Theorem 4: Glynn normal matrix is non-orthogonal to every Birkhoff edge -/

section Theorem4

/-- Matrix form of the main non-orthogonality theorem: for every edge `e` of
`doublyStochastic ℝ (Fin n)` and every nonzero direction vector `d ∈ vectorSpan ℝ e`, the inner
product `matrixDot (glynnMatrix n) d` is nonzero. -/
theorem matrixDot_glynnMatrix_ne_zero_of_isEdge_doublyStochastic {n : ℕ}
    {e : Set (Matrix (Fin n) (Fin n) ℝ)}
    (he : Convex.IsEdge (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) e)
    {d : Matrix (Fin n) (Fin n) ℝ} (hd : d ∈ vectorSpan ℝ e) (hd0 : d ≠ 0) :
    matrixDot (glynnMatrix n) d ≠ 0 := by
  obtain ⟨σ, τ, hcyc, rfl⟩ := isEdge_doublyStochastic_iff.mp he
  rw [vectorSpan_segment, vsub_eq_sub, Submodule.mem_span_singleton] at hd
  obtain ⟨r, rfl⟩ := hd
  have hr0 : r ≠ 0 := fun hr ↦ hd0 (by simp [hr])
  rw [matrixDot_smul_right]
  exact mul_ne_zero hr0 (matrixDot_glynnMatrix_ne_zero_of_isCycle hcyc)

/-- Segment-endpoint form of the matrix non-orthogonality theorem on
`doublyStochastic ℝ (Fin n)`. -/
theorem matrixDot_glynnMatrix_sub_ne_zero_of_isEdge_doublyStochastic {n : ℕ}
    {u v : Matrix (Fin n) (Fin n) ℝ}
    (he : Convex.IsEdge (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      (segment ℝ u v)) :
    matrixDot (glynnMatrix n) (v - u) ≠ 0 := by
  have huv : u ≠ v := (Convex.isEdge_segment_iff.mp he).1
  exact matrixDot_glynnMatrix_ne_zero_of_isEdge_doublyStochastic he
    (vsub_mem_vectorSpan ℝ (right_mem_segment ℝ u v) (left_mem_segment ℝ u v))
    (sub_ne_zero.mpr huv.symm)

/-- Coordinate form of the main non-orthogonality theorem on `birkhoffPolytope n`: for every edge
`e` of `birkhoffPolytope n` and every nonzero direction vector `d ∈ vectorSpan ℝ e`, the Euclidean
dot product of `flattenMatrixCLE n (glynnMatrix n)` with `d` is nonzero. -/
theorem dot_glynnMatrix_ne_zero_of_isEdge_birkhoffPolytope {n : ℕ}
    {e : Set (Fin (n * n) → ℝ)} (he : Convex.IsEdge (birkhoffPolytope n) e)
    {d : Fin (n * n) → ℝ} (hd : d ∈ vectorSpan ℝ e) (hd0 : d ≠ 0) :
    (∑ k : Fin (n * n), flattenMatrixCLE n (glynnMatrix n) k * d k) ≠ 0 := by
  obtain ⟨σ, τ, hcyc, rfl⟩ := isEdge_birkhoffPolytope_iff.mp he
  rw [vectorSpan_segment, vsub_eq_sub, Submodule.mem_span_singleton] at hd
  obtain ⟨r, rfl⟩ := hd
  have hr0 : r ≠ 0 := fun hr ↦ hd0 (by simp [hr])
  have hflat : r • (flattenMatrixCLE n (τ.permMatrix ℝ) - flattenMatrixCLE n (σ.permMatrix ℝ)) =
      flattenMatrixCLE n (r • (τ.permMatrix ℝ - σ.permMatrix ℝ)) := by
    rw [map_smul, map_sub]
  rw [hflat, sum_mul_flattenMatrixCLE, matrixDot_smul_right]
  exact mul_ne_zero hr0 (matrixDot_glynnMatrix_ne_zero_of_isCycle hcyc)

/-- Segment-endpoint form of the coordinate non-orthogonality theorem on `birkhoffPolytope n`. -/
theorem dot_glynnMatrix_sub_ne_zero_of_isEdge_birkhoffPolytope {n : ℕ}
    {u v : Fin (n * n) → ℝ}
    (he : Convex.IsEdge (birkhoffPolytope n) (segment ℝ u v)) :
    (∑ k : Fin (n * n), flattenMatrixCLE n (glynnMatrix n) k * (v k - u k)) ≠ 0 := by
  have huv : u ≠ v := (Convex.isEdge_segment_iff.mp he).1
  exact dot_glynnMatrix_ne_zero_of_isEdge_birkhoffPolytope he
    (vsub_mem_vectorSpan ℝ (right_mem_segment ℝ u v) (left_mem_segment ℝ u v))
    (sub_ne_zero.mpr huv.symm)

end Theorem4

/-! ### 5. Characterization of 1-general position for Birkhoff polytopes -/

section GeneralPosition

/-- For `n ≤ 2`, `birkhoffPolytope n` is in $1$-general position in standard coordinates. -/
theorem birkhoffPolytope_isKGeneralPosition_one_of_le_two {n : ℕ} (hn : n ≤ 2) :
    IsKGeneralPosition 1 (birkhoffPolytope n) := by
  classical
  rw [isKGeneralPosition_iff]
  intro F hF hFne hFdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFdim with h0 | h1
  · obtain ⟨x, hx⟩ := hFne
    rw [(Convex.affineDim_eq_zero_iff_subsingleton.mp h0).eq_singleton_of_mem hx]
    exact isAffinelyGeneralPosition_singleton x
  · have he : Convex.IsEdge (birkhoffPolytope n) F :=
      Convex.isEdge_iff.mpr (Convex.isKFace_iff.mpr ⟨hF, hFne, h1⟩)
    obtain ⟨σ, τ, hcyc, hFeq⟩ := isEdge_birkhoffPolytope_iff.mp he
    have hn2 : n = 2 := le_antisymm hn (BirkhoffCycle.ofPerms hcyc).two_le
    subst hn2
    have hD : 1 ≤ 2 * 2 := by decide
    rw [isGeneralPositionAffineSpace_span_edge_iff hD he]
    intro y hle
    rw [slicingSpace_direction hD y] at hle
    have hmem : flattenMatrixCLE 2 (τ.permMatrix ℝ) - flattenMatrixCLE 2 (σ.permMatrix ℝ) ∈
        vectorSpan ℝ F := by
      rw [hFeq]
      exact vsub_mem_vectorSpan ℝ (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    have hker := congrFun (LinearMap.mem_ker.mp (hle hmem)) 0
    rw [map_sub, Pi.sub_apply, Pi.zero_apply,
      projPrefix_one_flattenMatrixCLE (by decide : 0 < 2) hD,
      projPrefix_one_flattenMatrixCLE (by decide : 0 < 2) hD,
      permMatrix_real_apply, permMatrix_real_apply] at hker
    have hcard_le : #(σ⁻¹ * τ).support ≤ 2 := by
      simpa using Finset.card_le_univ (σ⁻¹ * τ).support
    have hsupp_univ : (σ⁻¹ * τ).support = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm hcard_le hcyc.two_le_card_support)
    have h0_mem : (0 : Fin 2) ∈ (σ⁻¹ * τ).support := by rw [hsupp_univ]; exact Finset.mem_univ 0
    have hστ0 : σ 0 ≠ τ 0 := fun h ↦ (Equiv.Perm.mem_support.mp h0_mem)
      (σ.injective (by change σ ((σ⁻¹ * τ) 0) = σ 0; simp [h]))
    have hσ0_lt := (σ 0).2
    have hτ0_lt := (τ 0).2
    have hval_ne : (σ 0).1 ≠ (τ 0).1 := fun h ↦ hστ0 (Fin.ext h)
    by_cases hσz : σ 0 = 0
    · have hτz : τ 0 ≠ 0 := fun h ↦ hστ0 (hσz.trans h.symm)
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, ite_eq_right hτz, ite_eq_left hσz] at hker
      norm_num at hker
    · have hτz : τ 0 = 0 := Fin.ext (by
        have : (σ 0).1 ≠ 0 := fun h ↦ hσz (Fin.ext h)
        omega)
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, ite_eq_left hτz, ite_eq_right hσz] at hker
      norm_num at hker

/-- For `n > 2`, `birkhoffPolytope n` is not in $1$-general position in standard coordinates, as
witnessed by the $2$-cycle swapping rows/columns `1` and `2` while fixing row `0` and column `0`. -/
theorem not_birkhoffPolytope_isKGeneralPosition_one_of_gt_two {n : ℕ} (hn : 2 < n) :
    ¬ IsKGeneralPosition 1 (birkhoffPolytope n) := by
  intro hgp
  have hn0 : 0 < n := by omega
  have hD : 1 ≤ n * n := Nat.mul_pos hn0 hn0
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by simp [i₁, i₂] at h
  let σ : Equiv.Perm (Fin n) := 1
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₁ i₂
  have hcyc : (σ⁻¹ * τ).IsCycle := by simpa [σ, τ] using Equiv.Perm.isCycle_swap hne
  let e : Set (Fin (n * n) → ℝ) :=
    segment ℝ (flattenMatrixCLE n (σ.permMatrix ℝ)) (flattenMatrixCLE n (τ.permMatrix ℝ))
  have he : Convex.IsEdge (birkhoffPolytope n) e := isEdge_birkhoffPolytope_segment_iff.mpr hcyc
  have hno := (isKGeneralPosition_one_iff_no_edge_parallel hD).mp hgp e he 0
  refine hno ?_
  rw [slicingSpace_direction hD 0, show e = segment ℝ (flattenMatrixCLE n (σ.permMatrix ℝ))
    (flattenMatrixCLE n (τ.permMatrix ℝ)) from rfl, vectorSpan_segment, vsub_eq_sub,
    Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  ext k
  rw [Fin.eq_zero k, map_sub, Pi.sub_apply, Pi.zero_apply,
    projPrefix_one_flattenMatrixCLE hn0 hD, projPrefix_one_flattenMatrixCLE hn0 hD,
    permMatrix_real_apply, permMatrix_real_apply]
  have h01 : (⟨0, hn0⟩ : Fin n) ≠ i₁ := fun h ↦ by simp [i₁] at h
  have h02 : (⟨0, hn0⟩ : Fin n) ≠ i₂ := fun h ↦ by simp [i₂] at h
  have hτ0 : τ ⟨0, hn0⟩ = ⟨0, hn0⟩ := Equiv.swap_apply_of_ne_of_ne h01 h02
  have hσ0 : σ ⟨0, hn0⟩ = ⟨0, hn0⟩ := rfl
  rw [ite_eq_left hτ0, ite_eq_left hσ0, sub_self]

/-- `birkhoffPolytope n` in standard row-major coordinates is in $1$-general position if and only if
`n ≤ 2`. -/
theorem birkhoffPolytope_isKGeneralPosition_one_iff {n : ℕ} :
    IsKGeneralPosition 1 (birkhoffPolytope n) ↔ n ≤ 2 :=
  ⟨fun h ↦ not_lt.mp fun hgt ↦ not_birkhoffPolytope_isKGeneralPosition_one_of_gt_two hgt h,
    birkhoffPolytope_isKGeneralPosition_one_of_le_two⟩

end GeneralPosition

end Papers.arxiv_1509_07597
