module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1502_03500.LaplacianJordan

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Modal Coordinates, Auxiliary Matrices, and Euclidean Operator-Norm Bounds

This module formalizes the modal coordinate decomposition and Euclidean `ℓ²` operator-norm bounds
for the closed-loop multi-agent dynamics (`arXiv:1502.03500v1`, Section III,
equations (9), (12)–(16), (20)–(21)):

1. **Modal projections and auxiliary matrices**: For `D : LaplacianJordanDecomposition G`, we
   define `D.tailMatrix` (`J_{2:N}`), `D.jordanForm`, `D.S_L_tail`, `D.S_L_inv_tail`,
   `D.deltaMatrix` (`\Delta = [0_{N-1} \ J_{2:N}] S_L^{-1}`),
   `D.thetaMatrix` (`\Theta = S_L [0_{N-1}^T; J_{2:N}]`), `D.modalHead` (`\hat{x}_1`), and
   `D.modalTail` (`\hat{x}_{2:N}`), proving exact state reconstruction
   `eq_modalHead_add_S_L_tail_mulVec` and Kronecker closed-loop decoupling (`modalHead_closedLoop`,
   `modalTail_closedLoop`).
2. **Euclidean stacking and `ℓ²` norm bounds**: `stackEuclidean`, `norm_stackEuclidean_sq`,
   `norm_stackEuclidean_le_sqrt_mul`, `norm_kronecker_one_mulVec_le`, `l2_opNorm_kronecker_one_le`,
   `l2_opNorm_map_complexOfReal`, `norm_sub_le_two_mul_S_L_tail_modalTail`, and
   `norm_consensusDiscrepancy_le`.

## Main declarations

- `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.tailMatrix`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.jordanForm`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.deltaMatrix`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.thetaMatrix`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.S_L_tail`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.modalHead`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.modalTail`
- `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.eq_modalHead_add_S_L_tail_mulVec`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.modalHead_closedLoop`,
  `Papers.arxiv_1502_03500.LaplacianJordanDecomposition.modalTail_closedLoop`
- `Papers.arxiv_1502_03500.stackEuclidean`,
  `Papers.arxiv_1502_03500.norm_stackEuclidean_le_sqrt_mul`,
  `Papers.arxiv_1502_03500.norm_sub_le_two_mul_S_L_tail_modalTail`,
  `Papers.arxiv_1502_03500.norm_consensusDiscrepancy_le`

## Source correspondence

- Section III (`ETCdirGraph_arxiv.tex`, equations (9), (12)–(16), (20)–(21), lines 132–277).
-/

@[expose] public section

namespace Papers.arxiv_1502_03500

open scoped Kronecker Matrix Matrix.Norms.L2Operator
open WithLp

/-! ### 1. Auxiliary Matrices `\Delta`, `\Theta`, and Modal Coordinates -/

namespace LaplacianJordanDecomposition

variable {N : ℕ} {G : Digraph (Fin N)} (D : LaplacianJordanDecomposition G)

/-- The `(N - 1) × (N - 1)` disagreement Jordan matrix `J_{2:N}`. -/
def tailMatrix : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
  Matrix.jordanNormalMatrix D.blockSizes D.blockEigenvalues D.sum_blockSizes

/-- Definitional expansion of `tailMatrix`. -/
theorem tailMatrix_def :
    D.tailMatrix = Matrix.jordanNormalMatrix D.blockSizes D.blockEigenvalues D.sum_blockSizes :=
  rfl

/-- Under `1 / spectralMargin G ≤ c` (with `HasDirectedSpanningTree G` and `2 ≤ N`), every block
eigenvalue of `D.tailMatrix` satisfies `1 ≤ c * (D.blockEigenvalues k).re`. -/
theorem one_le_mul_blockEigenvalues_re {c : ℝ} (hG : HasDirectedSpanningTree G) (hN : 2 ≤ N)
    (hc : 1 / spectralMargin G ≤ c) (k : Fin D.numBlocks) :
    1 ≤ c * (D.blockEigenvalues k).re :=
  one_le_mul_re_of_inv_spectralMargin_le hG hN hc (D.eigenvalues_ne_zero k) (D.eigenvalues_isRoot k)

/-- Full `N × N` Jordan canonical matrix `\mathcal{L}_J = \mathrm{diag}(0, J_{2:N})`. -/
def jordanForm : Matrix (Fin N) (Fin N) ℂ :=
  laplacianJordanForm D.one_le D.tailMatrix

/-- Definitional expansion of `jordanForm`. -/
theorem jordanForm_def : D.jordanForm = laplacianJordanForm D.one_le D.tailMatrix :=
  rfl

/-- Similarity identity `D.S_L_inv * complexLaplacian G * D.S_L = D.jordanForm`. -/
theorem inv_mul_laplacian_mul : D.S_L_inv * complexLaplacian G * D.S_L = D.jordanForm :=
  D.similarity

/-- Intertwining identity `complexLaplacian G * D.S_L = D.S_L * D.jordanForm`. -/
theorem laplacian_mul_S_L : complexLaplacian G * D.S_L = D.S_L * D.jordanForm := by
  calc
    complexLaplacian G * D.S_L = (D.S_L * D.S_L_inv) * (complexLaplacian G * D.S_L) := by
      rw [D.mul_inv, one_mul]
    _ = D.S_L * (D.S_L_inv * complexLaplacian G * D.S_L) := by simp only [Matrix.mul_assoc]
    _ = D.S_L * D.jordanForm := by rw [D.inv_mul_laplacian_mul]

/-- Left intertwining identity `D.S_L_inv * complexLaplacian G = D.jordanForm * D.S_L_inv`. -/
theorem S_L_inv_mul_laplacian : D.S_L_inv * complexLaplacian G = D.jordanForm * D.S_L_inv := by
  calc
    D.S_L_inv * complexLaplacian G = (D.S_L_inv * complexLaplacian G * D.S_L) * D.S_L_inv := by
      rw [Matrix.mul_assoc, D.mul_inv, Matrix.mul_one]
    _ = D.jordanForm * D.S_L_inv := by rw [D.inv_mul_laplacian_mul]

/-- Columns `1, ..., N - 1` of `D.S_L`, denoted `S_{L^{2:N}}`. -/
def S_L_tail : Matrix (Fin N) (Fin (N - 1)) ℂ :=
  Matrix.of fun i k ↦ D.S_L i ⟨k.1 + 1, by have := D.one_le; omega⟩

/-- Entrywise evaluation of `S_L_tail`. -/
@[simp, grind =]
theorem S_L_tail_apply (i : Fin N) (k : Fin (N - 1)) :
    D.S_L_tail i k = D.S_L i ⟨k.1 + 1, by have := D.one_le; omega⟩ :=
  rfl

/-- Rows `1, ..., N - 1` of `D.S_L_inv`. -/
def S_L_inv_tail : Matrix (Fin (N - 1)) (Fin N) ℂ :=
  Matrix.of fun k j ↦ D.S_L_inv ⟨k.1 + 1, by have := D.one_le; omega⟩ j

/-- Entrywise evaluation of `S_L_inv_tail`. -/
@[simp, grind =]
theorem S_L_inv_tail_apply (k : Fin (N - 1)) (j : Fin N) :
    D.S_L_inv_tail k j = D.S_L_inv ⟨k.1 + 1, by have := D.one_le; omega⟩ j :=
  rfl

/-- Auxiliary `(N - 1) × N` matrix `\Delta = [0_{N-1} \ J_{2:N}] S_L^{-1}` governing how
measurement errors enter the disagreement dynamics. -/
def deltaMatrix : Matrix (Fin (N - 1)) (Fin N) ℂ :=
  D.tailMatrix * D.S_L_inv_tail

/-- Definitional expansion of `deltaMatrix`. -/
theorem deltaMatrix_def : D.deltaMatrix = D.tailMatrix * D.S_L_inv_tail :=
  rfl

/-- Row `0` of `D.jordanForm * D.S_L_inv` vanishes identically. -/
@[simp, grind =]
theorem jordanForm_mul_S_L_inv_zero (j : Fin N) :
    (D.jordanForm * D.S_L_inv) ⟨0, D.one_le⟩ j = 0 := by
  simp [jordanForm_def, Matrix.mul_apply]

/-- Rows `1, ..., N - 1` of `D.jordanForm * D.S_L_inv` equal `D.deltaMatrix`. -/
@[simp, grind =]
theorem jordanForm_mul_S_L_inv_succ (k : Fin (N - 1)) (j : Fin N) :
    (D.jordanForm * D.S_L_inv) ⟨k.1 + 1, by have := D.one_le; omega⟩ j = D.deltaMatrix k j := by
  rw [Matrix.mul_apply, ← (splitFirstEquiv D.one_le).sum_comp, Fintype.sum_sum_type]
  have h0 : ∑ a : Fin 1,
      D.jordanForm ⟨k.1 + 1, by have := D.one_le; omega⟩ (splitFirstEquiv D.one_le (Sum.inl a)) *
        D.S_L_inv (splitFirstEquiv D.one_le (Sum.inl a)) j = 0 := by
    simp [jordanForm_def]
  rw [h0, zero_add, deltaMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [jordanForm_def]

/-- Row `0` of `D.S_L_inv * complexLaplacian G` vanishes identically. -/
@[simp]
theorem S_L_inv_mul_laplacian_zero (j : Fin N) :
    (D.S_L_inv * complexLaplacian G) ⟨0, D.one_le⟩ j = 0 := by
  rw [D.S_L_inv_mul_laplacian, D.jordanForm_mul_S_L_inv_zero]

/-- Rows `1, ..., N - 1` of `D.S_L_inv * complexLaplacian G` equal `D.deltaMatrix`. -/
@[simp]
theorem S_L_inv_mul_laplacian_succ (k : Fin (N - 1)) (j : Fin N) :
    (D.S_L_inv * complexLaplacian G) ⟨k.1 + 1, by have := D.one_le; omega⟩ j =
      D.deltaMatrix k j := by
  rw [D.S_L_inv_mul_laplacian, D.jordanForm_mul_S_L_inv_succ]

/-- Auxiliary `N × (N - 1)` matrix `\Theta = S_L [0_{N-1}^T; J_{2:N}]` relating `\mathcal{L}_n x`
to the disagreement modes `\hat{x}_{2:N}`. -/
def thetaMatrix : Matrix (Fin N) (Fin (N - 1)) ℂ :=
  D.S_L_tail * D.tailMatrix

/-- Definitional expansion of `thetaMatrix`. -/
theorem thetaMatrix_def : D.thetaMatrix = D.S_L_tail * D.tailMatrix :=
  rfl

/-- Column `0` of `D.S_L * D.jordanForm` vanishes identically. -/
@[simp, grind =]
theorem S_L_mul_jordanForm_zero (i : Fin N) :
    (D.S_L * D.jordanForm) i ⟨0, D.one_le⟩ = 0 := by
  simp [jordanForm_def, Matrix.mul_apply]

/-- Columns `1, ..., N - 1` of `D.S_L * D.jordanForm` equal `D.thetaMatrix`. -/
@[simp, grind =]
theorem S_L_mul_jordanForm_succ (i : Fin N) (k : Fin (N - 1)) :
    (D.S_L * D.jordanForm) i ⟨k.1 + 1, by have := D.one_le; omega⟩ = D.thetaMatrix i k := by
  rw [Matrix.mul_apply, ← (splitFirstEquiv D.one_le).sum_comp, Fintype.sum_sum_type]
  have h0 : ∑ a : Fin 1,
      D.S_L i (splitFirstEquiv D.one_le (Sum.inl a)) *
        D.jordanForm (splitFirstEquiv D.one_le (Sum.inl a))
          ⟨k.1 + 1, by have := D.one_le; omega⟩ = 0 := by
    simp [jordanForm_def]
  rw [h0, zero_add, thetaMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [jordanForm_def]

/-- Column `0` of `complexLaplacian G * D.S_L` vanishes identically. -/
@[simp]
theorem laplacian_mul_S_L_zero (i : Fin N) :
    (complexLaplacian G * D.S_L) i ⟨0, D.one_le⟩ = 0 := by
  rw [D.laplacian_mul_S_L, D.S_L_mul_jordanForm_zero]

/-- Columns `1, ..., N - 1` of `complexLaplacian G * D.S_L` equal `D.thetaMatrix`. -/
@[simp]
theorem laplacian_mul_S_L_succ (i : Fin N) (k : Fin (N - 1)) :
    (complexLaplacian G * D.S_L) i ⟨k.1 + 1, by have := D.one_le; omega⟩ = D.thetaMatrix i k := by
  rw [D.laplacian_mul_S_L, D.S_L_mul_jordanForm_succ]

/-- Consensus modal coordinate `\hat{x}_1 = ((S_L^{-1} ⊗ I_n) x)_0 : Fin n → ℂ`. -/
def modalHead {n : ℕ} (x : Fin N × Fin n → ℂ) : Fin n → ℂ :=
  fun a ↦ ((D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x) (⟨0, D.one_le⟩, a)

/-- Definitional expansion of `modalHead`. -/
theorem modalHead_def {n : ℕ} (x : Fin N × Fin n → ℂ) (a : Fin n) :
    D.modalHead x a =
      ((D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x) (⟨0, D.one_le⟩, a) :=
  rfl

/-- Explicit sum formula for `modalHead`. -/
theorem modalHead_apply {n : ℕ} (x : Fin N × Fin n → ℂ) (a : Fin n) :
    D.modalHead x a = ∑ j : Fin N, D.S_L_inv ⟨0, D.one_le⟩ j * x (j, a) := by
  rw [modalHead_def, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- Disagreement modal vector `\hat{x}_{2:N} : Fin (N - 1) × Fin n → ℂ`. -/
def modalTail {n : ℕ} (x : Fin N × Fin n → ℂ) : Fin (N - 1) × Fin n → ℂ :=
  fun p ↦
    ((D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x)
      (⟨p.1.1 + 1, by have := D.one_le; omega⟩, p.2)

/-- Definitional expansion of `modalTail`. -/
theorem modalTail_def {n : ℕ} (x : Fin N × Fin n → ℂ) (k : Fin (N - 1)) (a : Fin n) :
    D.modalTail x (k, a) =
      ((D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x)
        (⟨k.1 + 1, by have := D.one_le; omega⟩, a) :=
  rfl

/-- Explicit sum formula for `modalTail`. -/
theorem modalTail_apply {n : ℕ} (x : Fin N × Fin n → ℂ) (k : Fin (N - 1)) (a : Fin n) :
    D.modalTail x (k, a) = ∑ j : Fin N, D.S_L_inv_tail k j * x (j, a) := by
  rw [modalTail_def, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- Modal linearity of `modalHead` on addition. -/
@[simp]
theorem modalHead_add {n : ℕ} (x y : Fin N × Fin n → ℂ) :
    D.modalHead (x + y) = D.modalHead x + D.modalHead y := by
  ext a
  simp [modalHead_def, Matrix.mulVec_add]

/-- Modal linearity of `modalHead` on scalar multiplication. -/
@[simp]
theorem modalHead_smul {n : ℕ} (c : ℂ) (x : Fin N × Fin n → ℂ) :
    D.modalHead (c • x) = c • D.modalHead x := by
  ext a
  simp [modalHead_def, Matrix.mulVec_smul]

/-- Modal linearity of `modalTail` on addition. -/
@[simp]
theorem modalTail_add {n : ℕ} (x y : Fin N × Fin n → ℂ) :
    D.modalTail (x + y) = D.modalTail x + D.modalTail y := by
  ext ⟨k, a⟩
  simp [modalTail_def, Matrix.mulVec_add]

/-- Modal linearity of `modalTail` on scalar multiplication. -/
@[simp]
theorem modalTail_smul {n : ℕ} (c : ℂ) (x : Fin N × Fin n → ℂ) :
    D.modalTail (c • x) = c • D.modalTail x := by
  ext ⟨k, a⟩
  simp [modalTail_def, Matrix.mulVec_smul]

/-- **State reconstruction from modal coordinates**: because column `0` of `D.S_L` is `1_N`, every
agent's state equals the common consensus mode `D.modalHead x` plus the disagreement contribution
`((D.S_L_tail ⊗ I_n) \hat{x}_{2:N})_i`. -/
theorem eq_modalHead_add_S_L_tail_mulVec {n : ℕ} (x : Fin N × Fin n → ℂ) (i : Fin N)
    (a : Fin n) :
    x (i, a) =
      D.modalHead x a +
        ((D.S_L_tail ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ D.modalTail x) (i, a) := by
  have hx :
      x =
        (D.S_L ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
          ((D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, D.mul_inv, one_mul,
      Matrix.one_kronecker_one, Matrix.one_mulVec]
  conv_lhs => rw [hx]
  set xhat := (D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x
  rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  have h1 :
      (∑ j : Fin N, ∑ b : Fin n, (D.S_L ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) (i, a) (j, b) *
          xhat (j, b)) =
        ∑ j : Fin N, D.S_L i j * xhat (j, a) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  rw [h1, ← (splitFirstEquiv D.one_le).sum_comp, Fintype.sum_sum_type]
  have hhead :
      (∑ u : Fin 1, D.S_L i (splitFirstEquiv D.one_le (Sum.inl u)) *
          xhat (splitFirstEquiv D.one_le (Sum.inl u), a)) = D.modalHead x a := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    simp [D.first_col_ones i, modalHead_def, xhat]
  have htail :
      (∑ k : Fin (N - 1), D.S_L i (splitFirstEquiv D.one_le (Sum.inr k)) *
          xhat (splitFirstEquiv D.one_le (Sum.inr k), a)) =
        ((D.S_L_tail ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ D.modalTail x) (i, a) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [modalTail_def, xhat]
    · intro b _ hb
      simp [hb.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  rw [hhead, htail]

/-- **Laplacian action in modal coordinates**:
`(\mathcal{L}_{\mathbb{C}} ⊗ I_n) x = (\Theta ⊗ I_n) \hat{x}_{2:N}`. -/
theorem complexLaplacian_kronecker_one_mulVec {n : ℕ} (x : Fin N × Fin n → ℂ) :
    (complexLaplacian G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x =
      (D.thetaMatrix ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ D.modalTail x := by
  have hfac :
      (complexLaplacian G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x =
        ((complexLaplacian G * D.S_L) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
          ((D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, mul_one, Matrix.mul_assoc, D.mul_inv,
      Matrix.mul_one]
  rw [hfac]
  set xhat := (D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x
  ext ⟨i, a⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  have h1 :
      (∑ j : Fin N, ∑ b : Fin n,
          ((complexLaplacian G * D.S_L) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) (i, a) (j, b) *
            xhat (j, b)) =
        ∑ j : Fin N, (complexLaplacian G * D.S_L) i j * xhat (j, a) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  rw [h1, ← (splitFirstEquiv D.one_le).sum_comp, Fintype.sum_sum_type]
  have h0 :
      (∑ u : Fin 1, (complexLaplacian G * D.S_L) i (splitFirstEquiv D.one_le (Sum.inl u)) *
          xhat (splitFirstEquiv D.one_le (Sum.inl u), a)) = 0 := by
    simp
  rw [h0, zero_add, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp [modalTail_def, xhat]
  · intro b _ hb
    simp [hb.symm]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- **Decoupled consensus mode of the closed-loop right-hand side**: row `0` of the modal
transform `(S_L^{-1} ⊗ I_n) (((I_N ⊗ A) + (\mathcal{L}_{\mathbb{C}} ⊗ K)) x + (\mathcal{L} ⊗ K) e)`
reduces identically to `A *ᵥ D.modalHead x` with zero error perturbation. -/
theorem modalHead_closedLoop {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℂ)
    (x e : Fin N × Fin n → ℂ) :
    D.modalHead
        (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A + complexLaplacian G ⊗ₖ K) *ᵥ x +
          (complexLaplacian G ⊗ₖ K) *ᵥ e) =
      A *ᵥ D.modalHead x := by
  have hA : D.modalHead (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A) *ᵥ x) = A *ᵥ D.modalHead x := by
    ext a
    simp only [modalHead_def]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, one_mul,
      ← (one_mul D.S_L_inv), ← (Matrix.mul_one A), Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec]
    set xhat := (D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_eq_single ⟨0, D.one_le⟩]
    · rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [modalHead_def, xhat]
    · intro j _ hj
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hj.symm]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  have hK (v : Fin N × Fin n → ℂ) : D.modalHead ((complexLaplacian G ⊗ₖ K) *ᵥ v) = 0 := by
    ext a
    simp only [modalHead_def, Pi.zero_apply]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul, Matrix.mulVec, dotProduct,
      ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [D.S_L_inv_mul_laplacian_zero j]
  rw [D.modalHead_add, Matrix.add_mulVec, D.modalHead_add, hA, hK x, hK e, add_zero, add_zero]

/-- **Disagreement modal transformation of the closed-loop right-hand side**: rows `1, ..., N - 1`
transform `((I_N ⊗ A) + (\mathcal{L}_{\mathbb{C}} ⊗ K)) x + (\mathcal{L}_{\mathbb{C}} ⊗ K) e` into
`((I_{N-1} ⊗ A) + (J_{2:N} ⊗ K)) \hat{x}_{2:N} + (\Delta ⊗ K) e`. -/
theorem modalTail_closedLoop {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℂ)
    (x e : Fin N × Fin n → ℂ) :
    D.modalTail
        (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A + complexLaplacian G ⊗ₖ K) *ᵥ x +
          (complexLaplacian G ⊗ₖ K) *ᵥ e) =
      ((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) ⊗ₖ A + D.tailMatrix ⊗ₖ K) *ᵥ D.modalTail x +
        (D.deltaMatrix ⊗ₖ K) *ᵥ e := by
  have hA :
      D.modalTail (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A) *ᵥ x) =
        ((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) ⊗ₖ A) *ᵥ D.modalTail x := by
    ext ⟨k, a⟩
    simp only [modalTail_def]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, one_mul,
      ← (one_mul D.S_L_inv), ← (Matrix.mul_one A), Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec]
    set xhat := (D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_eq_single ⟨k.1 + 1, by have := D.one_le; omega⟩]
    · symm
      rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
        Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [modalTail_def, xhat]
      · intro m _ hm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [hm.symm]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    · intro j _ hj
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hj.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ _))
  have hKx :
      D.modalTail ((complexLaplacian G ⊗ₖ K) *ᵥ x) = (D.tailMatrix ⊗ₖ K) *ᵥ D.modalTail x := by
    ext ⟨k, a⟩
    simp only [modalTail_def]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul, D.S_L_inv_mul_laplacian]
    have hprod : (D.jordanForm * D.S_L_inv) ⊗ₖ K =
        (D.jordanForm ⊗ₖ K) * (D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hprod, ← Matrix.mulVec_mulVec]
    set xhat := (D.S_L_inv ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      ← (splitFirstEquiv D.one_le).sum_comp, Fintype.sum_sum_type]
    have h0 :
        (∑ u : Fin 1, ∑ b : Fin n,
            (D.jordanForm ⊗ₖ K) (⟨k.1 + 1, by have := D.one_le; omega⟩, a)
              (splitFirstEquiv D.one_le (Sum.inl u), b) *
                xhat (splitFirstEquiv D.one_le (Sum.inl u), b)) = 0 := by
      simp [jordanForm_def]
    rw [h0, zero_add, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [jordanForm_def, modalTail_def, xhat]
  have hKe : D.modalTail ((complexLaplacian G ⊗ₖ K) *ᵥ e) = (D.deltaMatrix ⊗ₖ K) *ᵥ e := by
    ext ⟨k, a⟩
    simp only [modalTail_def]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul, Matrix.mulVec, dotProduct,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [D.S_L_inv_mul_laplacian_succ k p.1]
  rw [D.modalTail_add, Matrix.add_mulVec, D.modalTail_add, Matrix.add_mulVec, hA, hKx, hKe]

end LaplacianJordanDecomposition

/-! ### 2. Euclidean Stacking and `ℓ²` Operator-Norm Bounds -/

section EuclideanBounds

/-- Stack an `N`-tuple of agent vectors `v : Fin N → EuclideanSpace 𝕜 (Fin n)` into a single
composite vector in `EuclideanSpace 𝕜 (Fin N × Fin n)`. -/
def stackEuclidean {N n : ℕ} {𝕜 : Type*} (v : Fin N → EuclideanSpace 𝕜 (Fin n)) :
    EuclideanSpace 𝕜 (Fin N × Fin n) :=
  toLp 2 fun p ↦ (v p.1).ofLp p.2

/-- Coordinate evaluation of `stackEuclidean`. -/
@[simp, grind =]
theorem ofLp_stackEuclidean {N n : ℕ} {𝕜 : Type*} (v : Fin N → EuclideanSpace 𝕜 (Fin n))
    (i : Fin N) (a : Fin n) :
    (stackEuclidean v).ofLp (i, a) = (v i).ofLp a :=
  rfl

/-- Squared Euclidean norm of `stackEuclidean v` equals `∑ i, ‖v i‖ ^ 2`. -/
theorem norm_stackEuclidean_sq {N n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : Fin N → EuclideanSpace 𝕜 (Fin n)) :
    ‖stackEuclidean v‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Every agent's Euclidean norm is bounded by the stacked Euclidean norm:
`‖v i‖ ≤ ‖stackEuclidean v‖`. -/
theorem norm_le_norm_stackEuclidean {N n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : Fin N → EuclideanSpace 𝕜 (Fin n)) (i : Fin N) :
    ‖v i‖ ≤ ‖stackEuclidean v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_stackEuclidean_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)

/-- Uniform per-agent bound `∀ i, ‖e i‖ ≤ B` (for `0 ≤ B`) implies
`‖stackEuclidean e‖ ≤ √N * B`. -/
theorem norm_stackEuclidean_le_sqrt_mul {N n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (e : Fin N → EuclideanSpace 𝕜 (Fin n)) {B : ℝ} (hB : 0 ≤ B) (he : ∀ i : Fin N, ‖e i‖ ≤ B) :
    ‖stackEuclidean e‖ ≤ Real.sqrt N * B := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg N) hB)).mp ?_
  rw [norm_stackEuclidean_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc
    ∑ i : Fin N, ‖e i‖ ^ 2 ≤ ∑ _i : Fin N, B ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sq_le_sq₀ (norm_nonneg _) hB |>.mpr (he i)
    _ = (N : ℝ) * B ^ 2 := by simp

/-- Embedding a real Euclidean vector into complex Euclidean space preserves the `ℓ²` norm. -/
theorem norm_toLp_complexOfReal {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖(toLp 2 fun p : ι ↦ (v.ofLp p : ℂ) : EuclideanSpace ℂ ι)‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Complex.norm_real]

/-- Right Kronecker tensoring with `1 : Matrix (Fin n) (Fin n) 𝕜` satisfies the `ℓ²` vector bound
`‖toLp 2 ((M ⊗ₖ 1) *ᵥ v.ofLp)‖ ≤ ‖M‖ * ‖v‖`. -/
theorem norm_kronecker_one_mulVec_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι₁ ι₂ 𝕜)
    (v : EuclideanSpace 𝕜 (ι₂ × Fin n)) :
    ‖(toLp 2 ((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ v.ofLp) :
        EuclideanSpace 𝕜 (ι₁ × Fin n))‖ ≤
      ‖M‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg v))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  let slice (a : Fin n) : EuclideanSpace 𝕜 ι₂ := toLp 2 fun j ↦ v.ofLp (j, a)
  have hslice_mul (i : ι₁) (a : Fin n) :
      ((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ v.ofLp) (i, a) = (M *ᵥ (slice a).ofLp) i := by
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [slice]
    · intro b _ hb
      simp [hb.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  have hsum_le :
      (∑ a : Fin n, ∑ i : ι₁, ‖((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ v.ofLp) (i, a)‖ ^ 2) ≤
        ∑ a : Fin n, (‖M‖ * ‖slice a‖) ^ 2 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hnorm_a :
        ∑ i : ι₁, ‖((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ v.ofLp) (i, a)‖ ^ 2 =
          ‖(toLp 2 (M *ᵥ (slice a).ofLp) : EuclideanSpace 𝕜 ι₁)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ofLp_toLp, hslice_mul]
    rw [hnorm_a]
    exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg (slice a))) |>.mpr
      (M.l2_opNorm_mulVec (slice a))
  have hv_sq : ∑ a : Fin n, ‖slice a‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  calc
    (∑ a : Fin n, ∑ i : ι₁,
        ‖(toLp 2 ((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ v.ofLp) :
            EuclideanSpace 𝕜 (ι₁ × Fin n)).ofLp (i, a)‖ ^ 2)
      = ∑ a : Fin n, ∑ i : ι₁,
          ‖((M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ v.ofLp) (i, a)‖ ^ 2 := rfl
    _ ≤ ∑ a : Fin n, (‖M‖ * ‖slice a‖) ^ 2 := hsum_le
    _ = ‖M‖ ^ 2 * ∑ a : Fin n, ‖slice a‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ = (‖M‖ * ‖v‖) ^ 2 := by rw [hv_sq, mul_pow]

/-- `ℓ²` operator-norm bound `‖M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)‖ ≤ ‖M‖`. -/
theorem l2_opNorm_kronecker_one_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι₁ ι₂ 𝕜) :
    ‖M ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝕜)‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
  exact norm_kronecker_one_mulVec_le M v

/-- Complexification of a real matrix preserves the `ℓ²` operator norm:
`‖(A.map Complex.ofReal : Matrix ι₁ ι₂ ℂ)‖ = ‖A‖`. -/
theorem l2_opNorm_map_complexOfReal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₂ ℝ) :
    ‖(A.map Complex.ofReal : Matrix ι₁ ι₂ ℂ)‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg z))).mp ?_
    let x : EuclideanSpace ℝ ι₂ := toLp 2 fun j ↦ (z.ofLp j).re
    let y : EuclideanSpace ℝ ι₂ := toLp 2 fun j ↦ (z.ofLp j).im
    have hmul_sq :
        ‖(toLp 2 ((A.map Complex.ofReal) *ᵥ z.ofLp) : EuclideanSpace ℂ ι₁)‖ ^ 2 =
          ‖(toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι₁)‖ ^ 2 +
            ‖(toLp 2 (A *ᵥ y.ofLp) : EuclideanSpace ℝ ι₁)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : (((A.map Complex.ofReal) *ᵥ z.ofLp) i).re = (A *ᵥ x.ofLp) i := by
        simp [Matrix.mulVec, dotProduct, x]
      have him : (((A.map Complex.ofReal) *ᵥ z.ofLp) i).im = (A *ᵥ y.ofLp) i := by
        simp [Matrix.mulVec, dotProduct, y]
      rw [ofLp_toLp, ofLp_toLp, ofLp_toLp, Complex.sq_norm, Complex.normSq_apply, hre, him,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hz_sq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [x, y, Real.norm_eq_abs, sq_abs]
      change (z.ofLp j).re ^ 2 + (z.ofLp j).im ^ 2 =
        (z.ofLp j).re * (z.ofLp j).re + (z.ofLp j).im * (z.ofLp j).im
      ring
    have hx_le : ‖(toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι₁)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x)) |>.mpr
        (A.l2_opNorm_mulVec x)
    have hy_le : ‖(toLp 2 (A *ᵥ y.ofLp) : EuclideanSpace ℝ ι₁)‖ ^ 2 ≤ (‖A‖ * ‖y‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg y)) |>.mpr
        (A.l2_opNorm_mulVec y)
    calc
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A.map Complex.ofReal)) z‖ ^ 2
        = ‖(toLp 2 ((A.map Complex.ofReal) *ᵥ z.ofLp) : EuclideanSpace ℂ ι₁)‖ ^ 2 := rfl
      _ = ‖(toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι₁)‖ ^ 2 +
            ‖(toLp 2 (A *ᵥ y.ofLp) : EuclideanSpace ℝ ι₁)‖ ^ 2 := hmul_sq
      _ ≤ (‖A‖ * ‖x‖) ^ 2 + (‖A‖ * ‖y‖) ^ 2 := add_le_add hx_le hy_le
      _ = ‖A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (‖A‖ * ‖z‖) ^ 2 := by rw [hz_sq, mul_pow]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A.map Complex.ofReal)) fun x ↦ ?_
    let z : EuclideanSpace ℂ ι₂ := toLp 2 fun j ↦ (x.ofLp j : ℂ)
    have hz_norm : ‖z‖ = ‖x‖ := norm_toLp_complexOfReal x
    have hmul_eq :
        (toLp 2 fun i ↦ ((A *ᵥ x.ofLp) i : ℂ) : EuclideanSpace ℂ ι₁) =
          toLp 2 ((A.map Complex.ofReal) *ᵥ z.ofLp) := by
      ext i
      simp [Matrix.mulVec, dotProduct, z]
    have hnorm_lhs :
        ‖(toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι₁)‖ =
          ‖(toLp 2 ((A.map Complex.ofReal) *ᵥ z.ofLp) : EuclideanSpace ℂ ι₁)‖ := by
      rw [← hmul_eq, norm_toLp_complexOfReal (toLp 2 (A *ᵥ x.ofLp))]
    calc
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ =
          ‖(toLp 2 ((A.map Complex.ofReal) *ᵥ z.ofLp) : EuclideanSpace ℂ ι₁)‖ := hnorm_lhs
      _ ≤ ‖(A.map Complex.ofReal : Matrix ι₁ ι₂ ℂ)‖ * ‖z‖ :=
          (A.map Complex.ofReal).l2_opNorm_mulVec z
      _ = ‖(A.map Complex.ofReal : Matrix ι₁ ι₂ ℂ)‖ * ‖x‖ := by rw [hz_norm]

/-- `complexLaplacian G` and `laplacianMatrix G` have equal `ℓ²` operator norms. -/
@[simp]
theorem norm_complexLaplacian {N : ℕ} (G : Digraph (Fin N)) :
    ‖complexLaplacian G‖ = ‖laplacianMatrix G‖ :=
  l2_opNorm_map_complexOfReal (laplacianMatrix G)

/-- **Pairwise agent disagreement bound from modal tail**: for any
`D : LaplacianJordanDecomposition G` and real agent states `x : Fin N → EuclideanSpace ℝ (Fin n)`,
every pair of agents `i, j` satisfies
`‖x i - x j‖ ≤ 2 * ‖D.S_L_tail‖ * ‖toLp 2 (D.modalTail x_ℂ)‖`. -/
theorem norm_sub_le_two_mul_S_L_tail_modalTail {N n : ℕ} {G : Digraph (Fin N)}
    (D : LaplacianJordanDecomposition G) (x : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin N) :
    let xC : Fin N × Fin n → ℂ := fun p ↦ ((x p.1).ofLp p.2 : ℂ)
    ‖x i - x j‖ ≤
      2 * ‖D.S_L_tail‖ *
        ‖(toLp 2 (D.modalTail xC) : EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ := by
  intro xC
  let tailVec : EuclideanSpace ℂ (Fin N × Fin n) :=
    toLp 2 ((D.S_L_tail ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ D.modalTail xC)
  let slice (u : Fin N) : EuclideanSpace ℂ (Fin n) := toLp 2 fun a ↦ tailVec.ofLp (u, a)
  have hdiff :
      (toLp 2 fun a ↦ ((x i - x j).ofLp a : ℂ) : EuclideanSpace ℂ (Fin n)) =
        slice i - slice j := by
    ext a
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Complex.ofReal_sub, slice, tailVec]
    have hi := D.eq_modalHead_add_S_L_tail_mulVec xC i a
    have hj := D.eq_modalHead_add_S_L_tail_mulVec xC j a
    dsimp only [xC] at hi hj
    rw [hi, hj]
    ring
  have hslice_le (u : Fin N) : ‖slice u‖ ≤ ‖tailVec‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ,
      Finset.sum_product]
    exact Finset.single_le_sum (f := fun v : Fin N ↦ ∑ a : Fin n, ‖tailVec.ofLp (v, a)‖ ^ 2)
      (fun v _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (Finset.mem_univ u)
  have htail_le :
      ‖tailVec‖ ≤
        ‖D.S_L_tail‖ *
          ‖(toLp 2 (D.modalTail xC) : EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ :=
    norm_kronecker_one_mulVec_le D.S_L_tail (toLp 2 (D.modalTail xC))
  calc
    ‖x i - x j‖ =
        ‖(toLp 2 fun a ↦ ((x i - x j).ofLp a : ℂ) : EuclideanSpace ℂ (Fin n))‖ :=
      (norm_toLp_complexOfReal (x i - x j)).symm
    _ = ‖slice i - slice j‖ := by rw [hdiff]
    _ ≤ ‖slice i‖ + ‖slice j‖ := norm_sub_le _ _
    _ ≤ ‖tailVec‖ + ‖tailVec‖ := add_le_add (hslice_le i) (hslice_le j)
    _ = 2 * ‖tailVec‖ := (two_mul ‖tailVec‖).symm
    _ ≤ 2 * (‖D.S_L_tail‖ *
          ‖(toLp 2 (D.modalTail xC) : EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖) :=
      mul_le_mul_of_nonneg_left htail_le zero_le_two
    _ = 2 * ‖D.S_L_tail‖ *
          ‖(toLp 2 (D.modalTail xC) : EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ :=
      (mul_assoc _ _ _).symm

/-- **Modal bound on `\mathcal{L}_n x` and local consensus discrepancy `z_i`**: for any
`D : LaplacianJordanDecomposition G` and real Euclidean agent vectors `x, y, e` satisfying
`∀ k, e k = y k - x k`, every agent `i` satisfies
`‖consensusDiscrepancy G y i‖ ≤ ‖D.thetaMatrix‖ * ‖toLp 2 (D.modalTail x_ℂ)‖ +`
`‖laplacianMatrix G‖ * ‖stackEuclidean e‖`. -/
theorem norm_consensusDiscrepancy_le {N n : ℕ} {G : Digraph (Fin N)}
    (D : LaplacianJordanDecomposition G) (x y e : Fin N → EuclideanSpace ℝ (Fin n))
    (he : ∀ k : Fin N, e k = y k - x k) (i : Fin N) :
    let xC : Fin N × Fin n → ℂ := fun p ↦ ((x p.1).ofLp p.2 : ℂ)
    ‖consensusDiscrepancy G y i‖ ≤
      ‖D.thetaMatrix‖ *
          ‖(toLp 2 (D.modalTail xC) : EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ +
        ‖laplacianMatrix G‖ * ‖stackEuclidean e‖ := by
  intro xC
  let z := consensusDiscrepancy G y
  have hz_stack :
      stackEuclidean z =
        toLp 2
          ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean y).ofLp) := by
    ext ⟨u, a⟩
    rw [ofLp_stackEuclidean, ofLp_toLp]
    change (consensusDiscrepancy G y u).ofLp a =
      ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        fun p : Fin N × Fin n ↦ (y p.1).ofLp p.2) (u, a)
    rw [laplacianMatrix_kronecker_one_mulVec_apply G (fun k b ↦ (y k).ofLp b) u a]
    simp only [consensusDiscrepancy_def]
    change (∑ j ∈ neighborFinset G u, (y u - y j)).ofLp a =
      (∑ j ∈ neighborFinset G u, ((y u).ofLp - (y j).ofLp)) a
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
    rfl
  have hy_eq : (stackEuclidean y).ofLp = (stackEuclidean x + stackEuclidean e).ofLp := by
    ext ⟨k, a⟩
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp a) (he k)
    simp only [ofLp_stackEuclidean, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
      Pi.sub_apply] at hk ⊢
    linarith
  have hz_split :
      stackEuclidean z =
        toLp 2
            ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean x).ofLp) +
          toLp 2
            ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean e).ofLp) := by
    rw [hz_stack, hy_eq]
    ext ⟨u, a⟩
    simp [Matrix.mulVec_add]
  have hx_bound :
      ‖(toLp 2
          ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean x).ofLp) :
          EuclideanSpace ℝ (Fin N × Fin n))‖ ≤
        ‖D.thetaMatrix‖ *
          ‖(toLp 2 (D.modalTail xC) : EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ := by
    have hcast :
        (toLp 2 fun p : Fin N × Fin n ↦
            (((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean x).ofLp) p :
              ℂ) :
            EuclideanSpace ℂ (Fin N × Fin n)) =
          toLp 2 ((complexLaplacian G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ xC) := by
      ext ⟨u, a⟩
      rw [ofLp_toLp, ofLp_toLp]
      change (((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            (stackEuclidean x).ofLp) (u, a) : ℂ) =
          ((complexLaplacian G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ xC) (u, a)
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ⟨v, b⟩ _ ↦ ?_
      by_cases hab : a = b
      · subst hab
        simp [xC]
      · simp [hab]
    rw [← norm_toLp_complexOfReal
      (toLp 2 ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean x).ofLp))]
    change ‖(toLp 2 fun p : Fin N × Fin n ↦
        (((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean x).ofLp) p :
          ℂ) : EuclideanSpace ℂ (Fin N × Fin n))‖ ≤ _
    rw [hcast, D.complexLaplacian_kronecker_one_mulVec xC]
    exact norm_kronecker_one_mulVec_le D.thetaMatrix (toLp 2 (D.modalTail xC))
  have he_bound :
      ‖(toLp 2
          ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean e).ofLp) :
          EuclideanSpace ℝ (Fin N × Fin n))‖ ≤
        ‖laplacianMatrix G‖ * ‖stackEuclidean e‖ :=
    norm_kronecker_one_mulVec_le (laplacianMatrix G) (stackEuclidean e)
  calc
    ‖z i‖ ≤ ‖stackEuclidean z‖ := norm_le_norm_stackEuclidean z i
    _ ≤ ‖(toLp 2
            ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean x).ofLp) :
            EuclideanSpace ℝ (Fin N × Fin n))‖ +
          ‖(toLp 2
            ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (stackEuclidean e).ofLp) :
            EuclideanSpace ℝ (Fin N × Fin n))‖ := by
        rw [hz_split]
        exact norm_add_le _ _
    _ ≤ ‖D.thetaMatrix‖ *
            ‖(toLp 2 (D.modalTail xC) : EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ +
          ‖laplacianMatrix G‖ * ‖stackEuclidean e‖ :=
        add_le_add hx_bound he_bound

end EuclideanBounds

end Papers.arxiv_1502_03500
