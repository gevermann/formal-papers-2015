module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marghny H. Mohamed, Yousef B. Mahdy, Wafaa
   Abd El-Wahed Shaban, "Confidential Algorithm for Golden Cryptography Using Haar Wavelet",
   arXiv:1501.03617, https://arxiv.org/abs/1501.03617. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1501_03617.RecurrenceMatrices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Haar Wavelet Lifting Transform and 2D Multi-Level Transform (Sections I.C & IV)

Formalization of the 1D lifting Haar wavelet transform (Section I.C, Equations (15)–(18)),
its 2D single-level and multi-level Mallat pyramidal extensions on `2^k × 2^k` matrices,
linear-isomorphism / invertibility proofs, average and weighted-energy preservation,
zero-padding singularity results, and exact verification of the Section IV worked examples
(`L = 1` and `L = 2`, `paper.md:492-506`).

## Main definitions

* `haarSplitEven`, `haarSplitOdd`, `haarPredict`, `haarUpdate`, `haar1DForward`, `haar1DInverse`:
  1D Haar lifting steps (Split, Predict Eq. (15)–(16), Update Eq. (17)–(18)) and inverse.
* `haar1DLinearEquiv`: the 1D lifting Haar transform bundled as a `LinearEquiv`.
* `haar1DMatrix`: the `2m × 2m` matrix representing `haar1DForward`.
* `haar2DRowStep`, `haar2DColStep`, `haar2DStep`, `haar2DStepLinearEquiv`:
  single-level 2D Haar wavelet transform (row pass then column pass) and its `LinearEquiv`.
* `haar2DSubblockLinearEquiv`, `haar2DLevelLinearEquiv`:
  `l`-level Mallat pyramidal 2D Haar transform on `2^k × 2^k` matrices (`l ≤ k`).
* `padMatrix`, `nextPowTwoExp`, `nextPowTwo`: zero-padding and power-of-two sizing (`paper.md:492`).

## Main results

* `haarUpdate_eq_avg`, `haarUpdate_mean_eq`: approximation coefficients preserve exact pair
  averages and overall signal mean (`paper.md:202`).
* `haar1DInverse_haar1DForward`, `haar1DForward_haar1DInverse`: exact round-trip invertibility.
* `haar1D_weighted_energy`: weighted Parseval energy conservation for the lifting Haar transform.
* `haar2DStep_eq_mul_transpose`, `det_haar2DStep_padMatrix_eq_zero`: matrix factorization
  `H * A * Hᵀ` and proof that every strictly zero-padded matrix has singular single-level 2D Haar
  transform, mathematically justifying the perturbation matrix in Algorithm 1 (`paper.md:348, 507`).
* `example_L1_row_transform`, `example_L1_final`, `det_example_L1_eq_zero`,
  `example_L2_final`, `det_example_L2_eq_zero`: exact verification of every step and singularity
  for both Section IV worked examples (`paper.md:494-506`).
-/

public section

namespace Papers.arxiv_1501_03617

/-! ### Section I.C: 1D Lifting Haar Wavelet Transform (Eqs. (15)–(18)) -/

section Haar1D

variable {K : Type*} [Field K]

/-- Split step (even-indexed samples `s_j[2n]`, `paper.md:186`). -/
def haarSplitEven {m : ℕ} (s : Fin (2 * m) → K) (i : Fin m) : K :=
  s ⟨2 * i.val, by omega⟩

/-- Split step (odd-indexed samples `s_j[2n + 1]`, `paper.md:187`). -/
def haarSplitOdd {m : ℕ} (s : Fin (2 * m) → K) (i : Fin m) : K :=
  s ⟨2 * i.val + 1, by omega⟩

/-- Predict step `d_{j-1}[n] = s_j[2n + 1] - s_j[2n]` (Eqs. (15)–(16), `paper.md:191, 197`). -/
def haarPredict {m : ℕ} (s : Fin (2 * m) → K) (i : Fin m) : K :=
  haarSplitOdd s i - haarSplitEven s i

/-- Update step `s_{j-1}[n] = s_j[2n] + d_{j-1}[n] / 2` (Eqs. (17)–(18), `paper.md:205, 211`). -/
def haarUpdate {m : ℕ} (s : Fin (2 * m) → K) (i : Fin m) : K :=
  haarSplitEven s i + haarPredict s i / 2

/-- The update approximation equals the arithmetic mean of each consecutive pair:
`s_{j-1}[n] = (s_j[2n] + s_j[2n + 1]) / 2`. -/
theorem haarUpdate_eq_avg {m : ℕ} (h2 : (2 : K) ≠ 0) (s : Fin (2 * m) → K) (i : Fin m) :
    haarUpdate s i = (haarSplitEven s i + haarSplitOdd s i) / 2 := by
  simp only [haarUpdate, haarPredict]
  field_simp [h2]
  ring

/-- Helper splitting a sum over `Fin (2 * m)` into even and odd pairs. -/
private theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ k : Fin (2 * m), f k =
      ∑ i : Fin m, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ∑ k : Fin (2 * (m + 1)), f k =
          (∑ k : Fin (2 * m), f ⟨k.val, by omega⟩) +
            f ⟨2 * m, by omega⟩ + f ⟨2 * m + 1, by omega⟩ := by
      have h1 := Fin.sum_univ_castSucc (n := 2 * m + 1) (f := f)
      have h2 := Fin.sum_univ_castSucc (n := 2 * m) (f := fun k : Fin (2 * m + 1) ↦ f k.castSucc)
      exact h1.trans (by rw [h2]; rfl)
    rw [hsplit, ih (fun k ↦ f ⟨k.val, by omega⟩), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [add_assoc]

/-- Sum of approximation coefficients equals half the sum of the input signal. -/
theorem sum_haarUpdate {m : ℕ} (h2 : (2 : K) ≠ 0) (s : Fin (2 * m) → K) :
    ∑ i : Fin m, haarUpdate s i = (∑ k : Fin (2 * m), s k) / 2 := by
  rw [sum_fin_two_mul m s, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← div_eq_mul_inv]
  exact haarUpdate_eq_avg h2 s i

/-- Average preservation (`paper.md:202`): the mean of the approximation coefficients `s_{j-1}`
equals the mean of the original signal `s_j`. -/
theorem haarUpdate_mean_eq {m : ℕ} (h2 : (2 : K) ≠ 0) (hm : (m : K) ≠ 0) (s : Fin (2 * m) → K) :
    (∑ i : Fin m, haarUpdate s i) / (m : K) =
      (∑ k : Fin (2 * m), s k) / ((2 * m : ℕ) : K) := by
  rw [sum_haarUpdate h2 s, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [h2, hm]

/-- Weighted Parseval energy conservation for the 1D lifting Haar transform:
`∑ a_i^2 + (1/4) ∑ d_i^2 = (1/2) ∑ s_k^2`. -/
theorem haar1D_weighted_energy {m : ℕ} (h2 : (2 : K) ≠ 0) (s : Fin (2 * m) → K) :
    (∑ i : Fin m, (haarUpdate s i) ^ 2) + (1 / 4 : K) * (∑ i : Fin m, (haarPredict s i) ^ 2) =
      (1 / 2 : K) * (∑ k : Fin (2 * m), (s k) ^ 2) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  rw [sum_fin_two_mul m (fun k ↦ (s k) ^ 2), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [haarUpdate, haarPredict, haarSplitEven, haarSplitOdd]
  field_simp [h2, h4]
  ring

/-- 1D forward lifting Haar wavelet transform, placing approximations `[s_{j-1}]` in the first `m`
entries and details `[d_{j-1}]` in the last `m` entries. -/
def haar1DForward {m : ℕ} (s : Fin (2 * m) → K) (j : Fin (2 * m)) : K :=
  if h : j.val < m then haarUpdate s ⟨j.val, h⟩
  else haarPredict s ⟨j.val - m, by omega⟩

/-- 1D inverse lifting Haar wavelet transform: undoes Update (`even = a - d / 2`) and Predict
(`odd = even + d = a + d / 2`) and interleaves even and odd samples. -/
def haar1DInverse {m : ℕ} (y : Fin (2 * m) → K) (j : Fin (2 * m)) : K :=
  let a : K := y ⟨j.val / 2, by omega⟩
  let d : K := y ⟨m + j.val / 2, by omega⟩
  if j.val % 2 = 0 then a - d / 2 else a + d / 2

/-- Left inverse: `haar1DInverse (haar1DForward s) = s`. -/
theorem haar1DInverse_haar1DForward {m : ℕ} (h2 : (2 : K) ≠ 0) (s : Fin (2 * m) → K) :
    haar1DInverse (haar1DForward s) = s := by
  funext j
  have hlt : j.val / 2 < m := by omega
  have hge : ¬ (m + j.val / 2 < m) := by omega
  simp only [haar1DInverse, haar1DForward, hlt, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  by_cases heven : j.val % 2 = 0
  · simp only [heven, ↓reduceIte, haarUpdate, haarPredict, haarSplitEven, haarSplitOdd]
    have hidx : (⟨2 * (j.val / 2), by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp; omega)
    rw [hidx]
    field_simp [h2]
    ring
  · simp only [heven, ↓reduceIte, haarUpdate, haarPredict, haarSplitEven, haarSplitOdd]
    have hidx : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp; omega)
    rw [hidx]
    field_simp [h2]
    ring

/-- Right inverse: `haar1DForward (haar1DInverse y) = y`. -/
theorem haar1DForward_haar1DInverse {m : ℕ} (h2 : (2 : K) ≠ 0) (y : Fin (2 * m) → K) :
    haar1DForward (haar1DInverse y) = y := by
  funext j
  by_cases hlt : j.val < m
  · simp only [haar1DForward, hlt, ↓reduceDIte, haarUpdate, haarPredict, haarSplitEven,
      haarSplitOdd, haar1DInverse]
    have hmod0 : 2 * j.val % 2 = 0 := by omega
    have hmod1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hdiv0 : 2 * j.val / 2 = j.val := by omega
    have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
    simp only [hmod0, hmod1, hdiv0, hdiv1, ↓reduceIte]
    field_simp [h2]
    ring
  · simp only [haar1DForward, hlt, ↓reduceDIte, haarPredict, haarSplitEven, haarSplitOdd,
      haar1DInverse]
    have hmod0 : 2 * (j.val - m) % 2 = 0 := by omega
    have hmod1 : (2 * (j.val - m) + 1) % 2 ≠ 0 := by omega
    have hdiv0 : 2 * (j.val - m) / 2 = j.val - m := by omega
    have hdiv1 : (2 * (j.val - m) + 1) / 2 = j.val - m := by omega
    simp only [hmod0, hmod1, hdiv0, hdiv1, ↓reduceIte]
    have hidx : (⟨m + (j.val - m), by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp; omega)
    rw [hidx]
    field_simp [h2]
    ring

/-- The 1D lifting Haar transform is additive. -/
theorem haar1DForward_add {m : ℕ} (s t : Fin (2 * m) → K) :
    haar1DForward (s + t) = haar1DForward s + haar1DForward t := by
  funext j
  simp only [haar1DForward, Pi.add_apply]
  split_ifs
  · simp only [haarUpdate, haarPredict, haarSplitEven, haarSplitOdd, Pi.add_apply]
    ring
  · simp only [haarPredict, haarSplitEven, haarSplitOdd, Pi.add_apply]
    ring

/-- The 1D lifting Haar transform is homogeneous. -/
theorem haar1DForward_smul {m : ℕ} (c : K) (s : Fin (2 * m) → K) :
    haar1DForward (c • s) = c • haar1DForward s := by
  funext j
  simp only [haar1DForward, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [haarUpdate, haarPredict, haarSplitEven, haarSplitOdd, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [haarPredict, haarSplitEven, haarSplitOdd, Pi.smul_apply, smul_eq_mul]
    ring

end Haar1D

/-- The 1D lifting Haar wavelet transform bundled as a linear equivalence (invertible linear map)
over any field `K` with `(2 : K) ≠ 0`. -/
def haar1DLinearEquiv (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    (Fin (2 * m) → K) ≃ₗ[K] (Fin (2 * m) → K) where
  toFun := haar1DForward
  map_add' := haar1DForward_add
  map_smul' := haar1DForward_smul
  invFun := haar1DInverse
  left_inv := haar1DInverse_haar1DForward h2
  right_inv := haar1DForward_haar1DInverse h2

/-- Explicit `2m × 2m` matrix representation `H_{2m}` of the 1D lifting Haar transform. -/
def haar1DMatrix (K : Type*) [Field K] (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j ↦
    if i.val < m then
      if j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 then (1 / 2 : K) else 0
    else
      if j.val = 2 * (i.val - m) then -1
      else if j.val = 2 * (i.val - m) + 1 then 1
      else 0

section Haar2D

variable {K : Type*} [Field K]

/-- Matrix-vector action of `haar1DMatrix` equals `haar1DForward`. -/
theorem haar1DMatrix_mulVec {m : ℕ} (h2 : (2 : K) ≠ 0) (s : Fin (2 * m) → K) :
    (haar1DMatrix K m).mulVec s = haar1DForward s := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.val < m
  · let k0 : Fin (2 * m) := ⟨2 * i.val, by omega⟩
    let k1 : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩
    have hk01 : k0 ≠ k1 := by
      intro h
      have hv : 2 * i.val = 2 * i.val + 1 := congrArg Fin.val h
      omega
    have hsum :
        ∑ j : Fin (2 * m), haar1DMatrix K m i j * s j =
          haar1DMatrix K m i k0 * s k0 + haar1DMatrix K m i k1 * s k1 := by
      rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hk01]
      · intro j _ hj
        have hjn0 : j.val ≠ 2 * i.val := fun h ↦ hj (by simp [show j = k0 from Fin.ext h])
        have hjn1 : j.val ≠ 2 * i.val + 1 := fun h ↦ hj (by simp [show j = k1 from Fin.ext h])
        simp [haar1DMatrix, hi, hjn0, hjn1]
    rw [hsum]
    have hm0 : haar1DMatrix K m i k0 = (1 / 2 : K) := by simp [haar1DMatrix, hi, k0]
    have hm1 : haar1DMatrix K m i k1 = (1 / 2 : K) := by simp [haar1DMatrix, hi, k1]
    rw [hm0, hm1]
    simp only [haar1DForward, hi, ↓reduceDIte]
    rw [haarUpdate_eq_avg h2]
    simp only [haarSplitEven, haarSplitOdd, k0, k1]
    ring
  · let k0 : Fin (2 * m) := ⟨2 * (i.val - m), by omega⟩
    let k1 : Fin (2 * m) := ⟨2 * (i.val - m) + 1, by omega⟩
    have hk01 : k0 ≠ k1 := by
      intro h
      have hv : 2 * (i.val - m) = 2 * (i.val - m) + 1 := congrArg Fin.val h
      omega
    have hsum :
        ∑ j : Fin (2 * m), haar1DMatrix K m i j * s j =
          haar1DMatrix K m i k0 * s k0 + haar1DMatrix K m i k1 * s k1 := by
      rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hk01]
      · intro j _ hj
        have hjn0 : j.val ≠ 2 * (i.val - m) := fun h ↦ hj (by simp [show j = k0 from Fin.ext h])
        have hjn1 : j.val ≠ 2 * (i.val - m) + 1 := fun h ↦
          hj (by simp [show j = k1 from Fin.ext h])
        simp [haar1DMatrix, hi, hjn0, hjn1]
    rw [hsum]
    have hm0 : haar1DMatrix K m i k0 = -1 := by simp [haar1DMatrix, hi, k0]
    have hm1 : haar1DMatrix K m i k1 = 1 := by
      simp [haar1DMatrix, hi, k1]
    rw [hm0, hm1]
    simp only [haar1DForward, hi, ↓reduceDIte, haarPredict, haarSplitEven, haarSplitOdd, k0, k1]
    ring

/-! ### 2D Single-Level and Multi-Level Mallat Pyramidal Lifting Haar Transform -/

/-- Row-wise 1D forward Haar transform on a `2m × 2m` matrix (`paper.md:498-499`). -/
def haar2DRowStep {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j ↦ haar1DForward (fun c ↦ A i c) j

/-- Row-wise 1D inverse Haar transform on a `2m × 2m` matrix. -/
def haar2DRowStepInv {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j ↦ haar1DInverse (fun c ↦ A i c) j

/-- Column-wise 1D forward Haar transform on a `2m × 2m` matrix (`paper.md:500-504`). -/
def haar2DColStep {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j ↦ haar1DForward (fun r ↦ A r j) i

/-- Column-wise 1D inverse Haar transform on a `2m × 2m` matrix. -/
def haar2DColStepInv {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j ↦ haar1DInverse (fun r ↦ A r j) i

/-- Single-level 2D lifting Haar transform: row pass followed by column pass. -/
def haar2DStep {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  haar2DColStep (haar2DRowStep A)

/-- Inverse single-level 2D lifting Haar transform: inverse column pass then inverse row pass. -/
def haar2DStepInv {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  haar2DRowStepInv (haar2DColStepInv A)

end Haar2D

/-- Single-level 2D lifting Haar transform as a linear equivalence on `2m × 2m` matrices. -/
def haar2DStepLinearEquiv (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K ≃ₗ[K] Matrix (Fin (2 * m)) (Fin (2 * m)) K where
  toFun := haar2DStep
  map_add' A B := by
    ext i j
    simp only [haar2DStep, haar2DColStep, haar2DRowStep, Matrix.of_apply, Matrix.add_apply]
    have hrow : (fun r ↦ haar1DForward (fun c ↦ A r c + B r c) j) =
        (fun r ↦ haar1DForward (fun c ↦ A r c) j) + (fun r ↦ haar1DForward (fun c ↦ B r c) j) := by
      funext r
      exact congrFun (haar1DForward_add (fun c ↦ A r c) (fun c ↦ B r c)) j
    rw [hrow, haar1DForward_add]
    rfl
  map_smul' c A := by
    ext i j
    simp only [haar2DStep, haar2DColStep, haar2DRowStep, Matrix.of_apply, Matrix.smul_apply,
      RingHom.id_apply]
    have hrow : (fun r ↦ haar1DForward (fun col ↦ c • A r col) j) =
        c • (fun r ↦ haar1DForward (fun col ↦ A r col) j) := by
      funext r
      exact congrFun (haar1DForward_smul c (fun col ↦ A r col)) j
    rw [hrow, haar1DForward_smul]
    rfl
  invFun := haar2DStepInv
  left_inv A := by
    ext i j
    simp only [haar2DStepInv, haar2DStep, haar2DRowStepInv, haar2DColStepInv, haar2DColStep,
      haar2DRowStep, Matrix.of_apply]
    have hcol : ∀ c, haar1DInverse (fun r ↦ haar1DForward (fun k ↦ A k c) r) =
        fun k ↦ A k c := fun c ↦ haar1DInverse_haar1DForward h2 _
    have hcol2 : ∀ c, haar1DInverse
        (fun r ↦ haar1DForward (fun r' ↦ haar1DForward (fun k ↦ A r' k) c) r) i =
        haar1DForward (fun k ↦ A i k) c := fun c ↦
      congrFun (haar1DInverse_haar1DForward h2 (fun r' ↦ haar1DForward (fun k ↦ A r' k) c)) i
    simp_rw [hcol2]
    exact congrFun (haar1DInverse_haar1DForward h2 (fun k ↦ A i k)) j
  right_inv A := by
    ext i j
    simp only [haar2DStepInv, haar2DStep, haar2DRowStepInv, haar2DColStepInv, haar2DColStep,
      haar2DRowStep, Matrix.of_apply]
    have hrow2 : ∀ r, haar1DForward
        (fun c ↦ haar1DInverse (fun c' ↦ haar1DInverse (fun r' ↦ A r' c') r) c) j =
        haar1DInverse (fun r' ↦ A r' j) r := fun r ↦
      congrFun (haar1DForward_haar1DInverse h2 (fun c' ↦ haar1DInverse (fun r' ↦ A r' c') r)) j
    simp_rw [hrow2]
    exact congrFun (haar1DForward_haar1DInverse h2 (fun r' ↦ A r' j)) i

section Haar2DProps

variable {K : Type*} [Field K]

/-- Matrix factorization of the single-level 2D Haar transform:
`haar2DStep A = H_{2m} * A * H_{2m}ᵀ`. -/
theorem haar2DStep_eq_mul_transpose {m : ℕ} (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    haar2DStep A = haar1DMatrix K m * A * (haar1DMatrix K m).transpose := by
  have hrow : haar2DRowStep A = A * (haar1DMatrix K m).transpose := by
    ext i j
    simp only [haar2DRowStep, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← haar1DMatrix_mulVec h2 (fun c ↦ A i c), Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  ext i j
  simp only [haar2DStep, haar2DColStep, Matrix.of_apply, hrow]
  rw [← haar1DMatrix_mulVec h2 (fun r ↦ (A * (haar1DMatrix K m).transpose) r j), Matrix.mulVec,
    dotProduct, Matrix.mul_assoc, Matrix.mul_apply]

/-- Apply a linear equivalence on the top-left `M × M` subblock of an `N × N` matrix (`M ≤ N`),
leaving all entries outside `[0, M) × [0, M)` unchanged. -/
def liftSubblockMatrix {N M : ℕ} (hM : M ≤ N)
    (f : Matrix (Fin M) (Fin M) K → Matrix (Fin M) (Fin M) K)
    (A : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦
    if h : i.val < M ∧ j.val < M then
      f (Matrix.of fun r c ↦ A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else A i j

end Haar2DProps

/-- Single-level 2D Haar transform applied to the top-left `2m × 2m` subblock of an `N × N` matrix,
bundled as a linear equivalence. -/
def haar2DSubblockLinearEquiv (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {N m : ℕ} (hm : 2 * m ≤ N) :
    Matrix (Fin N) (Fin N) K ≃ₗ[K] Matrix (Fin N) (Fin N) K where
  toFun := liftSubblockMatrix hm haar2DStep
  invFun := liftSubblockMatrix hm haar2DStepInv
  map_add' A B := by
    ext i j
    simp only [liftSubblockMatrix, Matrix.of_apply, Matrix.add_apply]
    split_ifs with h
    · have hsub :
          (Matrix.of fun (r c : Fin (2 * m)) ↦
              A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ + B ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) =
            (Matrix.of fun (r c : Fin (2 * m)) ↦ A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) +
            (Matrix.of fun (r c : Fin (2 * m)) ↦ B ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) := by
        ext r c; rfl
      rw [hsub]
      have hadd := (haar2DStepLinearEquiv K h2 m).map_add
        (Matrix.of fun r c ↦ A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)
        (Matrix.of fun r c ↦ B ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)
      exact congrFun (congrFun hadd ⟨i.val, h.1⟩) ⟨j.val, h.2⟩
    · rfl
  map_smul' s A := by
    ext i j
    simp only [liftSubblockMatrix, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs with h
    · have hsub :
          (Matrix.of fun (r c : Fin (2 * m)) ↦ s • A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) =
            s • (Matrix.of fun (r c : Fin (2 * m)) ↦ A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) := by
        ext r c; rfl
      rw [hsub]
      have hsmul := (haar2DStepLinearEquiv K h2 m).map_smul s
        (Matrix.of fun r c ↦ A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)
      exact congrFun (congrFun hsmul ⟨i.val, h.1⟩) ⟨j.val, h.2⟩
    · rfl
  left_inv A := by
    ext i j
    simp only [liftSubblockMatrix, Matrix.of_apply]
    split_ifs with h
    · have hsub :
          (Matrix.of fun (r c : Fin (2 * m)) ↦
              if hrc : r.val < 2 * m ∧ c.val < 2 * m then
                haar2DStep (Matrix.of fun r' c' ↦ A ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩)
                  ⟨r.val, hrc.1⟩ ⟨c.val, hrc.2⟩
              else A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) =
            haar2DStep (Matrix.of fun r' c' ↦ A ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩) := by
        ext r c
        simp only [Matrix.of_apply, r.isLt, c.isLt, and_self, ↓reduceDIte]
      rw [hsub]
      have hinv := (haar2DStepLinearEquiv K h2 m).left_inv
        (Matrix.of fun r' c' ↦ A ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩)
      exact congrFun (congrFun hinv ⟨i.val, h.1⟩) ⟨j.val, h.2⟩
    · rfl
  right_inv A := by
    ext i j
    simp only [liftSubblockMatrix, Matrix.of_apply]
    split_ifs with h
    · have hsub :
          (Matrix.of fun (r c : Fin (2 * m)) ↦
              if hrc : r.val < 2 * m ∧ c.val < 2 * m then
                haar2DStepInv (Matrix.of fun r' c' ↦ A ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩)
                  ⟨r.val, hrc.1⟩ ⟨c.val, hrc.2⟩
              else A ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) =
            haar2DStepInv (Matrix.of fun r' c' ↦ A ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩) := by
        ext r c
        simp only [Matrix.of_apply, r.isLt, c.isLt, and_self, ↓reduceDIte]
      rw [hsub]
      have hinv := (haar2DStepLinearEquiv K h2 m).right_inv
        (Matrix.of fun r' c' ↦ A ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩)
      exact congrFun (congrFun hinv ⟨i.val, h.1⟩) ⟨j.val, h.2⟩
    · rfl

/-- `l`-level Mallat pyramidal 2D lifting Haar wavelet transform on `2^k × 2^k` matrices (`l ≤ k`),
bundled as a linear equivalence (hence both linear and invertible). At step `j + 1`, the 2D Haar
step is applied to the top-left `2^(k - j) × 2^(k - j)` approximation subband. -/
def haar2DLevelLinearEquiv (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (l : ℕ) → l ≤ k →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K ≃ₗ[K] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K
  | 0, _ => LinearEquiv.refl K _
  | l + 1, hl =>
    have hm : 2 * 2 ^ (k - l - 1) ≤ 2 ^ k := by
      have hpow : 2 * 2 ^ (k - l - 1) = 2 ^ (k - l) := by
        have hpos : k - l = (k - l - 1) + 1 := by omega
        conv_rhs => rw [hpos, pow_succ, mul_comm]
      rw [hpow]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    (haar2DLevelLinearEquiv K h2 k l (by omega)).trans
      (haar2DSubblockLinearEquiv K h2 hm)

/-- Function view of the `l`-level 2D lifting Haar wavelet transform on `2^k × 2^k` matrices. -/
def haar2DLevel (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (k l : ℕ) (hl : l ≤ k)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K :=
  haar2DLevelLinearEquiv K h2 k l hl A

section HaarLevelProps

variable {K : Type*} [Field K]

/-- Left inverse of `haar2DLevel` via `haar2DLevelLinearEquiv.symm`. -/
theorem haar2DLevel_symm_apply (h2 : (2 : K) ≠ 0) (k l : ℕ) (hl : l ≤ k)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) :
    (haar2DLevelLinearEquiv K h2 k l hl).symm (haar2DLevel K h2 k l hl A) = A :=
  (haar2DLevelLinearEquiv K h2 k l hl).symm_apply_apply A

/-- The `l`-level 2D lifting Haar transform is bijective (invertible, not one-way). -/
theorem haar2DLevel_bijective (h2 : (2 : K) ≠ 0) (k l : ℕ) (hl : l ≤ k) :
    Function.Bijective (haar2DLevel K h2 k l hl) :=
  (haar2DLevelLinearEquiv K h2 k l hl).bijective

/-- The `l`-level 2D lifting Haar transform is additive (linear, not nonlinear). -/
theorem haar2DLevel_add (h2 : (2 : K) ≠ 0) (k l : ℕ) (hl : l ≤ k)
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) :
    haar2DLevel K h2 k l hl (A + B) = haar2DLevel K h2 k l hl A + haar2DLevel K h2 k l hl B :=
  (haar2DLevelLinearEquiv K h2 k l hl).map_add A B

/-- The `l`-level 2D lifting Haar transform is scalar-homogeneous. -/
theorem haar2DLevel_smul (h2 : (2 : K) ≠ 0) (k l : ℕ) (hl : l ≤ k) (c : K)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K) :
    haar2DLevel K h2 k l hl (c • A) = c • haar2DLevel K h2 k l hl A :=
  (haar2DLevelLinearEquiv K h2 k l hl).map_smul c A

/-! ### Zero-Padding and Power-of-Two Sizing (`paper.md:492-507`) -/

/-- Zero-pad an `r × r` matrix into an `N × N` matrix (`r ≤ N`), placing `0` outside `[0, r)²`. -/
def padMatrix {r N : ℕ} (A : Matrix (Fin r) (Fin r) K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦
    if h : i.val < r ∧ j.val < r then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

/-- Any strictly zero-padded matrix (`r < N`) has determinant `0` (its last row vanishes). -/
theorem det_padMatrix_eq_zero {r N : ℕ} (h : r < N) (A : Matrix (Fin r) (Fin r) K) :
    (padMatrix (N := N) A).det = 0 := by
  have hlast : padMatrix (N := N) A ⟨N - 1, by omega⟩ = 0 := by
    funext j
    simp only [padMatrix, Matrix.of_apply, Pi.zero_apply]
    have hnot : ¬ (N - 1 < r ∧ j.val < r) := by omega
    simp [hnot]
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨N - 1, by omega⟩ (fun j ↦ congrFun hlast j)

/-- Structural singularity theorem: whenever an `r × r` golden matrix is strictly zero-padded to
`2m × 2m` (`r < 2m`), its single-level 2D Haar transform has determinant `0`. Thus adding a
perturbation matrix (`paper.md:348, 507`) is mathematically required to make `E` invertible. -/
theorem det_haar2DStep_padMatrix_eq_zero {r m : ℕ} (h2 : (2 : K) ≠ 0) (h : r < 2 * m)
    (A : Matrix (Fin r) (Fin r) K) :
    (haar2DStep (padMatrix (N := 2 * m) A)).det = 0 := by
  rw [haar2DStep_eq_mul_transpose h2, Matrix.det_mul, Matrix.det_mul,
    det_padMatrix_eq_zero h A, mul_zero, zero_mul]

end HaarLevelProps

/-- Minimal exponent `k` with `m ≤ 2 ^ k` (for `Z = 2^k` in Section IV, `paper.md:492`). -/
def nextPowTwoExp (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else Nat.log 2 (m - 1) + 1

/-- Smallest power of two `Z = 2 ^ k ≥ m` (`paper.md:492`). -/
def nextPowTwo (m : ℕ) : ℕ := 2 ^ nextPowTwoExp m

/-- `nextPowTwo m` is always at least `m`. -/
theorem le_nextPowTwo (m : ℕ) : m ≤ nextPowTwo m := by
  unfold nextPowTwo nextPowTwoExp
  split_ifs with h
  · omega
  · have hm1 : m - 1 ≠ 0 := by omega
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m - 1)
    omega

/-- `nextPowTwo m` is at least `1` for every `m : ℕ`. -/
theorem one_le_nextPowTwo (m : ℕ) : 1 ≤ nextPowTwo m :=
  Nat.one_le_two_pow

/-- For `m ≥ 1`, `nextPowTwo m < 2 * m` (tight power-of-two ceiling). -/
theorem nextPowTwo_lt_two_mul {m : ℕ} (hm : 1 ≤ m) : nextPowTwo m < 2 * m := by
  unfold nextPowTwo nextPowTwoExp
  split_ifs with h
  · omega
  · have hm1 : m - 1 ≠ 0 := by omega
    have hle := Nat.pow_log_le_self 2 hm1
    rw [pow_succ, mul_comm]
    omega

/-- If `m = 2 ^ l`, then `nextPowTwo (2 ^ l) = 2 ^ l` (`paper.md:492`). -/
theorem nextPowTwo_two_pow (l : ℕ) : nextPowTwo (2 ^ l) = 2 ^ l := by
  cases l with
  | zero => simp [nextPowTwo, nextPowTwoExp]
  | succ k =>
    have hge : ¬ (2 ^ (k + 1) ≤ 1) := by
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hlog : Nat.log 2 (2 ^ (k + 1) - 1) = k := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · have h1 : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]
          omega
        omega
      · have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    simp [nextPowTwo, nextPowTwoExp, hge, hlog]

/-! ### Section IV Worked Examples (`paper.md:492-506`) -/

/-- Padded `2 × 2` matrix from `Q_0^1 = (1)` in the `L = 1` worked example (`paper.md:496`). -/
def exampleL1Padded : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℚ :=
  padMatrix (genFibQMatrix ℚ 0)

/-- Characterization of `exampleL1Padded` as the zero-padding of `Q_0`. -/
theorem exampleL1Padded_eq : exampleL1Padded = padMatrix (genFibQMatrix ℚ 0) := by rfl

/-- Expected `L = 1` row-transformed matrix `[[0.5, -1], [0, 0]]` (`paper.md:499`). -/
def exampleL1RowExpected : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 1 => -1
    | _, _ => 0

/-- Expected `L = 1` final Haar key matrix `[[0.25, -0.5], [-0.5, 1]]` (`paper.md:504`). -/
def exampleL1Expected : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 4
    | 0, 1 => -1 / 2
    | 1, 0 => -1 / 2
    | _, _ => 1

@[simp] theorem exampleL1Expected_00 : exampleL1Expected 0 0 = 1 / 4 := by
  simp [exampleL1Expected]

@[simp] theorem exampleL1Expected_01 : exampleL1Expected 0 1 = -1 / 2 := by
  simp [exampleL1Expected]

@[simp] theorem exampleL1Expected_10 : exampleL1Expected 1 0 = -1 / 2 := by
  simp [exampleL1Expected]

@[simp] theorem exampleL1Expected_11 : exampleL1Expected 1 1 = 1 := by
  simp [exampleL1Expected]

/-- Verification of Section IV Step 3 (`paper.md:499`): row transform of `exampleL1Padded`. -/
theorem example_L1_row_transform :
    haar2DRowStep (m := 1) exampleL1Padded = exampleL1RowExpected := by
  have hq0 : ∀ a b : Fin 1, genFibQMatrix ℚ 0 a b = 1 := fun a b ↦ by
    rw [genFibQMatrix_zero, Subsingleton.elim a b, Matrix.one_apply_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [haar2DRowStep, haar1DForward, haarUpdate, haarPredict, haarSplitEven, haarSplitOdd,
      exampleL1Padded, exampleL1RowExpected, padMatrix, hq0]
  norm_num

/-- Verification of Section IV Step 5 (`paper.md:504`): `1`-level 2D Haar transform of
`pad(Q_0^1)` equals `[[0.25, -0.5], [-0.5, 1]]`. -/
theorem example_L1_final :
    haar2DLevel ℚ (by norm_num) 1 1 (le_refl 1) exampleL1Padded = exampleL1Expected := by
  have hq0 : ∀ a b : Fin 1, genFibQMatrix ℚ 0 a b = 1 := fun a b ↦ by
    rw [genFibQMatrix_zero, Subsingleton.elim a b, Matrix.one_apply_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [haar2DLevel, haar2DLevelLinearEquiv, haar2DSubblockLinearEquiv, liftSubblockMatrix,
      haar2DStep, haar2DColStep, haar2DRowStep, haar1DForward, haarUpdate, haarPredict,
      haarSplitEven, haarSplitOdd, exampleL1Padded, exampleL1Expected, padMatrix, hq0] <;>
    norm_num

/-- The unperturbed `L = 1` Haar key matrix in `paper.md:504` is singular (`det = 0`). -/
theorem det_example_L1_eq_zero :
    (haar2DLevel ℚ (by norm_num) 1 1 (le_refl 1) exampleL1Padded).det = 0 := by
  rw [example_L1_final, Matrix.det_fin_two]
  simp [exampleL1Expected]
  norm_num

/-- Padded `4 × 4` matrix from `Q_0^1 = (1)` in the `L = 2` worked example (`paper.md:505-506`). -/
def exampleL2Padded : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℚ :=
  padMatrix (genFibQMatrix ℚ 0)

/-- Intermediate level-1 `4 × 4` Haar transform of `exampleL2Padded`. -/
def exampleL2Level1Expected : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 4
    | 0, 2 => -1 / 2
    | 2, 0 => -1 / 2
    | 2, 2 => 1
    | _, _ => 0

/-- Expected `L = 2` final Haar key matrix (`paper.md:506`). -/
def exampleL2Expected : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 16
    | 0, 1 => -1 / 8
    | 0, 2 => -1 / 2
    | 1, 0 => -1 / 8
    | 1, 1 => 1 / 4
    | 2, 0 => -1 / 2
    | 2, 2 => 1
    | _, _ => 0

/-- Level-1 intermediate step of the `L = 2` worked example. -/
theorem example_L2_level1 :
    haar2DLevel ℚ (by norm_num) 2 1 (by omega) exampleL2Padded = exampleL2Level1Expected := by
  have hq0 : ∀ a b : Fin 1, genFibQMatrix ℚ 0 a b = 1 := fun a b ↦ by
    rw [genFibQMatrix_zero, Subsingleton.elim a b, Matrix.one_apply_eq]
  have hstep : haar2DLevel ℚ (by norm_num) 2 1 (by omega) exampleL2Padded =
      liftSubblockMatrix (N := 4) (M := 4) (le_refl 4) (haar2DStep (m := 2)) exampleL2Padded := rfl
  rw [hstep]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [liftSubblockMatrix, haar2DStep, haar2DColStep, haar2DRowStep, haar1DForward,
      haarUpdate, haarPredict, haarSplitEven, haarSplitOdd, exampleL2Padded,
      exampleL2Level1Expected, padMatrix, hq0] <;>
    norm_num

/-- Verification of Section IV `L = 2` worked example (`paper.md:506`):
`2`-level Mallat pyramidal 2D Haar transform of `pad_4(Q_0^1)` matches every entry of the
`4 × 4` matrix in `paper.md:506`. -/
theorem example_L2_final :
    haar2DLevel ℚ (by norm_num) 2 2 (le_refl 2) exampleL2Padded = exampleL2Expected := by
  have hstep : haar2DLevel ℚ (by norm_num) 2 2 (le_refl 2) exampleL2Padded =
      liftSubblockMatrix (N := 4) (M := 2) (by omega) (haar2DStep (m := 1))
        (haar2DLevel ℚ (by norm_num) 2 1 (by omega) exampleL2Padded) := rfl
  rw [hstep, example_L2_level1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [liftSubblockMatrix, haar2DStep, haar2DColStep, haar2DRowStep, haar1DForward,
      haarUpdate, haarPredict, haarSplitEven, haarSplitOdd, exampleL2Level1Expected,
      exampleL2Expected] <;>
    norm_num

/-- The unperturbed `L = 2` Haar key matrix in `paper.md:506` is singular (`det = 0`), since its
fourth row vanishes identically. -/
theorem det_example_L2_eq_zero :
    (haar2DLevel ℚ (by norm_num) 2 2 (le_refl 2) exampleL2Padded).det = 0 := by
  rw [example_L2_final]
  refine Matrix.det_eq_zero_of_row_eq_zero (⟨3, by omega⟩ : Fin 4) fun j ↦ ?_
  fin_cases j <;> simp [exampleL2Expected]

end Papers.arxiv_1501_03617
