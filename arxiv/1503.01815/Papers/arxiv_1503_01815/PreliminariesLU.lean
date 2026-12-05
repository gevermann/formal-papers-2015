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

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 LU Factorizations for Properties $S_c$ and $S_r$

This module formalizes Section 3 of Haythorpe and Murray (`arXiv:1503.01815v2`,
`dipa_algorithm_revised_final.tex:255-382`) on canonical `Matrix`, `IsPropertySc`, `IsPropertySr`,
and `IsWeakPropertySc` carriers, using standard Lean axioms only:

1. **Column-zero and pivot-dominance lemmas**: in any `IsWeakPropertySc` (hence `IsPropertySc`)
   matrix, every entry satisfies `|A i j| ≤ A j j`, and `A j j = 0` forces column `j` to vanish.
2. **Block Schur-complement single step**: for `IsPropertySc` on `Fin (m + 1)`, positive pivots
   use `l i = A i.succ 0 / A 0 0` while zero pivots in dimension `≥ 2` follow Theorem 1's explicit
   multiplier rule `l = -e_2 = Pi.single 0 (-1)` (`dipa_algorithm_revised_final.tex:287-297`,
   preserving `S_c` and `∑ i, l i = -1`); naive skipping (`l = 0` at zero pivots) preserves only
   `IsWeakPropertySc`.
3. **Theorem 1 and Corollaries 1–2**: existence of `IsUnitLowerUpperFactor A L U` over `Fin n`
   and general `[Fintype ι] [LinearOrder ι]` (via `Fintype.orderIsoFinOfCardEq`) with last
   diagonal entry `U_{n,n} = 0` (`U (Fin.last m) (Fin.last m) = 0`,
   `dipa_algorithm_revised_final.tex:283-284`), `Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1` (Corollary 1,
   `314-316`), and step-by-step pivot magnitude dominance on every active Schur complement together
   with off-diagonal `-1 ≤ L i j ≤ 0` (Corollary 2, `320-323`), plus `0 ≤ U i i` and `U.IsZMatrix`.
4. **Standard GE without `l = -e_2`, uniqueness, and rank-`(N - 1)` examples**: `IsWeakPropertySc`
   LU existence; concrete `2 × 2` and `3 × 3` `S_c` rank-`(N - 1)` examples illustrating why
   Theorem 1 explicitly prescribes `l = -e_2` at zero pivots
   (`dipa_algorithm_revised_final.tex:287-297`), whereas naive skipping (`l = 0`, preserving only
   `IsWeakPropertySc`) fails to enforce `U_{n,n} = 0` and `Lᵀ e = e_n`; and uniqueness plus
   automatic Theorem 1 / Corollaries 1–2 properties when proper leading pivots/minors are nonzero.
5. **Corollary 3 (`IsPropertySr`, `343-359`)**: transpose `IsLowerUnitUpperFactor` existence with
   `-1 ≤ U i j ≤ 0` (`i ≠ j`), `U *ᵥ 1 = Pi.single (Fin.last m) 1`, and
   `L (Fin.last m) (Fin.last m) = 0` (plus general `[Fintype ι] [LinearOrder ι]` with vanishing
   maximum-index diagonal `L i i = 0`), and a `2 × 2` `S_r` matrix admitting no unit-lower LU.
6. **Lemma 1 (no zero off-diagonal entries, `365-382`)**: strict Schur-complement preservation
   (`schurComplement0_offDiag_ne_zero`), `A.rank = n - 1`, uniqueness of the unit-lower LU
   factorization, and strict positivity of all proper leading pivots `0 < U i i`.

## Main declarations

* `Papers.«arxiv-1503.01815».IsWeakPropertySc.abs_le_diag`,
  `Papers.«arxiv-1503.01815».IsWeakPropertySc.col_eq_zero_of_diag_eq_zero`,
  `Papers.«arxiv-1503.01815».IsPropertySc.colZero_eq_zero_of_zero_zero`
* `Papers.«arxiv-1503.01815».headTailBlock`, `Papers.«arxiv-1503.01815».schurComplement0`,
  `Papers.«arxiv-1503.01815».activeSchurBlock`,
  `Papers.«arxiv-1503.01815».schur_step_of_isPropertySc_of_pos`,
  `Papers.«arxiv-1503.01815».schur_step_of_isPropertySc_of_zero`,
  `Papers.«arxiv-1503.01815».schur_step_of_isWeakPropertySc_of_pos`,
  `Papers.«arxiv-1503.01815».schur_step_of_isWeakPropertySc_of_zero`
* `Papers.«arxiv-1503.01815».exists_lu_with_props_of_isPropertySc`,
  `Papers.«arxiv-1503.01815».theorem1_lu_exists_of_isPropertySc_fin`,
  `Papers.«arxiv-1503.01815».theorem1_lu_exists_of_isPropertySc`,
  `Papers.«arxiv-1503.01815».theorem1_lu_last_diag_eq_zero`,
  `Papers.«arxiv-1503.01815».corollary1_lu_col_sum_eq_eLast`,
  `Papers.«arxiv-1503.01815».corollary2_lu_lower_entries_bounds`,
  `Papers.«arxiv-1503.01815».corollary2_lu_pivot_dominance_and_lower_bounds`
* `Papers.«arxiv-1503.01815».exists_ge_lu_of_isWeakPropertySc`,
  `Papers.«arxiv-1503.01815».eq_of_isUnitLowerUpperFactor_of_diag_lt_last_ne_zero`,
  `Papers.«arxiv-1503.01815».lu_props_of_isPropertySc_of_diag_lt_last_ne_zero`,
  `Papers.«arxiv-1503.01815».unpatched_ge_fin_two_violates_last_diag`,
  `Papers.«arxiv-1503.01815».unpatched_ge_fin_three_violates_last_diag`
* `Papers.«arxiv-1503.01815».corollary3_lu_exists_of_isPropertySr`,
  `Papers.«arxiv-1503.01815».corollary3_lu_exists_of_isPropertySr_general`,
  `Papers.«arxiv-1503.01815».not_exists_unitLower_lu_of_isPropertySr_fin_two`
* `Papers.«arxiv-1503.01815».schurComplement0_offDiag_ne_zero`,
  `Papers.«arxiv-1503.01815».lemma1_rank_and_lu_diag_pos_of_no_zero_offDiag`,
  `Papers.«arxiv-1503.01815».lemma1_rank_and_lu_diag_pos_of_no_zero_offDiag_general`

## Source correspondence

* Section 3 (`dipa_algorithm_revised_final.tex:255-382`; Definition 1: `268-281`,
  Theorem 1: `283-284`, zero-pivot rule `l = -e_2`: `287-297`, Corollary 1: `314-316`,
  Corollary 2: `320-323`, Definition 2: `343-355`, Corollary 3: `357-359`,
  Lemma 1: `365-382`)
-/

public section

namespace Papers.arxiv_1503_01815

open Matrix Finset

section WeakAndScBasics

variable {ι : Type*} [Fintype ι]

/-- Diagonal entries of a weak property-`S_c` matrix are nonnegative. -/
theorem IsWeakPropertySc.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsWeakPropertySc A) (i : ι) :
    0 ≤ A i i :=
  (isWeakPropertySc_iff.mp hA).1 i

/-- Off-diagonal entries of a weak property-`S_c` matrix are nonpositive. -/
theorem IsWeakPropertySc.offDiag_nonpos {A : Matrix ι ι ℝ} (hA : IsWeakPropertySc A)
    {i j : ι} (hij : i ≠ j) : A i j ≤ 0 :=
  (isWeakPropertySc_iff.mp hA).2.1.offDiag_nonpos hij

/-- Every column of a weak property-`S_c` matrix has nonnegative sum. -/
theorem IsWeakPropertySc.sum_col_nonneg {A : Matrix ι ι ℝ} (hA : IsWeakPropertySc A) (j : ι) :
    0 ≤ ∑ i : ι, A i j :=
  (isWeakPropertySc_iff.mp hA).2.2 j

/-- Pivot magnitude dominance for weak property `S_c`: `|A i j| ≤ A j j` for all `i, j`. -/
theorem IsWeakPropertySc.abs_le_diag {A : Matrix ι ι ℝ} (hA : IsWeakPropertySc A) (i j : ι) :
    |A i j| ≤ A j j := by
  classical
  by_cases hij : i = j
  · subst hij
    exact (abs_of_nonneg (hA.diag_nonneg i)).le
  · have hle : A i j ≤ 0 := hA.offDiag_nonpos hij
    rw [abs_of_nonpos hle]
    have hsum : 0 ≤ ∑ k : ι, A k j := hA.sum_col_nonneg j
    have hsplit : ∑ k : ι, A k j =
        A j j + (A i j + ∑ k ∈ (Finset.univ.erase j).erase i, A k j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ A k j) (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) (fun k ↦ A k j)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, A k j ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦
        hA.offDiag_nonpos (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    linarith

/-- Column-`0` pivot dominance for weak property `S_c`: `|A i 0| ≤ A 0 0`. -/
theorem IsWeakPropertySc.abs_colZero_le_diag {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsWeakPropertySc A) (i : Fin (m + 1)) :
    |A i 0| ≤ A 0 0 :=
  hA.abs_le_diag i 0

/-- Pivot magnitude dominance for property `S_c` (`dipa_algorithm_revised_final.tex:289, 320-323`):
`|A i j| ≤ A j j` for all `i, j`. -/
theorem IsPropertySc.abs_le_diag {A : Matrix ι ι ℝ} (hA : IsPropertySc A) (i j : ι) :
    |A i j| ≤ A j j :=
  hA.isWeakPropertySc.abs_le_diag i j

/-- If a weak property-`S_c` matrix has `A j j = 0`, then column `j` is identically zero. -/
theorem IsWeakPropertySc.col_eq_zero_of_diag_eq_zero {A : Matrix ι ι ℝ}
    (hA : IsWeakPropertySc A) {j : ι} (hj : A j j = 0) : ∀ i : ι, A i j = 0 := by
  classical
  have hrest_nonpos : ∀ i ∈ Finset.univ.erase j, A i j ≤ 0 := fun i hi ↦
    hA.offDiag_nonpos (Finset.mem_erase.mp hi).1
  have hsum_erase : ∑ i ∈ Finset.univ.erase j, A i j = 0 := by
    have hge : 0 ≤ ∑ i ∈ Finset.univ.erase j, A i j := by
      have h := hA.sum_col_nonneg j
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i j) (Finset.mem_univ j), hj,
        zero_add] at h
      exact h
    exact le_antisymm (Finset.sum_nonpos hrest_nonpos) hge
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hrest_nonpos).mp hsum_erase
  intro i
  by_cases hij : i = j
  · exact hij ▸ hj
  · exact hzero i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)

/-- If a property-`S_c` matrix has `A j j = 0`, then column `j` is identically zero. -/
theorem IsPropertySc.col_eq_zero_of_diag_eq_zero {A : Matrix ι ι ℝ} (hA : IsPropertySc A)
    {j : ι} (hj : A j j = 0) : ∀ i : ι, A i j = 0 :=
  hA.isWeakPropertySc.col_eq_zero_of_diag_eq_zero hj

/-- If `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` has property `S_c` and `A 0 0 = 0`, then
column `0` of `A` is identically zero (`dipa_algorithm_revised_final.tex:287`). -/
theorem IsPropertySc.colZero_eq_zero_of_zero_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) (h0 : A 0 0 = 0) :
    ∀ i : Fin (m + 1), A i 0 = 0 :=
  hA.col_eq_zero_of_diag_eq_zero h0

/-- Property `S_c` is invariant under simultaneous permutation/reindexing of rows and columns. -/
theorem isPropertySc_submatrix_equiv {κ : Type*} [Fintype κ] {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    IsPropertySc (A.submatrix e e) ↔ IsPropertySc A := by
  simp only [isPropertySc_iff, Matrix.isZMatrix_submatrix_equiv]
  refine ⟨fun ⟨hd, hz, hs⟩ ↦ ⟨fun i ↦ ?_, hz, fun j ↦ ?_⟩,
      fun ⟨hd, hz, hs⟩ ↦ ⟨fun i ↦ hd (e i), hz, fun j ↦ ?_⟩⟩
  · simpa using hd (e.symm i)
  · calc ∑ i : ι, A i j = ∑ i : κ, A (e i) j := (e.sum_comp (fun i ↦ A i j)).symm
      _ = ∑ i : κ, A (e i) (e (e.symm j)) := by simp
      _ = 0 := hs (e.symm j)
  · calc ∑ i : κ, A (e i) (e j) = ∑ i : ι, A i (e j) := e.sum_comp (fun i ↦ A i (e j))
      _ = 0 := hs (e j)

/-- Property `S_r` is invariant under simultaneous permutation/reindexing of rows and columns. -/
theorem isPropertySr_submatrix_equiv {κ : Type*} [Fintype κ] {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    IsPropertySr (A.submatrix e e) ↔ IsPropertySr A := by
  rw [isPropertySr_iff_transpose_isPropertySc, isPropertySr_iff_transpose_isPropertySc,
    Matrix.transpose_submatrix]
  exact isPropertySc_submatrix_equiv e

/-- Simultaneous reindexing along an order isomorphism preserves `IsUnitLowerUpperFactor`. -/
theorem IsUnitLowerUpperFactor.submatrix_orderIso {κ : Type*} [Fintype κ] [LinearOrder ι]
    [LinearOrder κ] {A L U : Matrix ι ι ℝ} (h : IsUnitLowerUpperFactor A L U) (e : κ ≃o ι) :
    IsUnitLowerUpperFactor (A.submatrix e e) (L.submatrix e e) (U.submatrix e e) := by
  rw [isUnitLowerUpperFactor_iff] at h ⊢
  rw [Matrix.isLowerUnitriangular_def]
  refine ⟨⟨fun i j hij ↦ h.1.isLowerTriangular (e.strictMono hij), fun i ↦ h.1.apply_diag (e i)⟩,
    fun i j hij ↦ h.2.1 (e.strictMono hij), ?_⟩
  rw [h.2.2, ← Matrix.submatrix_mul_equiv L U e e.toEquiv e]
  rfl

/-- Simultaneous reindexing along an order isomorphism preserves `IsLowerUnitUpperFactor`. -/
theorem IsLowerUnitUpperFactor.submatrix_orderIso {κ : Type*} [Fintype κ] [LinearOrder ι]
    [LinearOrder κ] {A L U : Matrix ι ι ℝ} (h : IsLowerUnitUpperFactor A L U) (e : κ ≃o ι) :
    IsLowerUnitUpperFactor (A.submatrix e e) (L.submatrix e e) (U.submatrix e e) := by
  rw [isLowerUnitUpperFactor_iff_transpose] at h ⊢
  simpa only [Matrix.transpose_submatrix] using h.submatrix_orderIso e

end WeakAndScBasics

section BlockSchurStep

/-- Block matrix on `Fin (m + 1)` assembled from a `(0, 0)` entry `a`, top-row tail `r`,
left-column tail `c`, and trailing `m × m` block `B`. -/
def headTailBlock {m : ℕ} (a : ℝ) (r c : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons a r) (fun i ↦ Fin.cons (c i) (B i)))

/-- Top-left entry of `headTailBlock`. -/
@[simp]
theorem headTailBlock_zero_zero {m : ℕ} (a : ℝ) (r c : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) : headTailBlock a r c B 0 0 = a := by
  dsimp only [headTailBlock]; simp

/-- Top-right row entry of `headTailBlock`. -/
@[simp]
theorem headTailBlock_zero_succ {m : ℕ} (a : ℝ) (r c : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : headTailBlock a r c B 0 j.succ = r j := by
  dsimp only [headTailBlock]; simp

/-- Bottom-left column entry of `headTailBlock`. -/
@[simp]
theorem headTailBlock_succ_zero {m : ℕ} (a : ℝ) (r c : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : headTailBlock a r c B i.succ 0 = c i := by
  dsimp only [headTailBlock]; simp

/-- Trailing `(i.succ, j.succ)` block entry of `headTailBlock`. -/
@[simp]
theorem headTailBlock_succ_succ {m : ℕ} (a : ℝ) (r c : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    headTailBlock a r c B i.succ j.succ = B i j := by
  dsimp only [headTailBlock]; simp

/-- `headTailBlock` coincides with `Matrix.fromBlocks` reindexed along
`Fin 1 ⊕ Fin m ≃ Fin (m + 1)`. -/
theorem headTailBlock_eq_reindex_fromBlocks {m : ℕ} (a : ℝ) (r c : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      (finSumFinEquiv (m := 1) (n := m)).trans (finCongr (Nat.add_comm 1 m))
    Matrix.reindex e e
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ j ↦ r j)
        (Matrix.of fun i _ ↦ c i) B) =
      headTailBlock a r c B := by
  intro e
  have he0 : e (Sum.inl 0) = 0 := Fin.ext (by simp [e, finSumFinEquiv_apply_left])
  have hei : ∀ i : Fin m, e (Sum.inr i) = i.succ := fun i ↦
    Fin.ext (by simp [e, finSumFinEquiv_apply_right])
  have hes0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr he0.symm
  have hesi : ∀ i : Fin m, e.symm i.succ = Sum.inr i := fun i ↦
    e.symm_apply_eq.mpr (hei i).symm
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [Matrix.reindex_apply, hes0, hesi]

/-- Block multiplication formula for `headTailBlock`. -/
theorem headTailBlock_mul {m : ℕ} (a₁ a₂ : ℝ) (r₁ c₁ r₂ c₂ : Fin m → ℝ)
    (B₁ B₂ : Matrix (Fin m) (Fin m) ℝ) :
    headTailBlock a₁ r₁ c₁ B₁ * headTailBlock a₂ r₂ c₂ B₂ =
      headTailBlock (a₁ * a₂ + r₁ ⬝ᵥ c₂) (fun j ↦ a₁ * r₂ j + ∑ k, r₁ k * B₂ k j)
        (fun i ↦ c₁ i * a₂ + ∑ k, B₁ i k * c₂ k)
        (Matrix.of fun i j ↦ c₁ i * r₂ j + (B₁ * B₂) i j) := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct]

private lemma headTailBlock_lu_step_mul {m : ℕ} (d : ℝ) (u l : Fin m → ℝ)
    (Lhat Uhat : Matrix (Fin m) (Fin m) ℝ) :
    headTailBlock 1 0 l Lhat * headTailBlock d u 0 Uhat =
      headTailBlock 1 0 l 1 * headTailBlock 1 0 0 (Lhat * Uhat) *
        headTailBlock d u 0 1 := by
  rw [headTailBlock_mul, headTailBlock_mul, headTailBlock_mul]
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [dotProduct]

/-- Lower unitriangularity criterion for `headTailBlock`. -/
theorem headTailBlock_isLowerUnitriangular_iff {m : ℕ} (a : ℝ) (r c : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    (headTailBlock a r c B).IsLowerUnitriangular ↔ a = 1 ∧ r = 0 ∧ B.IsLowerUnitriangular := by
  rw [Matrix.isLowerUnitriangular_def]
  constructor
  · rintro ⟨htri, hdiag⟩
    refine ⟨by simpa using hdiag 0, ?_, ?_⟩
    · ext j
      have h0j : OrderDual.toDual j.succ < OrderDual.toDual (0 : Fin (m + 1)) := Fin.succ_pos j
      simpa using htri h0j
    · rw [Matrix.isLowerUnitriangular_def]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ by simpa using hdiag i.succ⟩
      have hij' : i < j := hij
      have hsucc : OrderDual.toDual j.succ < OrderDual.toDual i.succ :=
        Fin.succ_lt_succ_iff.mpr hij'
      simpa using htri hsucc
  · rintro ⟨rfl, rfl, hB⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : i < j := hij
      refine Fin.cases (fun hij'' ↦ ?_) (fun i hij'' ↦ ?_) i hij' <;>
        refine Fin.cases (fun hij''' ↦ ?_) (fun j hij''' ↦ ?_) j hij''
      · exact False.elim (lt_irrefl _ hij''')
      · simp
      · exact False.elim (Nat.not_lt_zero _ hij''')
      · simpa using hB.isLowerTriangular (Fin.succ_lt_succ_iff.mp hij''')
    · refine Fin.cases (by simp) (fun i ↦ by simp [hB.apply_diag i]) i

/-- Upper triangularity criterion for `headTailBlock`. -/
theorem headTailBlock_isUpperTriangular_iff {m : ℕ} (a : ℝ) (r c : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    (headTailBlock a r c B).IsUpperTriangular ↔ c = 0 ∧ B.IsUpperTriangular := by
  constructor
  · intro htri
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · ext i
      exact (headTailBlock_succ_zero a r c B i).symm.trans (htri (Fin.succ_pos i))
    · have hij' : j < i := hij
      exact (headTailBlock_succ_succ a r c B i j).symm.trans
        (htri (Fin.succ_lt_succ_iff.mpr hij'))
  · rintro ⟨rfl, hB⟩ i j hij
    have hij' : j < i := hij
    refine Fin.cases (fun hij'' ↦ ?_) (fun i hij'' ↦ ?_) i hij' <;>
      refine Fin.cases (fun hij''' ↦ ?_) (fun j hij''' ↦ ?_) j hij''
    · exact False.elim (lt_irrefl _ hij''')
    · exact False.elim (Nat.not_lt_zero _ hij''')
    · simp
    · simpa using hB (Fin.succ_lt_succ_iff.mp hij''')

/-- First-pivot Schur complement of `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` with multiplier
vector `l : Fin m → ℝ`. -/
def schurComplement0 {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (l : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ A i.succ j.succ - l i * A 0 j.succ

/-- Entrywise evaluation of `schurComplement0`. -/
theorem schurComplement0_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (l : Fin m → ℝ) (i j : Fin m) :
    schurComplement0 A l i j = A i.succ j.succ - l i * A 0 j.succ := by
  rfl

/-- Algebraic block factorization `A = L₁ * diagBlock 1 Ahat * U₁` whenever
`l i * A 0 0 = A i.succ 0`. -/
theorem headTailBlock_schur_factorization {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (l : Fin m → ℝ)
    (hl : ∀ i : Fin m, l i * A 0 0 = A i.succ 0) :
    A = headTailBlock 1 0 l 1 *
      headTailBlock 1 0 0 (schurComplement0 A l) *
      headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 1 := by
  rw [headTailBlock_mul, headTailBlock_mul]
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp [dotProduct]
  · simp
  · simp [hl i]
  · simp [schurComplement0_apply]

/-- Any multiplier vector `l ≤ 0` summing to `-1` preserves property `S_c` on the Schur
complement. -/
theorem isPropertySc_schurComplement0 {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A)
    {l : Fin m → ℝ} (hl_nonpos : ∀ i : Fin m, l i ≤ 0) (hl_sum : ∑ i : Fin m, l i = -1) :
    IsPropertySc (schurComplement0 A l) := by
  have hz : (schurComplement0 A l).IsZMatrix := by
    refine Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_
    rw [schurComplement0_apply]
    have h1 : A i.succ j.succ ≤ 0 :=
      hA.offDiag_nonpos (fun h ↦ hij (Fin.succ_injective _ h))
    have h2 : 0 ≤ l i * A 0 j.succ :=
      mul_nonneg_of_nonpos_of_nonpos (hl_nonpos i)
        (hA.offDiag_nonpos (Fin.succ_ne_zero j).symm)
    linarith
  have hcol : ∀ j : Fin m, ∑ i : Fin m, schurComplement0 A l i j = 0 := by
    intro j
    calc ∑ i : Fin m, (A i.succ j.succ - l i * A 0 j.succ)
        = (∑ i : Fin m, A i.succ j.succ) - (∑ i : Fin m, l i) * A 0 j.succ := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = A 0 j.succ + ∑ i : Fin m, A i.succ j.succ := by rw [hl_sum]; ring
      _ = ∑ i : Fin (m + 1), A i j.succ := (Fin.sum_univ_succ fun i ↦ A i j.succ).symm
      _ = 0 := hA.sum_col j.succ
  have hdiag : ∀ j : Fin m, 0 ≤ schurComplement0 A l j j := by
    intro j
    have h0 := hcol j
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ schurComplement0 A l i j)
      (Finset.mem_univ j)] at h0
    have hrest : ∑ i ∈ Finset.univ.erase j, schurComplement0 A l i j ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hz.offDiag_nonpos (Finset.mem_erase.mp hi).1
    linarith
  exact isPropertySc_iff.mpr ⟨hdiag, hz, hcol⟩

/-- Single-step `S_c` Schur-complement reduction when `A 0 0 > 0`
(`dipa_algorithm_revised_final.tex:289-308`). -/
theorem schur_step_of_isPropertySc_of_pos {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) (hpos : 0 < A 0 0) :
    let l : Fin m → ℝ := fun i ↦ A i.succ 0 / A 0 0
    (∀ i : Fin m, -1 ≤ l i ∧ l i ≤ 0) ∧
    (∑ i : Fin m, l i = -1) ∧
    IsPropertySc (schurComplement0 A l) ∧
    A = headTailBlock 1 0 l 1 *
      headTailBlock 1 0 0 (schurComplement0 A l) *
      headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 1 := by
  intro l
  have hl_bounds : ∀ i : Fin m, -1 ≤ l i ∧ l i ≤ 0 := by
    intro i
    have hle : A i.succ 0 ≤ 0 := hA.offDiag_nonpos (Fin.succ_ne_zero i)
    have habs : |A i.succ 0| ≤ A 0 0 := hA.abs_le_diag i.succ 0
    rw [abs_of_nonpos hle] at habs
    refine ⟨(le_div_iff₀ hpos).mpr (by linarith), div_nonpos_of_nonpos_of_nonneg hle hpos.le⟩
  have hl_sum : ∑ i : Fin m, l i = -1 := by
    have hcol0 : A 0 0 + ∑ i : Fin m, A i.succ 0 = 0 := by
      rw [← Fin.sum_univ_succ fun i ↦ A i 0]
      exact hA.sum_col 0
    calc ∑ i : Fin m, A i.succ 0 / A 0 0
        = (∑ i : Fin m, A i.succ 0) / A 0 0 := (Finset.sum_div _ _ _).symm
      _ = (-A 0 0) / A 0 0 := by congr 1; linarith
      _ = -1 := by field_simp [hpos.ne']
  exact ⟨hl_bounds, hl_sum, isPropertySc_schurComplement0 hA (fun i ↦ (hl_bounds i).2) hl_sum,
    headTailBlock_schur_factorization A l fun i ↦ by simp [l, div_mul_cancel₀ _ hpos.ne']⟩

/-- Single-step `S_c` Schur-complement reduction when `A 0 0 = 0` and dimension is `k + 2`
(`m = k + 1 ≥ 1`), implementing Theorem 1's explicit multiplier rule
`l = -e_2 = Pi.single 0 (-1)` (`dipa_algorithm_revised_final.tex:287-297`). -/
theorem schur_step_of_isPropertySc_of_zero {k : ℕ}
    {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hA : IsPropertySc A) (h0 : A 0 0 = 0) :
    let l : Fin (k + 1) → ℝ := Pi.single (0 : Fin (k + 1)) (-1)
    (∀ i : Fin (k + 1), -1 ≤ l i ∧ l i ≤ 0) ∧
    (∑ i : Fin (k + 1), l i = -1) ∧
    IsPropertySc (schurComplement0 A l) ∧
    A = headTailBlock 1 0 l 1 *
      headTailBlock 1 0 0 (schurComplement0 A l) *
      headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 1 := by
  intro l
  have hl_bounds : ∀ i : Fin (k + 1), -1 ≤ l i ∧ l i ≤ 0 := fun i ↦ by
    by_cases hi : i = 0 <;> simp [l, hi]
  have hl_sum : ∑ i : Fin (k + 1), l i = -1 := by simp [l]
  have hcol0 := hA.colZero_eq_zero_of_zero_zero h0
  exact ⟨hl_bounds, hl_sum, isPropertySc_schurComplement0 hA (fun i ↦ (hl_bounds i).2) hl_sum,
    headTailBlock_schur_factorization A l fun i ↦ by rw [h0, mul_zero, hcol0 i.succ]⟩

/-- Any multiplier vector `l ≤ 0` with `∑ i, l i ≥ -1` preserves `IsWeakPropertySc` on the
Schur complement. -/
theorem isWeakPropertySc_schurComplement0 {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsWeakPropertySc A)
    {l : Fin m → ℝ} (hl_nonpos : ∀ i : Fin m, l i ≤ 0) (hl_sum : -1 ≤ ∑ i : Fin m, l i) :
    IsWeakPropertySc (schurComplement0 A l) := by
  have hz : (schurComplement0 A l).IsZMatrix := by
    refine Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_
    rw [schurComplement0_apply]
    have h1 : A i.succ j.succ ≤ 0 :=
      hA.offDiag_nonpos (fun h ↦ hij (Fin.succ_injective _ h))
    have h2 : 0 ≤ l i * A 0 j.succ :=
      mul_nonneg_of_nonpos_of_nonpos (hl_nonpos i)
        (hA.offDiag_nonpos (Fin.succ_ne_zero j).symm)
    linarith
  have hcol : ∀ j : Fin m, 0 ≤ ∑ i : Fin m, schurComplement0 A l i j := by
    intro j
    have hA0j : A 0 j.succ ≤ 0 := hA.offDiag_nonpos (Fin.succ_ne_zero j).symm
    have hmul : A 0 j.succ ≤ -(∑ i : Fin m, l i) * A 0 j.succ := by
      have h2 : 0 ≤ (-1 - ∑ i : Fin m, l i) * A 0 j.succ :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) hA0j
      linarith
    have hsumj : 0 ≤ A 0 j.succ + ∑ i : Fin m, A i.succ j.succ := by
      rw [← Fin.sum_univ_succ fun i ↦ A i j.succ]
      exact hA.sum_col_nonneg j.succ
    calc 0 ≤ A 0 j.succ + ∑ i : Fin m, A i.succ j.succ := hsumj
      _ ≤ -(∑ i : Fin m, l i) * A 0 j.succ + ∑ i : Fin m, A i.succ j.succ := by linarith
      _ = (∑ i : Fin m, A i.succ j.succ) - (∑ i : Fin m, l i) * A 0 j.succ := by ring
      _ = ∑ i : Fin m, (A i.succ j.succ - l i * A 0 j.succ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have hdiag : ∀ j : Fin m, 0 ≤ schurComplement0 A l j j := by
    intro j
    have h0 := hcol j
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ schurComplement0 A l i j)
      (Finset.mem_univ j)] at h0
    have hrest : ∑ i ∈ Finset.univ.erase j, schurComplement0 A l i j ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hz.offDiag_nonpos (Finset.mem_erase.mp hi).1
    linarith
  exact isWeakPropertySc_iff.mpr ⟨hdiag, hz, hcol⟩

/-- Single-step `IsWeakPropertySc` Schur-complement reduction when `A 0 0 > 0`. -/
theorem schur_step_of_isWeakPropertySc_of_pos {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsWeakPropertySc A) (hpos : 0 < A 0 0) :
    let l : Fin m → ℝ := fun i ↦ A i.succ 0 / A 0 0
    (∀ i : Fin m, -1 ≤ l i ∧ l i ≤ 0) ∧
    (-1 ≤ ∑ i : Fin m, l i ∧ ∑ i : Fin m, l i ≤ 0) ∧
    IsWeakPropertySc (schurComplement0 A l) ∧
    A = headTailBlock 1 0 l 1 *
      headTailBlock 1 0 0 (schurComplement0 A l) *
      headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 1 := by
  intro l
  have hl_bounds : ∀ i : Fin m, -1 ≤ l i ∧ l i ≤ 0 := by
    intro i
    have hle : A i.succ 0 ≤ 0 := hA.offDiag_nonpos (Fin.succ_ne_zero i)
    have habs : |A i.succ 0| ≤ A 0 0 := hA.abs_colZero_le_diag i.succ
    rw [abs_of_nonpos hle] at habs
    refine ⟨(le_div_iff₀ hpos).mpr (by linarith), div_nonpos_of_nonpos_of_nonneg hle hpos.le⟩
  have hl_sum : -1 ≤ ∑ i : Fin m, l i ∧ ∑ i : Fin m, l i ≤ 0 := by
    have hcol0 : 0 ≤ A 0 0 + ∑ i : Fin m, A i.succ 0 := by
      rw [← Fin.sum_univ_succ fun i ↦ A i 0]
      exact hA.sum_col_nonneg 0
    have hle0 : ∑ i : Fin m, A i.succ 0 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hA.offDiag_nonpos (Fin.succ_ne_zero i)
    rw [show ∑ i : Fin m, l i = (∑ i : Fin m, A i.succ 0) / A 0 0 from
      (Finset.sum_div _ _ _).symm]
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), div_nonpos_of_nonpos_of_nonneg hle0 hpos.le⟩
  exact ⟨hl_bounds, hl_sum,
    isWeakPropertySc_schurComplement0 hA (fun i ↦ (hl_bounds i).2) hl_sum.1,
    headTailBlock_schur_factorization A l fun i ↦ by simp [l, div_mul_cancel₀ _ hpos.ne']⟩

/-- Naive zero-pivot Gaussian elimination step (`l = 0` when `A 0 0 = 0`, without Theorem 1's
`l = -e_2` rule) preserves `IsWeakPropertySc`. -/
theorem schur_step_of_isWeakPropertySc_of_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsWeakPropertySc A) (h0 : A 0 0 = 0) :
    IsWeakPropertySc (schurComplement0 A 0) ∧
    A = headTailBlock 1 0 (0 : Fin m → ℝ) 1 *
      headTailBlock 1 0 0 (schurComplement0 A 0) *
      headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 1 := by
  have hcol0 := hA.col_eq_zero_of_diag_eq_zero h0
  exact ⟨isWeakPropertySc_schurComplement0 hA (l := (0 : Fin m → ℝ)) (fun _ ↦ le_rfl) (by simp),
    headTailBlock_schur_factorization A 0 fun i ↦ by simp [hcol0 i.succ]⟩

end BlockSchurStep

section TheoremOneAndCorollaries

/-- Active Schur complement on indices `≥ k` after `k` steps of unit-lower LU elimination
`A = L * U` on `Fin (m + 1)`. -/
def activeSchurBlock {m : ℕ} (A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) :
    Matrix {x : Fin (m + 1) // k ≤ x} {x : Fin (m + 1) // k ≤ x} ℝ :=
  Matrix.of fun i j ↦
    A i.1 j.1 - ∑ r : Fin (m + 1), if r < k then L i.1 r * U r j.1 else 0

/-- Entrywise evaluation of `activeSchurBlock`. -/
theorem activeSchurBlock_apply {m : ℕ} (A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) (i j : {x : Fin (m + 1) // k ≤ x}) :
    activeSchurBlock A L U k i j =
      A i.1 j.1 - ∑ r : Fin (m + 1), if r < k then L i.1 r * U r j.1 else 0 := by
  rfl

private lemma activeSchurBlock_apply_col {m : ℕ}
    {A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hLU : IsUnitLowerUpperFactor A L U)
    (k i : Fin (m + 1)) (hi : k ≤ i) :
    activeSchurBlock A L U k ⟨i, hi⟩ ⟨k, le_rfl⟩ = L i k * U k k := by
  obtain ⟨_, hU, hmul⟩ := isUnitLowerUpperFactor_iff.mp hLU
  rw [activeSchurBlock_apply, hmul, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hrk
    rcases lt_or_gt_of_ne hrk with hr_lt | hr_gt
    · simp [hr_lt]
    · simp [not_lt_of_ge hr_gt.le, hU hr_gt]
  · intro hk_mem
    exact False.elim (hk_mem (Finset.mem_univ k))

private lemma activeSchurBlock_zero_isPropertySc {m : ℕ}
    {A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) :
    IsPropertySc (activeSchurBlock A L U 0) := by
  let e : Fin (m + 1) ≃ {x : Fin (m + 1) // (0 : Fin (m + 1)) ≤ x} :=
    { toFun := fun i ↦ ⟨i, Nat.zero_le i.1⟩
      invFun := fun i ↦ i.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (isPropertySc_submatrix_equiv e).mp ?_
  have heq : (activeSchurBlock A L U 0).submatrix e e = A := by
    ext i j
    simp [e, activeSchurBlock_apply]
  rw [heq]
  exact hA

private lemma activeSchurBlock_succ_isPropertySc {k : ℕ}
    {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    {l : Fin (k + 1) → ℝ} {Lhat Uhat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (k0 : Fin (k + 1))
    (hhat : IsPropertySc (activeSchurBlock (schurComplement0 A l) Lhat Uhat k0)) :
    IsPropertySc
      (activeSchurBlock A (headTailBlock 1 0 l Lhat)
        (headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 Uhat) k0.succ) := by
  let L := headTailBlock 1 0 l Lhat
  let U := headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 Uhat
  have hx0 : ∀ x : {x : Fin (k + 2) // k0.succ ≤ x}, x.1 ≠ 0 :=
    fun x ↦ (lt_of_lt_of_le (Fin.succ_pos k0) x.2).ne'
  let e : {y : Fin (k + 1) // k0 ≤ y} ≃ {x : Fin (k + 2) // k0.succ ≤ x} :=
    { toFun := fun y ↦ ⟨y.1.succ, Fin.succ_le_succ_iff.mpr y.2⟩
      invFun := fun x ↦ ⟨x.1.pred (hx0 x), (Fin.le_pred_iff (hx0 x)).mpr x.2⟩
      left_inv := fun y ↦ Subtype.ext (@Fin.pred_succ _ y.1 (Fin.succ_ne_zero y.1))
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 (hx0 x)) }
  refine (isPropertySc_submatrix_equiv e).mp ?_
  change IsPropertySc ((activeSchurBlock A L U k0.succ).submatrix e e)
  have heq : (activeSchurBlock A L U k0.succ).submatrix e e =
      activeSchurBlock (schurComplement0 A l) Lhat Uhat k0 := by
    ext i j
    rw [Matrix.submatrix_apply, activeSchurBlock_apply, activeSchurBlock_apply,
      schurComplement0_apply]
    have hsum :
        (∑ r : Fin (k + 2), if r < k0.succ then L (e i).1 r * U r (e j).1 else 0) =
          l i.1 * A 0 j.1.succ +
            ∑ r : Fin (k + 1), if r < k0 then Lhat i.1 r * Uhat r j.1 else 0 := by
      simp [e, Fin.sum_univ_succ, Fin.succ_pos, L, U]
    have hei : (e i).1 = i.1.succ := rfl
    have hej : (e j).1 = j.1.succ := rfl
    rw [hsum, hei, hej]
    ring
  rw [heq]
  exact hhat

private lemma exists_lu_with_activeSchur_of_isPropertySc :
    ∀ {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}, IsPropertySc A →
      ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        IsUnitLowerUpperFactor A L U ∧
        (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
        (Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1) ∧
        U (Fin.last m) (Fin.last m) = 0 ∧
        (∀ i, 0 ≤ U i i) ∧
        U.IsZMatrix ∧
        (∀ k : Fin (m + 1), IsPropertySc (activeSchurBlock A L U k))
  | 0, A, hA => by
    refine ⟨1, 0, ?_, fun i j hij ↦ False.elim (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])),
      by ext i; fin_cases i; simp, rfl, fun _ ↦ le_rfl, Matrix.isZMatrix_zero, fun k ↦ ?_⟩
    · rw [isUnitLowerUpperFactor_iff]
      refine ⟨Matrix.isLowerUnitriangular_one, Matrix.blockTriangular_zero, ?_⟩
      ext i j
      fin_cases i; fin_cases j
      simpa using hA.sum_col 0
    · fin_cases k
      exact activeSchurBlock_zero_isPropertySc hA
  | k + 1, A, hA => by
    have hstep : ∃ l : Fin (k + 1) → ℝ,
        (∀ i, -1 ≤ l i ∧ l i ≤ 0) ∧ (∑ i, l i = -1) ∧
        IsPropertySc (schurComplement0 A l) ∧
        A = headTailBlock 1 0 l 1 * headTailBlock 1 0 0 (schurComplement0 A l) *
          headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 1 := by
      rcases eq_or_lt_of_le (hA.diag_nonneg 0) with h0 | hpos
      · exact ⟨_, schur_step_of_isPropertySc_of_zero hA h0.symm⟩
      · exact ⟨_, schur_step_of_isPropertySc_of_pos hA hpos⟩
    obtain ⟨l, hl_bounds, hl_sum, hAhat, hfac⟩ := hstep
    obtain ⟨Lhat, Uhat, hLUhat, hLhat_bounds, hLhat_sum, hUhat_last, hUhat_diag, hUhat_Z, hShat⟩ :=
      exists_lu_with_activeSchur_of_isPropertySc hAhat
    obtain ⟨hLhat1, hUhat1, hmulhat⟩ := isUnitLowerUpperFactor_iff.mp hLUhat
    let u : Fin (k + 1) → ℝ := fun j ↦ A 0 j.succ
    let L : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := headTailBlock 1 0 l Lhat
    let U : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := headTailBlock (A 0 0) u 0 Uhat
    refine ⟨L, U, ?_, ?_, ?_, ?_, fun i ↦ Fin.cases (hA.diag_nonneg 0) hUhat_diag i, ?_, ?_⟩
    · rw [isUnitLowerUpperFactor_iff]
      refine ⟨(headTailBlock_isLowerUnitriangular_iff _ _ _ _).mpr ⟨rfl, rfl, hLhat1⟩,
        (headTailBlock_isUpperTriangular_iff _ _ _ _).mpr ⟨rfl, hUhat1⟩, ?_⟩
      rw [headTailBlock_lu_step_mul, ← hmulhat, ← hfac]
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij
      · exact False.elim (hij rfl)
      · simp [L]
      · exact hl_bounds i
      · exact hLhat_bounds i j fun h ↦ hij (congrArg Fin.succ h)
    · ext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hl_sum, Fin.last_pos.ne]
      · have hj' : (Lᵀ *ᵥ 1) j.succ = (Lhatᵀ *ᵥ 1) j := by
          simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        rw [hj', hLhat_sum, ← Fin.succ_last k]
        by_cases hjk : j = Fin.last k
        · subst hjk; simp
        · simp [hjk]
    · rw [← Fin.succ_last k]
      exact (headTailBlock_succ_succ (A 0 0) u 0 Uhat (Fin.last k) (Fin.last k)).trans hUhat_last
    · refine Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_
      revert hij
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij
      · exact False.elim (hij rfl)
      · exact hA.offDiag_nonpos (Fin.succ_ne_zero j).symm
      · simp [U]
      · exact hUhat_Z.offDiag_nonpos fun h ↦ hij (congrArg Fin.succ h)
    · intro k0
      refine Fin.cases (activeSchurBlock_zero_isPropertySc hA) (fun k0' ↦ ?_) k0
      dsimp only [L, U, u]
      exact activeSchurBlock_succ_isPropertySc k0' (hShat k0')

/-- Main inductive LU factorization theorem for `IsPropertySc` on `Fin (m + 1)`: produces
`IsUnitLowerUpperFactor A L U` together with off-diagonal `L` bounds in `[-1, 0]`,
`Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1`, `U (Fin.last m) (Fin.last m) = 0`, `0 ≤ U i i`, and
`U.IsZMatrix`. -/
theorem exists_lu_with_props_of_isPropertySc {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) :
    ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsUnitLowerUpperFactor A L U ∧
      (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
      (Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1) ∧
      U (Fin.last m) (Fin.last m) = 0 ∧
      (∀ i, 0 ≤ U i i) ∧
      U.IsZMatrix := by
  obtain ⟨L, U, hLU, hbounds, hsum, hlast, hdiag, hZ, _⟩ :=
    exists_lu_with_activeSchur_of_isPropertySc hA
  exact ⟨L, U, hLU, hbounds, hsum, hlast, hdiag, hZ⟩

/-- Theorem 1 (`dipa_algorithm_revised_final.tex:283-284`), `Fin n` version: every `n × n`
property-`S_c` matrix admits a unit-lower-triangular LU factorization with off-diagonal `L` entries
in `[-1, 0]`, nonnegative `U` diagonal, Z-matrix `U`, and vanishing last diagonal entry
`U_{n,n} = 0` (expressed for all `n` via `(∀ j : Fin n, j ≤ i) → U i i = 0`). -/
theorem theorem1_lu_exists_of_isPropertySc_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPropertySc A) :
    ∃ L U : Matrix (Fin n) (Fin n) ℝ,
      IsUnitLowerUpperFactor A L U ∧
      (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
      (∀ i, 0 ≤ U i i) ∧
      U.IsZMatrix ∧
      (∀ i : Fin n, (∀ j : Fin n, j ≤ i) → U i i = 0) := by
  cases n with
  | zero =>
    refine ⟨1, 0, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Matrix.isZMatrix_zero,
      fun i ↦ Fin.elim0 i⟩
    rw [isUnitLowerUpperFactor_iff]
    exact ⟨Matrix.isLowerUnitriangular_one, Matrix.blockTriangular_zero,
      by ext i; exact Fin.elim0 i⟩
  | succ m =>
    obtain ⟨L, U, hLU, hLbounds, _, hUlast, hUdiag, hUZ⟩ :=
      exists_lu_with_props_of_isPropertySc hA
    refine ⟨L, U, hLU, hLbounds, hUdiag, hUZ, fun i hi ↦ ?_⟩
    rw [le_antisymm (Fin.le_last i) (hi (Fin.last m))]
    exact hUlast

/-- Theorem 1 (`dipa_algorithm_revised_final.tex:283-284`), general `[Fintype ι] [LinearOrder ι]`
version via `Fintype.orderIsoFinOfCardEq`, including the vanishing maximum-index diagonal entry
`U_{n,n} = 0`. -/
theorem theorem1_lu_exists_of_isPropertySc {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : IsPropertySc A) :
    ∃ L U : Matrix ι ι ℝ,
      IsUnitLowerUpperFactor A L U ∧
      (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
      (∀ i, 0 ≤ U i i) ∧
      U.IsZMatrix ∧
      (∀ i : ι, (∀ j : ι, j ≤ i) → U i i = 0) := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have hA' : IsPropertySc (A.submatrix e e) := (isPropertySc_submatrix_equiv e.toEquiv).mpr hA
  obtain ⟨L', U', hLU', hLbounds', hUdiag', hUZ', hUlast'⟩ :=
    theorem1_lu_exists_of_isPropertySc_fin hA'
  have hsubA : (A.submatrix e e).submatrix e.symm e.symm = A := by ext i j; simp
  refine ⟨L'.submatrix e.symm e.symm, U'.submatrix e.symm e.symm, ?_,
    fun i j hij ↦ hLbounds' (e.symm i) (e.symm j) (fun h ↦ hij (e.symm.injective h)),
    fun i ↦ hUdiag' (e.symm i), hUZ'.submatrix_of_injective e.symm.injective, fun i hi ↦ ?_⟩
  · simpa only [hsubA] using hLU'.submatrix_orderIso e.symm
  · exact hUlast' (e.symm i) fun j ↦ e.le_symm_apply.mpr (hi (e j))

/-- Theorem 1 (`dipa_algorithm_revised_final.tex:283-284`), last-diagonal formulation on
`Fin (m + 1)`: every property-`S_c` matrix admits an `S_c`-preserving unit-lower-triangular LU
factorization satisfying `U (Fin.last m) (Fin.last m) = 0`. -/
theorem theorem1_lu_last_diag_eq_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) :
    ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsUnitLowerUpperFactor A L U ∧ U (Fin.last m) (Fin.last m) = 0 := by
  obtain ⟨L, U, hLU, _, _, hlast, _, _⟩ := exists_lu_with_props_of_isPropertySc hA
  exact ⟨L, U, hLU, hlast⟩

/-- Corollary 1 (`dipa_algorithm_revised_final.tex:314-316`): for the `S_c`-preserving
unit-lower-triangular LU factorization on `Fin (m + 1)`, `Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1`
holds unconditionally without any rank assumption. -/
theorem corollary1_lu_col_sum_eq_eLast {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) :
    ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsUnitLowerUpperFactor A L U ∧ Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1 := by
  obtain ⟨L, U, hLU, _, hsum, _, _, _⟩ := exists_lu_with_props_of_isPropertySc hA
  exact ⟨L, U, hLU, hsum⟩

/-- Corollary 2 (`dipa_algorithm_revised_final.tex:320-323`), entry-bounds formulation: for
every property-`S_c` matrix on `Fin (m + 1)`, there is a unit-lower-triangular LU factorization
whose strictly off-diagonal `L` entries satisfy `-1 ≤ L i j ≤ 0`. -/
theorem corollary2_lu_lower_entries_bounds {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) :
    ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsUnitLowerUpperFactor A L U ∧ ∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0 := by
  obtain ⟨L, U, hLU, hbounds, _, _, _, _⟩ := exists_lu_with_props_of_isPropertySc hA
  exact ⟨L, U, hLU, hbounds⟩

/-- Corollary 2 (`dipa_algorithm_revised_final.tex:320-323`), full pivot-dominance and
multiplier-bounds formulation: on `Fin (m + 1)`, every property-`S_c` matrix admits an
`S_c`-preserving unit-lower-triangular LU factorization `A = L * U` such that every active Schur
complement `S = activeSchurBlock A L U k` retains property `S_c`, every entry being eliminated at
step `k` (`S ⟨i, hi⟩ ⟨k, le_rfl⟩ = L i k * U k k`) has magnitude at most the `k`-th pivot
`S ⟨k, le_rfl⟩ ⟨k, le_rfl⟩ = U k k` (via `IsPropertySc.abs_le_diag`), and `-1 ≤ L i j ≤ 0` for
all `i ≠ j`. -/
theorem corollary2_lu_pivot_dominance_and_lower_bounds {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) :
    ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsUnitLowerUpperFactor A L U ∧
      (∀ k : Fin (m + 1),
        IsPropertySc (activeSchurBlock A L U k) ∧
        (∀ (i : Fin (m + 1)) (hi : k ≤ i),
          |activeSchurBlock A L U k ⟨i, hi⟩ ⟨k, le_rfl⟩| ≤
            activeSchurBlock A L U k ⟨k, le_rfl⟩ ⟨k, le_rfl⟩ ∧
          activeSchurBlock A L U k ⟨k, le_rfl⟩ ⟨k, le_rfl⟩ = U k k ∧
          activeSchurBlock A L U k ⟨i, hi⟩ ⟨k, le_rfl⟩ = L i k * U k k)) ∧
      (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) := by
  obtain ⟨L, U, hLU, hbounds, _, _, _, _, hS⟩ :=
    exists_lu_with_activeSchur_of_isPropertySc hA
  refine ⟨L, U, hLU, fun k ↦ ⟨hS k, fun i hi ↦ ⟨(hS k).abs_le_diag ⟨i, hi⟩ ⟨k, le_rfl⟩, ?_,
    activeSchurBlock_apply_col hLU k i hi⟩⟩, hbounds⟩
  rw [activeSchurBlock_apply_col hLU k k le_rfl,
    (isUnitLowerUpperFactor_iff.mp hLU).1.apply_diag k, one_mul]

end TheoremOneAndCorollaries

section UnpatchedGEAndUniqueness

/-- Gaussian elimination without Theorem 1's `l = -e_2` zero-pivot rule (setting `l = 0` at zero
pivots) produces a unit-lower LU factorization for every `IsWeakPropertySc` matrix, with
off-diagonal `L` entries in `[-1, 0]`, nonnegative `U` diagonal, and Z-matrix `U`. -/
theorem exists_ge_lu_of_isWeakPropertySc :
    ∀ {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}, IsWeakPropertySc A →
      ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        IsUnitLowerUpperFactor A L U ∧
        (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
        (∀ i, 0 ≤ U i i) ∧
        U.IsZMatrix
  | 0, A, hA => by
    refine ⟨1, A, ?_, fun i j hij ↦ False.elim (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])),
      hA.diag_nonneg, (isWeakPropertySc_iff.mp hA).2.1⟩
    rw [isUnitLowerUpperFactor_iff]
    exact ⟨Matrix.isLowerUnitriangular_one,
      fun i j hij ↦ by rw [Fin.eq_zero i, Fin.eq_zero j] at hij; exact False.elim (lt_irrefl _ hij),
      (one_mul A).symm⟩
  | k + 1, A, hA => by
    have hstep : ∃ l : Fin (k + 1) → ℝ,
        (∀ i, -1 ≤ l i ∧ l i ≤ 0) ∧ IsWeakPropertySc (schurComplement0 A l) ∧
        A = headTailBlock 1 0 l 1 * headTailBlock 1 0 0 (schurComplement0 A l) *
          headTailBlock (A 0 0) (fun j ↦ A 0 j.succ) 0 1 := by
      rcases eq_or_lt_of_le (hA.diag_nonneg 0) with h0 | hpos
      · obtain ⟨hsc, hfac⟩ := schur_step_of_isWeakPropertySc_of_zero hA h0.symm
        exact ⟨0, fun _ ↦ ⟨by norm_num, le_rfl⟩, hsc, hfac⟩
      · obtain ⟨hl_bounds, _, hsc, hfac⟩ := schur_step_of_isWeakPropertySc_of_pos hA hpos
        exact ⟨_, hl_bounds, hsc, hfac⟩
    obtain ⟨l, hl_bounds, hAhat, hfac⟩ := hstep
    obtain ⟨Lhat, Uhat, hLUhat, hLhat_bounds, hUhat_diag, hUhat_Z⟩ :=
      exists_ge_lu_of_isWeakPropertySc hAhat
    obtain ⟨hLhat1, hUhat1, hmulhat⟩ := isUnitLowerUpperFactor_iff.mp hLUhat
    let u : Fin (k + 1) → ℝ := fun j ↦ A 0 j.succ
    let L : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := headTailBlock 1 0 l Lhat
    let U : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := headTailBlock (A 0 0) u 0 Uhat
    refine ⟨L, U, ?_, ?_, fun i ↦ Fin.cases (hA.diag_nonneg 0) hUhat_diag i, ?_⟩
    · rw [isUnitLowerUpperFactor_iff]
      refine ⟨(headTailBlock_isLowerUnitriangular_iff _ _ _ _).mpr ⟨rfl, rfl, hLhat1⟩,
        (headTailBlock_isUpperTriangular_iff _ _ _ _).mpr ⟨rfl, hUhat1⟩, ?_⟩
      rw [headTailBlock_lu_step_mul, ← hmulhat, ← hfac]
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij
      · exact False.elim (hij rfl)
      · simp [L]
      · exact hl_bounds i
      · exact hLhat_bounds i j fun h ↦ hij (congrArg Fin.succ h)
    · refine Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_
      revert hij
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij
      · exact False.elim (hij rfl)
      · exact hA.offDiag_nonpos (Fin.succ_ne_zero j).symm
      · simp [U]
      · exact hUhat_Z.offDiag_nonpos fun h ↦ hij (congrArg Fin.succ h)

/-- Leading principal submatrices commute with `L * U` multiplication whenever `L` is lower
triangular. -/
theorem submatrix_castLE_mul_of_isLowerTriangular {n k : ℕ} (hk : k ≤ n)
    {L U : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular) :
    (L * U).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) *
        U.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  let f : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  ext i j
  change ∑ y : Fin n, L (f i) y * U y (f j) = ∑ x : Fin k, L (f i) (f x) * U (f x) (f j)
  have hzero : ∀ y ∈ Finset.univ, y ∉ Finset.univ.map f → L (f i) y * U y (f j) = 0 := by
    intro y _ hy
    have hle : k ≤ y.1 := by
      by_contra hlt
      push Not at hlt
      exact hy (Finset.mem_map.mpr ⟨⟨y.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hlt : f i < y := Nat.lt_of_lt_of_le i.2 hle
    have hL0 : L (f i) y = 0 := hL (show OrderDual.toDual y < OrderDual.toDual (f i) from hlt)
    rw [hL0, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) hzero, Finset.sum_map]

/-- Determinant of every leading `k × k` principal submatrix of `A = L * U` equals the product of
the first `k` diagonal entries of `U`. -/
theorem det_submatrix_castLE_of_isUnitLowerUpperFactor {n k : ℕ} (hk : k ≤ n)
    {A L U : Matrix (Fin n) (Fin n) ℝ} (hLU : IsUnitLowerUpperFactor A L U) :
    (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      ∏ x : Fin k, U (Fin.castLE hk x) (Fin.castLE hk x) := by
  obtain ⟨hL, hU, hmul⟩ := isUnitLowerUpperFactor_iff.mp hLU
  rw [hmul, submatrix_castLE_mul_of_isLowerTriangular hk hL.isLowerTriangular, Matrix.det_mul]
  have hLsub : (L.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsLowerUnitriangular := by
    rw [Matrix.isLowerUnitriangular_def]
    exact ⟨fun i j hij ↦ hL.isLowerTriangular (show Fin.castLE hk i < Fin.castLE hk j from hij),
      fun i ↦ hL.apply_diag _⟩
  have hUsub : (U.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsUpperTriangular :=
    fun i j hij ↦ hU (show Fin.castLE hk j < Fin.castLE hk i from hij)
  rw [hLsub.det_eq_one, one_mul, Matrix.det_of_isUpperTriangular hUsub]
  rfl

/-- For any `IsUnitLowerUpperFactor A L U` on `Fin (m + 1)`, nonvanishing of the first `m`
diagonal entries of `U` is equivalent to nonvanishing of all proper leading principal minors of
`A`. -/
theorem forall_diag_lt_last_ne_zero_iff_forall_leadingMinor_ne_zero {m : ℕ}
    {A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hLU : IsUnitLowerUpperFactor A L U) :
    (∀ i < Fin.last m, U i i ≠ 0) ↔
      ∀ (k : ℕ) (hk : k ≤ m),
        (A.submatrix (Fin.castLE (Nat.le_succ_of_le hk))
          (Fin.castLE (Nat.le_succ_of_le hk))).det ≠ 0 := by
  constructor
  · intro hU k hk
    rw [det_submatrix_castLE_of_isUnitLowerUpperFactor (Nat.le_succ_of_le hk) hLU,
      Finset.prod_ne_zero_iff]
    intro x _
    exact hU _ (Nat.lt_of_lt_of_le x.2 hk)
  · intro hdet i hi
    have hik : i.1 + 1 ≤ m := Nat.succ_le_of_lt hi
    have h := hdet (i.1 + 1) hik
    rw [det_submatrix_castLE_of_isUnitLowerUpperFactor (Nat.le_succ_of_le hik) hLU,
      Finset.prod_ne_zero_iff] at h
    have hi_eq : Fin.castLE (Nat.le_succ_of_le hik) (Fin.last i.1) = i := Fin.ext rfl
    simpa [hi_eq] using h (Fin.last i.1) (Finset.mem_univ _)

/-- Uniqueness of `IsUnitLowerUpperFactor` on `Fin (m + 1)` whenever `∀ i < Fin.last m, U i i ≠ 0`.
-/
theorem eq_of_isUnitLowerUpperFactor_of_diag_lt_last_ne_zero {m : ℕ}
    {A L U L' U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hLU : IsUnitLowerUpperFactor A L U) (hLU' : IsUnitLowerUpperFactor A L' U')
    (hUdiag : ∀ i < Fin.last m, U i i ≠ 0) : L = L' ∧ U = U' := by
  obtain ⟨hL1, hU1, hmul⟩ := isUnitLowerUpperFactor_iff.mp hLU
  obtain ⟨hL'1, hU'1, hmul'⟩ := isUnitLowerUpperFactor_iff.mp hLU'
  let g' : GL (Fin (m + 1)) ℝ := hL'1.toGL
  have hg'_mem : g' ∈ Matrix.lowerUnitriangularGroup (Fin (m + 1)) ℝ :=
    Matrix.LowerUnitriangularGroup.toGL_mem_lowerUnitriangularGroup hL'1
  let L'inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    ((g'⁻¹ : GL (Fin (m + 1)) ℝ) : Matrix _ _ ℝ)
  have hL'inv_unitri : L'inv.IsLowerUnitriangular :=
    Matrix.LowerUnitriangularGroup.isLowerUnitriangular ⟨g'⁻¹, inv_mem hg'_mem⟩
  have hL'inv_mul : L'inv * L' = 1 := by
    calc L'inv * L' = ((g'⁻¹ * g' : GL (Fin (m + 1)) ℝ) : Matrix _ _ ℝ) := by
          rw [Units.val_mul, hL'1.coe_toGL]
      _ = 1 := by simp
  have hL'_mul_inv : L' * L'inv = 1 := by
    calc L' * L'inv = ((g' * g'⁻¹ : GL (Fin (m + 1)) ℝ) : Matrix _ _ ℝ) := by
          rw [Units.val_mul, hL'1.coe_toGL]
      _ = 1 := by simp
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := L'inv * L
  have hM_unitri : M.IsLowerUnitriangular := hL'inv_unitri.mul hL1
  have hMU : M * U = U' := by
    calc M * U = L'inv * (L * U) := Matrix.mul_assoc L'inv L U
      _ = L'inv * (L' * U') := by rw [← hmul, hmul']
      _ = (L'inv * L') * U' := (Matrix.mul_assoc L'inv L' U').symm
      _ = U' := by rw [hL'inv_mul, one_mul]
  have hM_lt : ∀ (i : Fin (m + 1)) (n : ℕ) (hn : n < i.1), M i ⟨n, lt_trans hn i.2⟩ = 0 := by
    intro i n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let j : Fin (m + 1) := ⟨n, lt_trans hn i.2⟩
      have hji : j < i := hn
      have hj_last : j < Fin.last m := lt_of_lt_of_le hji (Fin.le_last i)
      have hMU_ij : (M * U) i j = M i j * U j j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with hkj_lt | hkj_gt
          · rw [ih k.1 hkj_lt (lt_trans hkj_lt hn), zero_mul]
          · rw [hU1 hkj_gt, mul_zero]
        · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
      have hmul0 : M i j * U j j = 0 := by rw [← hMU_ij, hMU, hU'1 hji]
      exact (mul_eq_zero.mp hmul0).resolve_right (hUdiag j hj_last)
  have hM_eq_one : M = 1 :=
    hM_unitri.ext Matrix.isLowerUnitriangular_one fun i j hij ↦ by
      rw [Matrix.one_apply_ne (ne_of_gt hij)]
      exact hM_lt i j.1 hij
  have hL_eq : L = L' := by
    calc L = 1 * L := (one_mul L).symm
      _ = (L' * L'inv) * L := by rw [hL'_mul_inv]
      _ = L' * M := Matrix.mul_assoc L' L'inv L
      _ = L' := by rw [hM_eq_one, mul_one]
  refine ⟨hL_eq, ?_⟩
  calc U = 1 * U := (one_mul U).symm
    _ = M * U := by rw [hM_eq_one]
    _ = U' := hMU

/-- Uniqueness of `IsUnitLowerUpperFactor` on `Fin (m + 1)` whenever all proper leading principal
minors of `A` are nonzero. -/
theorem eq_of_isUnitLowerUpperFactor_of_leadingMinors_ne_zero {m : ℕ}
    {A L U L' U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hLU : IsUnitLowerUpperFactor A L U) (hLU' : IsUnitLowerUpperFactor A L' U')
    (hdet : ∀ (k : ℕ) (hk : k ≤ m),
      (A.submatrix (Fin.castLE (Nat.le_succ_of_le hk))
        (Fin.castLE (Nat.le_succ_of_le hk))).det ≠ 0) :
    L = L' ∧ U = U' :=
  eq_of_isUnitLowerUpperFactor_of_diag_lt_last_ne_zero hLU hLU'
    ((forall_diag_lt_last_ne_zero_iff_forall_leadingMinor_ne_zero hLU).mpr hdet)

/-- Automatic Theorem 1 (`U_{n,n} = 0`), Corollary 1, and Corollary 2 properties for ANY
`IsUnitLowerUpperFactor A L U` of an `S_c` matrix when all proper leading pivots `U i i`
(`i < Fin.last m`) are nonzero. -/
theorem lu_props_of_isPropertySc_of_diag_lt_last_ne_zero {m : ℕ}
    {A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A)
    (hLU : IsUnitLowerUpperFactor A L U) (hUdiag : ∀ i < Fin.last m, U i i ≠ 0) :
    (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
    (Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1) ∧
    U (Fin.last m) (Fin.last m) = 0 ∧
    (∀ i, 0 ≤ U i i) ∧
    U.IsZMatrix := by
  obtain ⟨L₀, U₀, hLU₀, hbounds, hsum, hlast, hdiag, hZ⟩ :=
    exists_lu_with_props_of_isPropertySc hA
  obtain ⟨rfl, rfl⟩ := eq_of_isUnitLowerUpperFactor_of_diag_lt_last_ne_zero hLU hLU₀ hUdiag
  exact ⟨hbounds, hsum, hlast, hdiag, hZ⟩

/-- Automatic Theorem 1 (`U_{n,n} = 0`), Corollary 1, and Corollary 2 properties for ANY
`IsUnitLowerUpperFactor A L U` of an `S_c` matrix when all proper leading principal minors of `A`
are nonzero. -/
theorem lu_props_of_isPropertySc_of_leadingMinors_ne_zero {m : ℕ}
    {A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A)
    (hLU : IsUnitLowerUpperFactor A L U)
    (hdet : ∀ (k : ℕ) (hk : k ≤ m),
      (A.submatrix (Fin.castLE (Nat.le_succ_of_le hk))
        (Fin.castLE (Nat.le_succ_of_le hk))).det ≠ 0) :
    (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
    (Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1) ∧
    U (Fin.last m) (Fin.last m) = 0 ∧
    (∀ i, 0 ≤ U i i) ∧
    U.IsZMatrix :=
  lu_props_of_isPropertySc_of_diag_lt_last_ne_zero hA hLU
    ((forall_diag_lt_last_ne_zero_iff_forall_leadingMinor_ne_zero hLU).mpr hdet)

/-- Concrete `2 × 2` rank-`(N - 1)` property-`S_c` example (`A = !![0, -1; 0, 1]`) with
`A 0 0 = 0` and nonzero first row (`A 0 1 ≠ 0`), showing why Theorem 1 explicitly prescribes the
multiplier `l = -e_2` at zero pivots (`dipa_algorithm_revised_final.tex:287-297`, formalized in
`schur_step_of_isPropertySc_of_zero`): naive skipping (`l = 0`, yielding `L = 1, U = A` and
preserving only `IsWeakPropertySc`) fails to enforce `U (Fin.last 1) (Fin.last 1) = 0` and
`Lᵀ *ᵥ 1 = Pi.single (Fin.last 1) 1`. -/
theorem unpatched_ge_fin_two_violates_last_diag :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, 1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := A
    IsPropertySc A ∧
    A.rank = 1 ∧
    A 0 0 = 0 ∧
    (∀ i : Fin 2, A i 0 = 0) ∧
    A 0 1 ≠ 0 ∧
    IsUnitLowerUpperFactor A L U ∧
    (∀ i j : Fin 2, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
    U (Fin.last 1) (Fin.last 1) ≠ 0 ∧
    Lᵀ *ᵥ 1 ≠ Pi.single (Fin.last 1) 1 := by
  intro A L U
  have hSc : IsPropertySc A := by
    rw [isPropertySc_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [A],
      Matrix.isZMatrix_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [A],
      fun j ↦ by fin_cases j <;> simp [A, Fin.sum_univ_two]⟩
  have hrank : A.rank = 1 := by
    have hker : LinearMap.ker A.mulVecLin =
        Submodule.span ℝ ({(![1, 0] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
      ext x
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · intro hx
        have hx1 : x 1 = 0 := by
          have hx0 := congrFun hx 0
          simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx0
        exact ⟨x 0, by ext i; fin_cases i <;> simp [hx1]⟩
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have h0 := congrFun h 0; simp at h0
    have hfk : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
      rw [hker, finrank_span_singleton hv]
    have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hdom : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_pi ℝ
    change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℝ (Fin 2 → ℝ) at hnull
    omega
  have hLU : IsUnitLowerUpperFactor A L U := by
    rw [isUnitLowerUpperFactor_iff]
    exact ⟨Matrix.isLowerUnitriangular_one,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [U, A], (one_mul A).symm⟩
  have hLsum : Lᵀ *ᵥ 1 ≠ Pi.single (Fin.last 1) 1 := by
    intro h; have h0 := congrFun h 0; simp [L] at h0
  refine ⟨hSc, hrank, by simp [A], fun i ↦ by fin_cases i <;> simp [A], by norm_num [A], hLU,
    fun i j hij ↦ by dsimp only [L]; rw [Matrix.one_apply_ne hij]; norm_num,
    by norm_num [U, A], hLsum⟩

/-- Concrete `3 × 3` rank-`(N - 1)` property-`S_c` example with `A 0 0 ≠ 0`
(`A = !![1, -1, -1/2; -1, 1, -1/2; 0, 0, 1]`), where a zero pivot arises at the second step:
naive skipping (`l = 0`, preserving only `IsWeakPropertySc`) produces unit-lower LU factors
violating both `U (Fin.last 2) (Fin.last 2) = 0` and `Lᵀ *ᵥ 1 = Pi.single (Fin.last 2) 1`,
illustrating why Theorem 1 explicitly prescribes `l = -e_2` at every zero pivot
(`dipa_algorithm_revised_final.tex:287-297`, `schur_step_of_isPropertySc_of_zero`). -/
theorem unpatched_ge_fin_three_violates_last_diag :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, -1 / 2; -1, 1, -1 / 2; 0, 0, 1]
    let L : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
    let U : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, -1 / 2; 0, 0, -1; 0, 0, 1]
    IsPropertySc A ∧
    A.rank = 2 ∧
    A 0 0 ≠ 0 ∧
    IsUnitLowerUpperFactor A L U ∧
    (∀ i j : Fin 3, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
    U (Fin.last 2) (Fin.last 2) ≠ 0 ∧
    Lᵀ *ᵥ 1 = ![0, 1, 1] ∧
    Lᵀ *ᵥ 1 ≠ Pi.single (Fin.last 2) 1 := by
  intro A L U
  have hSc : IsPropertySc A := by
    rw [isPropertySc_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [A],
      Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [A] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [A, Fin.sum_univ_three]⟩
  have hrank : A.rank = 2 := by
    have hker : LinearMap.ker A.mulVecLin =
        Submodule.span ℝ ({(![1, 1, 0] : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) := by
      ext x
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · intro hx
        have hx0 := congrFun hx 0
        have hx2 := congrFun hx 2
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hx0 hx2
        exact ⟨x 0, by ext i; fin_cases i <;> simp <;> linarith⟩
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hv : (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro h; have h0 := congrFun h 0; simp at h0
    have hfk : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
      rw [hker, finrank_span_singleton hv]
    have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hdom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_pi ℝ
    change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℝ (Fin 3 → ℝ) at hnull
    omega
  have hLU : IsUnitLowerUpperFactor A L U := by
    rw [isUnitLowerUpperFactor_iff, Matrix.isLowerUnitriangular_def]
    refine ⟨⟨fun i j hij ↦ by
        have hij' : i.1 < j.1 := hij
        fin_cases i <;> fin_cases j <;> dsimp only at hij' <;>
          first | (simp [L]; done) | omega,
      fun i ↦ by fin_cases i <;> simp [L]⟩,
      fun i j hij ↦ by
        have hij' : j.1 < i.1 := hij
        fin_cases i <;> fin_cases j <;> dsimp only at hij' <;>
          first | (simp [U]; done) | omega, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, L, U, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hLbounds : ∀ i j : Fin 3, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hLvec : Lᵀ *ᵥ 1 = ![0, 1, 1] := by
    ext i; fin_cases i <;> simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hLne : Lᵀ *ᵥ 1 ≠ Pi.single (Fin.last 2) 1 := by
    rw [hLvec]; intro h; have h1 := congrFun h 1; simp at h1
  refine ⟨hSc, hrank, by norm_num [A], hLU, hLbounds, by norm_num [U], hLvec, hLne⟩

end UnpatchedGEAndUniqueness

section CorollaryThreePropertySr

/-- Transpose-LU factorization with full properties for any property-`S_r` matrix on
`Fin (m + 1)` (`dipa_algorithm_revised_final.tex:343-359`): produces
`IsLowerUnitUpperFactor A L U` with off-diagonal `U` entries in `[-1, 0]`,
`U *ᵥ 1 = Pi.single (Fin.last m) 1`, `L (Fin.last m) (Fin.last m) = 0`, nonnegative `L` diagonal,
and `L.IsZMatrix`. -/
theorem exists_lu_with_props_of_isPropertySr {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A) :
    ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsLowerUnitUpperFactor A L U ∧
      (∀ i j, i ≠ j → -1 ≤ U i j ∧ U i j ≤ 0) ∧
      (U *ᵥ 1 = Pi.single (Fin.last m) 1) ∧
      L (Fin.last m) (Fin.last m) = 0 ∧
      (∀ i, 0 ≤ L i i) ∧
      L.IsZMatrix := by
  obtain ⟨L', U', hLU', hL'bounds, hL'sum, hU'last, hU'diag, hU'Z⟩ :=
    exists_lu_with_props_of_isPropertySc (isPropertySr_iff_transpose_isPropertySc.mp hA)
  refine ⟨U'ᵀ, L'ᵀ, ?_, fun i j hij ↦ hL'bounds j i hij.symm, hL'sum, hU'last, hU'diag,
    hU'Z.transpose⟩
  rw [isLowerUnitUpperFactor_iff_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  exact hLU'

/-- Corollary 3 (`dipa_algorithm_revised_final.tex:357-359`; Definition 2 at `343-355`): every
property-`S_r` matrix on `Fin (m + 1)` admits an `IsLowerUnitUpperFactor A L U` factorization with
`-1 ≤ U i j ≤ 0` off the diagonal, `U *ᵥ 1 = Pi.single (Fin.last m) 1`, and
`L (Fin.last m) (Fin.last m) = 0`. -/
theorem corollary3_lu_exists_of_isPropertySr {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A) :
    ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsLowerUnitUpperFactor A L U ∧
      (∀ i j, i ≠ j → -1 ≤ U i j ∧ U i j ≤ 0) ∧
      (U *ᵥ 1 = Pi.single (Fin.last m) 1) ∧
      L (Fin.last m) (Fin.last m) = 0 := by
  obtain ⟨L, U, hLU, hUbounds, hUsum, hLlast, _, _⟩ := exists_lu_with_props_of_isPropertySr hA
  exact ⟨L, U, hLU, hUbounds, hUsum, hLlast⟩

/-- Corollary 3 (`dipa_algorithm_revised_final.tex:357-359`; Definition 2 at `343-355`), general
`[Fintype ι] [LinearOrder ι]` version: every property-`S_r` matrix admits an
`IsLowerUnitUpperFactor A L U` factorization with `-1 ≤ U i j ≤ 0` (`i ≠ j`), nonnegative `L`
diagonal, Z-matrix `L`, and vanishing maximum-index diagonal entry
`(∀ i : ι, (∀ j : ι, j ≤ i) → L i i = 0)`. -/
theorem corollary3_lu_exists_of_isPropertySr_general {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℝ} (hA : IsPropertySr A) :
    ∃ L U : Matrix ι ι ℝ,
      IsLowerUnitUpperFactor A L U ∧
      (∀ i j, i ≠ j → -1 ≤ U i j ∧ U i j ≤ 0) ∧
      (∀ i, 0 ≤ L i i) ∧
      L.IsZMatrix ∧
      (∀ i : ι, (∀ j : ι, j ≤ i) → L i i = 0) := by
  obtain ⟨L', U', hLU', hL'bounds, hU'diag, hU'Z, hU'last⟩ :=
    theorem1_lu_exists_of_isPropertySc (isPropertySr_iff_transpose_isPropertySc.mp hA)
  refine ⟨U'ᵀ, L'ᵀ, ?_, fun i j hij ↦ hL'bounds j i hij.symm, hU'diag, hU'Z.transpose, hU'last⟩
  rw [isLowerUnitUpperFactor_iff_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  exact hLU'

/-- Explicit matrix witness for `not_exists_unitLower_lu_of_isPropertySr_fin_two`. -/
theorem not_exists_unitLower_lu_of_isPropertySr_witness :
    IsPropertySr (!![0, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∀ L U : Matrix (Fin 2) (Fin 2) ℝ,
        ¬IsUnitLowerUpperFactor (!![0, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) L U := by
  refine ⟨?_, fun L U hLU ↦ ?_⟩
  · rw [isPropertySr_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]⟩
  · obtain ⟨hL, hU, hmul⟩ := isUnitLowerUpperFactor_iff.mp hLU
    have h00 : (0 : ℝ) = U 0 0 := by
      have h := congrFun (congrFun hmul 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hL.apply_diag 0,
        hL.isLowerTriangular (show OrderDual.toDual (1 : Fin 2) < OrderDual.toDual 0 from
          by decide)] using h
    have h10 : (-1 : ℝ) = L 1 0 * U 0 0 + L 1 1 * U 1 0 := by
      have h := congrFun (congrFun hmul 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hU10 : U 1 0 = 0 := hU (by decide : (0 : Fin 2) < 1)
    rw [← h00, hU10, mul_zero, mul_zero, add_zero] at h10
    norm_num at h10

/-- Concrete `2 × 2` property-`S_r` matrix `A = !![0, 0; -1, 1]` admitting no unit-lower LU
factorization (`IsUnitLowerUpperFactor`), showing why Corollary 3
(`dipa_algorithm_revised_final.tex:357-359`) uses lower-times-unit-upper
`IsLowerUnitUpperFactor` via `Aᵀ`. -/
theorem not_exists_unitLower_lu_of_isPropertySr_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsPropertySr A ∧ ∀ L U : Matrix (Fin 2) (Fin 2) ℝ, ¬IsUnitLowerUpperFactor A L U :=
  ⟨_, not_exists_unitLower_lu_of_isPropertySr_witness⟩

end CorollaryThreePropertySr

section LemmaOneNoZeroOffDiag

/-- Single-step `S_c` Schur complement under Lemma 1's no-zero-off-diagonal hypothesis
(`dipa_algorithm_revised_final.tex:365-382`): `0 < A 0 0`, every multiplier `l i` is strictly
negative, `schurComplement0 A l` retains property `S_c`, and every off-diagonal entry of
`schurComplement0 A l` is strictly negative (hence nonzero). -/
theorem schurComplement0_offDiag_ne_zero {k : ℕ}
    {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hA : IsPropertySc A)
    (hoff : ∀ i j : Fin (k + 2), i ≠ j → A i j ≠ 0) :
    let l : Fin (k + 1) → ℝ := fun i ↦ A i.succ 0 / A 0 0
    0 < A 0 0 ∧
    (∀ i : Fin (k + 1), l i < 0) ∧
    IsPropertySc (schurComplement0 A l) ∧
    (∀ i j : Fin (k + 1), i ≠ j → schurComplement0 A l i j < 0) := by
  intro l
  have hpos : 0 < A 0 0 := by
    refine lt_of_le_of_ne (hA.diag_nonneg 0) fun h0 ↦ ?_
    have hcol0 := hA.colZero_eq_zero_of_zero_zero h0.symm
    exact hoff (Fin.succ 0) 0 (Fin.succ_ne_zero 0) (hcol0 (Fin.succ 0))
  have hl_neg : ∀ i : Fin (k + 1), l i < 0 := fun i ↦ by
    have hneg : A i.succ 0 < 0 :=
      lt_of_le_of_ne (hA.offDiag_nonpos (Fin.succ_ne_zero i)) (hoff _ _ (Fin.succ_ne_zero i))
    exact div_neg_of_neg_of_pos hneg hpos
  obtain ⟨_, _, hSc, _⟩ := schur_step_of_isPropertySc_of_pos hA hpos
  have hoff_neg : ∀ i j : Fin (k + 1), i ≠ j → schurComplement0 A l i j < 0 := by
    intro i j hij
    rw [schurComplement0_apply]
    have h1 : A i.succ j.succ ≤ 0 :=
      hA.offDiag_nonpos fun h ↦ hij (Fin.succ_injective _ h)
    have h2 : A 0 j.succ < 0 :=
      lt_of_le_of_ne (hA.offDiag_nonpos (Fin.succ_ne_zero j).symm)
        (hoff 0 j.succ (Fin.succ_ne_zero j).symm)
    have hmul : 0 < l i * A 0 j.succ := mul_pos_of_neg_of_neg (hl_neg i) h2
    linarith
  exact ⟨hpos, hl_neg, hSc, hoff_neg⟩

private lemma exists_lu_diag_pos_of_isPropertySc_of_no_zero_offDiag :
    ∀ {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ},
      IsPropertySc A →
      (∀ i j : Fin (m + 1), i ≠ j → A i j ≠ 0) →
      ∃ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        IsUnitLowerUpperFactor A L U ∧
        (∀ i < Fin.last m, 0 < U i i) ∧
        U (Fin.last m) (Fin.last m) = 0
  | 0, A, hA, _ => by
    refine ⟨1, 0, ?_, fun i hi ↦ False.elim (Nat.not_lt_zero i.1 hi), rfl⟩
    rw [isUnitLowerUpperFactor_iff]
    refine ⟨Matrix.isLowerUnitriangular_one, Matrix.blockTriangular_zero, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simpa using hA.sum_col 0
  | k + 1, A, hA, hoff => by
    let l : Fin (k + 1) → ℝ := fun i ↦ A i.succ 0 / A 0 0
    obtain ⟨h0pos, _, hAhat, hhat_neg⟩ := schurComplement0_offDiag_ne_zero hA hoff
    obtain ⟨_, _, _, hfac⟩ := schur_step_of_isPropertySc_of_pos hA h0pos
    obtain ⟨Lhat, Uhat, hLUhat, hUhat_pos, hUhat_last⟩ :=
      exists_lu_diag_pos_of_isPropertySc_of_no_zero_offDiag hAhat fun i j hij ↦
        (hhat_neg i j hij).ne
    obtain ⟨hLhat1, hUhat1, hmulhat⟩ := isUnitLowerUpperFactor_iff.mp hLUhat
    let u : Fin (k + 1) → ℝ := fun j ↦ A 0 j.succ
    let L : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := headTailBlock 1 0 l Lhat
    let U : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := headTailBlock (A 0 0) u 0 Uhat
    refine ⟨L, U, ?_, ?_, ?_⟩
    · rw [isUnitLowerUpperFactor_iff]
      refine ⟨(headTailBlock_isLowerUnitriangular_iff _ _ _ _).mpr ⟨rfl, rfl, hLhat1⟩,
        (headTailBlock_isUpperTriangular_iff _ _ _ _).mpr ⟨rfl, hUhat1⟩, ?_⟩
      rw [headTailBlock_lu_step_mul, ← hmulhat, ← hfac]
    · intro i hi
      refine Fin.cases (fun _ ↦ by simpa [U] using h0pos) (fun i' hi' ↦ ?_) i hi
      rw [← Fin.succ_last k, Fin.succ_lt_succ_iff] at hi'
      simpa [U] using hUhat_pos i' hi'
    · rw [← Fin.succ_last k]
      exact (headTailBlock_succ_succ (A 0 0) u 0 Uhat (Fin.last k) (Fin.last k)).trans hUhat_last

/-- Lemma 1 (`dipa_algorithm_revised_final.tex:365-382`), `Fin (m + 1)` version: if a
property-`S_c` matrix `A` has no zero off-diagonal entries, then `A.rank = m`, `A` has a unique
unit-lower-triangular LU factorization `A = L * U`, `-1 ≤ L i j ≤ 0` for `i ≠ j`,
`Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1`, `0 < U i i` for every `i < Fin.last m`,
`U (Fin.last m) (Fin.last m) = 0`, and `U.IsZMatrix`. -/
theorem lemma1_rank_and_lu_diag_pos_of_no_zero_offDiag {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A)
    (hoff : ∀ i j : Fin (m + 1), i ≠ j → A i j ≠ 0) :
    A.rank = m ∧
    (∃! LU : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsUnitLowerUpperFactor A LU.1 LU.2) ∧
    ∀ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsUnitLowerUpperFactor A L U →
      (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
      (Lᵀ *ᵥ 1 = Pi.single (Fin.last m) 1) ∧
      (∀ i < Fin.last m, 0 < U i i) ∧
      U (Fin.last m) (Fin.last m) = 0 ∧
      U.IsZMatrix := by
  obtain ⟨L₀, U₀, hLU₀, hU₀pos, _⟩ :=
    exists_lu_diag_pos_of_isPropertySc_of_no_zero_offDiag hA hoff
  have hU₀ne : ∀ i < Fin.last m, U₀ i i ≠ 0 := fun i hi ↦ (hU₀pos i hi).ne'
  have hrank_le : A.rank ≤ m := by
    have h1ne : (1 : Fin (m + 1) → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨0, one_ne_zero⟩
    have hle : Submodule.span ℝ ({(1 : Fin (m + 1) → ℝ)} : Set (Fin (m + 1) → ℝ)) ≤
        LinearMap.ker Aᵀ.mulVecLin := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hA.transpose_mulVec_one
    have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) := by
      calc 1 = Module.finrank ℝ (Submodule.span ℝ ({(1 : Fin (m + 1) → ℝ)} : Set _)) :=
            (finrank_span_singleton h1ne).symm
        _ ≤ Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) := Submodule.finrank_mono hle
    have hnull := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    have hdom : Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 :=
      (Module.finrank_pi ℝ).trans (Fintype.card_fin (m + 1))
    have hrt : Aᵀ.rank = A.rank := Matrix.rank_transpose A
    change Aᵀ.rank + Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) =
      Module.finrank ℝ (Fin (m + 1) → ℝ) at hnull
    omega
  have hrank_ge : m ≤ A.rank := by
    let f : Fin m → Fin (m + 1) := Fin.castLE (Nat.le_succ m)
    have hdet : (A.submatrix f f).det ≠ 0 := by
      rw [det_submatrix_castLE_of_isUnitLowerUpperFactor (Nat.le_succ m) hLU₀,
        Finset.prod_ne_zero_iff]
      intro x _
      exact hU₀ne (f x) x.2
    have hsub_rank : (A.submatrix f f).rank = m := by
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
    exact hsub_rank.symm.trans_le (Matrix.rank_submatrix_le A f f)
  have hexuniq : ∃! LU : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsUnitLowerUpperFactor A LU.1 LU.2 := by
    refine ⟨(L₀, U₀), hLU₀, fun ⟨L, U⟩ hLU ↦ ?_⟩
    obtain ⟨hL, hU⟩ := eq_of_isUnitLowerUpperFactor_of_diag_lt_last_ne_zero hLU₀ hLU hU₀ne
    exact Prod.ext hL.symm hU.symm
  refine ⟨le_antisymm hrank_le hrank_ge, hexuniq, fun L U hLU ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_isUnitLowerUpperFactor_of_diag_lt_last_ne_zero hLU₀ hLU hU₀ne
  obtain ⟨hLbounds, hLsum, hUlast, _, hUZ⟩ :=
    lu_props_of_isPropertySc_of_diag_lt_last_ne_zero hA hLU₀ hU₀ne
  exact ⟨hLbounds, hLsum, hU₀pos, hUlast, hUZ⟩

/-- Lemma 1 (`dipa_algorithm_revised_final.tex:365-382`), general
`[Fintype ι] [LinearOrder ι] [Nonempty ι]` version: if a property-`S_c` matrix `A` has no zero
off-diagonal entries, then `A.rank = Fintype.card ι - 1`, `A` admits a unique
unit-lower-triangular LU factorization `A = L * U`, `-1 ≤ L i j ≤ 0` for `i ≠ j`,
`0 < U i i` for every non-maximum index `i`, `U i i = 0` at the maximum index, and
`U.IsZMatrix`. -/
theorem lemma1_rank_and_lu_diag_pos_of_no_zero_offDiag_general {ι : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsPropertySc A)
    (hoff : ∀ i j : ι, i ≠ j → A i j ≠ 0) :
    A.rank = Fintype.card ι - 1 ∧
    (∃! LU : Matrix ι ι ℝ × Matrix ι ι ℝ, IsUnitLowerUpperFactor A LU.1 LU.2) ∧
    ∀ L U : Matrix ι ι ℝ, IsUnitLowerUpperFactor A L U →
      (∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0) ∧
      (∀ i : ι, (∃ j : ι, i < j) → 0 < U i i) ∧
      (∀ i : ι, (∀ j : ι, j ≤ i) → U i i = 0) ∧
      U.IsZMatrix := by
  let m : ℕ := Fintype.card ι - 1
  let e : Fin (m + 1) ≃o ι :=
    Fintype.orderIsoFinOfCardEq ι (Nat.sub_add_cancel Fintype.card_pos).symm
  have hA' : IsPropertySc (A.submatrix e e) := (isPropertySc_submatrix_equiv e.toEquiv).mpr hA
  have hoff' : ∀ i j : Fin (m + 1), i ≠ j → (A.submatrix e e) i j ≠ 0 :=
    fun i j hij ↦ hoff (e i) (e j) fun h ↦ hij (e.injective h)
  obtain ⟨hrank', hexuniq', hprops'⟩ := lemma1_rank_and_lu_diag_pos_of_no_zero_offDiag hA' hoff'
  have hrank : A.rank = Fintype.card ι - 1 := by
    calc A.rank = (A.submatrix e.toEquiv e.toEquiv).rank :=
          (Matrix.rank_submatrix A e.toEquiv e.toEquiv).symm
      _ = m := hrank'
      _ = Fintype.card ι - 1 := rfl
  have hsubA : (A.submatrix e e).submatrix e.symm e.symm = A := by ext i j; simp
  have hexuniq : ∃! LU : Matrix ι ι ℝ × Matrix ι ι ℝ, IsUnitLowerUpperFactor A LU.1 LU.2 := by
    obtain ⟨⟨L₀', U₀'⟩, hLU₀', huniq'⟩ := hexuniq'
    refine ⟨(L₀'.submatrix e.symm e.symm, U₀'.submatrix e.symm e.symm),
      by simpa only [hsubA] using hLU₀'.submatrix_orderIso e.symm, fun ⟨L, U⟩ hLU ↦ ?_⟩
    have hEq := huniq' (L.submatrix e e, U.submatrix e e) (hLU.submatrix_orderIso e)
    have hL : L.submatrix e e = L₀' := congrArg Prod.fst hEq
    have hU : U.submatrix e e = U₀' := congrArg Prod.snd hEq
    refine Prod.ext ?_ ?_
    · rw [← hL]; ext i j; simp
    · rw [← hU]; ext i j; simp
  refine ⟨hrank, hexuniq, fun L U hLU ↦ ?_⟩
  obtain ⟨hL'bounds, _, hU'pos, hU'last, hU'Z⟩ :=
    hprops' (L.submatrix e e) (U.submatrix e e) (hLU.submatrix_orderIso e)
  refine ⟨fun i j hij ↦ ?_, fun i ⟨j, hij⟩ ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · simpa using hL'bounds (e.symm i) (e.symm j) fun h ↦ hij (e.symm.injective h)
  · have hlt : e.symm i < Fin.last m :=
      lt_of_lt_of_le (e.symm.strictMono hij) (Fin.le_last _)
    simpa using hU'pos (e.symm i) hlt
  · have hlast : e.symm i = Fin.last m :=
      le_antisymm (Fin.le_last _) (e.le_symm_apply.mpr (hi (e (Fin.last m))))
    rw [← hlast] at hU'last
    simpa using hU'last
  · have hsubU : (U.submatrix e e).submatrix e.symm e.symm = U := by ext i j; simp
    rw [← hsubU]
    exact hU'Z.submatrix_of_injective e.symm.injective

end LemmaOneNoZeroOffDiag

end Papers.arxiv_1503_01815

