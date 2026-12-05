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
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_1503_01815.PreliminariesLU

/-!
# Section 3 Rank-`N - 1` Analysis, Corollary 4, Lemma 2, and Section 3.2 Equivalence

This module formalizes the remaining Section 3.1 and Section 3.2 results of Haythorpe and Murray
(`arXiv:1503.01815v2`, `dipa_algorithm_revised_final.tex:268-426`), using standard Lean axioms
only:

1. **Standing-hypothesis non-vacuity**: for every `n ≥ 2`, there exist column-stochastic and
   doubly stochastic `P` with `IsPropertySc (1 - P)`, `(1 - P).rank = n - 1`, and
   `(1 - P).IsBlockIrreducible`.
2. **Boundary counterexamples without irreducibility / symmetry / off-diagonal positivity**:
   explicit `2 × 2`, zero-diagonal `3 × 3`, and parametric `n ≥ 2` examples showing that
   `IsPropertySc A` and `A.rank = n - 1` alone do not force the leading `(n - 1) × (n - 1)`
   minor to be nonzero or `rankOneLastColShift A α` to be invertible.
3. **Corollary 4 (`dipa_algorithm_revised_final.tex:384-386`, contextual to Lemma 1)**: if
   `IsPropertySc A` has no zero off-diagonal entries, then `A.rank = n - 1`, all proper nonempty
   principal minors are positive, and the leading principal submatrix is nonsingular.
4. **Lemma 2 (`dipa_algorithm_revised_final.tex:392-395`)**: if `IsPropertySc A` (`A ≠ 0`) has
   a symmetric zero-entry pattern and `A.rank = n - 1`, then `A` is block-irreducible, all proper
   nonempty principal minors are positive, the leading `(n - 1) × (n - 1)` submatrix is
   nonsingular, and `A` has a unique unit-lower LU factorization with first `n - 1` pivots
   strictly positive (plus dual for `IsPropertySr`).
5. **Section 3.2 Equivalent objective functions (`dipa_algorithm_revised_final.tex:399-426`)**:
   exact characteristic-polynomial and determinant identities for `A + α • Matrix.vecMulVec 1 w`
   when `A *ᵥ 1 = 0`, specializations to `A + α e e^T` (`eqn-problemee`) and
   `rankOneLastColShift A α` (`eqn-problemeen`), and invertibility under `IsPropertySr A` with
   `A.rank = m` (including `P ∈ Matrix.rowStochastic`).
6. **Exact `S_c` last-column shift identity and complementary minor repairs**.

## Main declarations

* `Papers.«arxiv-1503.01815».propertySc_rank_sub_one_nonempty`,
  `Papers.«arxiv-1503.01815».propertySc_isPropertySr_rank_sub_one_nonempty`
* `Papers.«arxiv-1503.01815».rankOneLastColShift`,
  `Papers.«arxiv-1503.01815».det_rankOneLastColShift_of_sum_col_eq_zero`,
  `Papers.«arxiv-1503.01815».IsPropertySc.det_rankOneLastColShift`,
  `Papers.«arxiv-1503.01815».IsPropertySc.isUnit_rankOneLastColShift_iff`
* `Papers.«arxiv-1503.01815».singular_leadingMinor_of_isPropertySc_fin_two`,
  `Papers.«arxiv-1503.01815».singular_leadingMinor_of_isPropertySc_zero_diag_fin_three`,
  `Papers.«arxiv-1503.01815».singular_leadingMinor_of_isPropertySc_fin_succ`,
  `Papers.«arxiv-1503.01815».singular_leadingMinor_of_isPropertySc_forall_ge_two`,
  `Papers.«arxiv-1503.01815».not_leadingMinor_isUnit_of_colStochastic_rank`,
  `Papers.«arxiv-1503.01815».not_leadingMinor_isUnit_of_isPropertySc_rank`,
  `Papers.«arxiv-1503.01815».not_isUnit_rankOneLastColShift_of_isPropertySc_rank`
* `Papers.«arxiv-1503.01815».corollary4_leadingMinor_nonsingular_of_no_zero_offDiag`,
  `Papers.«arxiv-1503.01815».corollary4_leadingMinor_nonsingular_of_no_zero_offDiag_general`
* `Papers.«arxiv-1503.01815».isBlockIrreducible_of_isPropertySc_of_symm_zero_pattern_of_rank`,
  `Papers.«arxiv-1503.01815».lemma2_leadingMinor_nonsingular_of_isPropertySc`,
  `Papers.«arxiv-1503.01815».lemma2_leadingMinor_pos_of_isPropertySc_of_symm_zero_pattern`,
  `Papers.«arxiv-1503.01815».lemma2_leadingMinor_nonsingular_of_isPropertySc_general`,
  `Papers.«arxiv-1503.01815».lemma2_leadingMinor_nonsingular_of_isPropertySr`
* `Papers.«arxiv-1503.01815».charpoly_add_smul_vecMulVec_one`,
  `Papers.«arxiv-1503.01815».charpoly_add_alpha_one_of_mulVec_one_eq_zero`,
  `Papers.«arxiv-1503.01815».charpoly_rankOneLastColShift_of_mulVec_one_eq_zero`,
  `det_add_alpha_one_eq_card_mul_det_rankOneLastColShift_of_mulVec_one_eq_zero`,
  `Papers.«arxiv-1503.01815».one_notMem_range_mulVecLin_of_isPropertySr`,
  `Papers.«arxiv-1503.01815».isUnit_add_smul_vecMulVec_one_of_isPropertySr_of_rank`,
  `Papers.«arxiv-1503.01815».isUnit_rankOneLastColShift_of_isPropertySr_of_rank`,
  `Papers.«arxiv-1503.01815».isUnit_add_alpha_one_of_isPropertySr_of_rank`,
  `Papers.«arxiv-1503.01815».isUnit_one_sub_rankOneLastColShift_of_mem_rowStochastic_of_rank`
* `Papers.«arxiv-1503.01815».leadingMinor_pos_of_isPropertySc_of_isBlockIrreducible`,
  `Papers.«arxiv-1503.01815».isBlockIrreducible_of_isPropertySc_of_isPropertySr_of_rank`,
  `Papers.«arxiv-1503.01815».leadingMinor_pos_of_isPropertySc_of_isPropertySr_of_rank`,
  `Papers.«arxiv-1503.01815».isUnit_rankOneLastColShift_of_isPropertySc_of_isPropertySr_of_rank`,
  `Papers.«arxiv-1503.01815».exists_principalMinor_compl_pos_of_isPropertySc_of_rank`,
  `Papers.«arxiv-1503.01815».exists_perm_leadingMinor_pos_of_isPropertySc_of_rank`

## Source correspondence

* Section 3.1 (`dipa_algorithm_revised_final.tex:268-395`; Definition 1: `268-281`, Theorem 1:
  `283-284`, Corollary 1: `314-316`, Corollary 2: `320-323`, Definition 2: `343-355`, Corollary 3:
  `357-359`, Lemma 1: `365-382`, Corollary 4: `384-386`, Lemma 2: `392-395`)
* Section 3.2 (`dipa_algorithm_revised_final.tex:399-426`, `eqn-problemee` & `eqn-problemeen`)
-/

public section

namespace Papers.arxiv_1503_01815

open Matrix Finset

section RankHelpers

private lemma rank_le_card_sub_one_of_sum_col_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hsum : ∀ j : ι, ∑ i : ι, A i j = 0) :
    A.rank ≤ Fintype.card ι - 1 := by
  have hAt : Aᵀ *ᵥ (1 : ι → ℝ) = 0 := by ext j; simp [Matrix.mulVec, dotProduct, hsum j]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1ne : (1 : ι → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨i₀, one_ne_zero⟩
  have hle : Submodule.span ℝ ({(1 : ι → ℝ)} : Set (ι → ℝ)) ≤ LinearMap.ker Aᵀ.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hAt
  have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) :=
    (finrank_span_singleton h1ne).symm.le.trans (Submodule.finrank_mono hle)
  have hnull := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  have hdom : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi ℝ
  change Aᵀ.rank + Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) =
    Module.finrank ℝ (ι → ℝ) at hnull
  rw [hdom, Matrix.rank_transpose] at hnull; omega

private lemma det_submatrix_castSucc_eq_principalMinor {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (A.submatrix Fin.castSucc Fin.castSucc).det = A.principalMinor ({Fin.last m}ᶜ) := by
  rw [Matrix.principalMinor_def]
  let e : Fin m ≃ ({Fin.last m}ᶜ : Finset (Fin (m + 1))) :=
    { toFun := fun i ↦ ⟨i.castSucc, Finset.mem_compl.mpr (by simp)⟩
      invFun := fun i ↦ i.1.castPred (by simpa using Finset.mem_compl.mp i.2)
      left_inv := fun _ ↦ Fin.castPred_castSucc
      right_inv := fun i ↦ Subtype.ext (Fin.castSucc_castPred i.1 _) }
  rw [← Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val),
    Matrix.submatrix_submatrix]
  rfl

private lemma not_rank_eq_of_block_zero_symm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hSc : IsPropertySc A) (hrank : A.rank = Fintype.card ι - 1)
    {s : Finset ι} (hs : s.Nonempty) (hs_ne : s ≠ Finset.univ)
    (hzero : ∀ i ∉ s, ∀ j ∈ s, A i j = 0)
    (hzero_sc : ∀ i ∈ s, ∀ j ∉ s, A i j = 0) : False := by
  classical
  have hcol_s : ∀ j ∈ s, ∑ i ∈ s, A i j = 0 := fun j hj ↦ by
    have htot := hSc.sum_col j
    have hsplit := Finset.sum_add_sum_compl s (fun i ↦ A i j)
    have hcompl : ∑ i ∈ sᶜ, A i j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_compl.mp hi) j hj
    linarith
  let v₁ : ι → ℝ := fun i ↦ if i ∈ s then 1 else 0
  let v₂ : ι → ℝ := fun i ↦ if i ∈ s then 0 else 1
  have hv₁_ker : v₁ ∈ LinearMap.ker Aᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, v₁, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    by_cases hj : j ∈ s
    · exact hcol_s j hj
    · exact Finset.sum_eq_zero fun i hi ↦ hzero_sc i hi j hj
  have hv₂_ker : v₂ ∈ LinearMap.ker Aᵀ.mulVecLin := by
    have hv_add : v₂ = (1 : ι → ℝ) - v₁ := by ext i; by_cases hi : i ∈ s <;> simp [v₁, v₂, hi]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hv_add, Matrix.mulVec_sub,
      hSc.transpose_mulVec_one, zero_sub, neg_eq_zero]
    exact LinearMap.mem_ker.mp hv₁_ker
  let f : Fin 2 → LinearMap.ker Aᵀ.mulVecLin := ![⟨v₁, hv₁_ker⟩, ⟨v₂, hv₂_ker⟩]
  have hx₂ : ∃ x₂ : ι, x₂ ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨x₁, hx₁⟩ := hs
  obtain ⟨x₂, hx₂⟩ := hx₂
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hcval : c 0 • v₁ + c 1 • v₂ = 0 := by
      simpa [f, Fin.sum_univ_two] using congrArg Subtype.val hc
    have h1 := congrFun hcval x₁
    have h2 := congrFun hcval x₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂, hx₁, hx₂,
      ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    fin_cases i <;> assumption
  have hker_ge : 2 ≤ Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) := by
    simpa using hli.fintype_card_le_finrank
  have hnull := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  have hdom : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi ℝ
  change Aᵀ.rank + Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) =
    Module.finrank ℝ (ι → ℝ) at hnull
  rw [hdom, Matrix.rank_transpose, hrank] at hnull; omega

/-- For a block-irreducible matrix with property `S_c`, its rank equals `Fintype.card ι - 1`. -/
theorem rank_of_isPropertySc_of_isBlockIrreducible {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : IsPropertySc A) (hirr : A.IsBlockIrreducible) :
    A.rank = Fintype.card ι - 1 := by
  classical
  have hZT : Aᵀ.IsZMatrix := (isPropertySc_iff.mp hA).2.1.transpose
  have hirrT : Aᵀ.IsBlockIrreducible := Matrix.isBlockIrreducible_transpose_iff.mpr hirr
  rw [← Matrix.rank_transpose]
  exact hZT.rank_of_isBlockIrreducible_of_mulVec_eq_zero hirrT (fun _ ↦ zero_lt_one)
    hA.transpose_mulVec_one

end RankHelpers

section NonVacuity

private lemma uniform_one_sub_isBlockIrreducible (n : ℕ) (hn : 2 ≤ n) :
    (1 - Matrix.of fun _ _ : Fin n ↦ (1 : ℝ) / n).IsBlockIrreducible := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨⟨⟨0, by omega⟩⟩, fun ⟨s, ⟨j, hj⟩, hs_ne, hzero⟩ ↦ ?_⟩
  have hex : ∃ i : Fin n, i ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi⟩ := hex
  have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
  have hval := hzero i hi j hj
  rw [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub] at hval
  simp only [Matrix.of_apply, neg_eq_zero, one_div, inv_eq_zero] at hval
  exact hn_pos.ne' hval

/-- Standing-hypothesis non-vacuity: for every `n ≥ 2`, the uniform transition matrix
`P i j = 1 / n` is column stochastic, `1 - P` has property `S_c`, rank `n - 1`, and is
block-irreducible. -/
theorem propertySc_rank_sub_one_nonempty (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      P ∈ Matrix.colStochastic ℝ (Fin n) ∧
        IsPropertySc (1 - P) ∧ (1 - P).rank = n - 1 ∧ (1 - P).IsBlockIrreducible := by
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP : P ∈ Matrix.colStochastic ℝ (Fin n) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by dsimp [P]; positivity, fun _ ↦ ?_⟩
    simp [P, mul_inv_cancel₀ hn_pos.ne']
  have hSc : IsPropertySc (1 - P) := one_sub_isPropertySc_of_mem_colStochastic hP
  have hirr : (1 - P).IsBlockIrreducible := uniform_one_sub_isBlockIrreducible n hn
  have hrank : (1 - P).rank = n - 1 := by
    simpa using rank_of_isPropertySc_of_isBlockIrreducible hSc hirr
  exact ⟨P, hP, hSc, hrank, hirr⟩

/-- Standing-hypothesis non-vacuity for the doubly stochastic (`S_c ∧ S_r`) setting for `n ≥ 2`. -/
theorem propertySc_isPropertySr_rank_sub_one_nonempty (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      P ∈ doublyStochastic ℝ (Fin n) ∧
        IsPropertySc (1 - P) ∧ IsPropertySr (1 - P) ∧ (1 - P).rank = n - 1 := by
  let P₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hds : P₀ ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
      Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
    exact ⟨⟨fun _ _ ↦ by dsimp [P₀]; positivity, fun _ ↦ by simp [P₀, mul_inv_cancel₀ hn_pos.ne']⟩,
      ⟨fun _ _ ↦ by dsimp [P₀]; positivity, fun _ ↦ by simp [P₀, mul_inv_cancel₀ hn_pos.ne']⟩⟩
  have hpair := one_sub_isPropertySc_and_isPropertySr_of_mem_doublyStochastic hds
  have hrank₀ : (1 - P₀).rank = n - 1 := by
    simpa using rank_of_isPropertySc_of_isBlockIrreducible hpair.1
      (uniform_one_sub_isBlockIrreducible n hn)
  exact ⟨P₀, hds, hpair.1, hpair.2, hrank₀⟩

end NonVacuity

section RankOneShift

/-- The rank-one last-column shift `B = A + β e e_N^T` from Section 3.2
(`dipa_algorithm_revised_final.tex:408-415`), adding `β` to every entry in the final column
`Fin.last m`. -/
def rankOneLastColShift {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (β : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  A + β • Matrix.of fun _ j ↦ if j = Fin.last m then (1 : ℝ) else 0

/-- Entrywise evaluation of `rankOneLastColShift`. -/
@[simp]
theorem rankOneLastColShift_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (β : ℝ)
    (i j : Fin (m + 1)) :
    rankOneLastColShift A β i j = A i j + if j = Fin.last m then β else 0 := by
  unfold rankOneLastColShift
  by_cases hj : j = Fin.last m <;> simp [hj]

/-- `rankOneLastColShift A β` expressed via `Matrix.vecMulVec`. -/
theorem rankOneLastColShift_eq_add_vecMulVec {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (β : ℝ) :
    rankOneLastColShift A β =
      A + Matrix.vecMulVec (fun _ ↦ β) (Pi.single (Fin.last m) (1 : ℝ)) := by
  ext i j
  by_cases hj : j = Fin.last m <;> simp [Matrix.vecMulVec_apply, hj]

/-- `rankOneLastColShift A β` expressed via `Matrix.replicateCol * Matrix.replicateRow`, matching
`A + β e e_N^T` in `dipa_algorithm_revised_final.tex:408-409`. -/
theorem rankOneLastColShift_eq_add_replicateCol_mul_replicateRow {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (β : ℝ) :
    rankOneLastColShift A β =
      A + Matrix.replicateCol Unit (fun _ ↦ β) *
        Matrix.replicateRow Unit (Pi.single (Fin.last m) (1 : ℝ)) := by
  rw [rankOneLastColShift_eq_add_vecMulVec, Matrix.vecMulVec_eq Unit]

/-- Exact determinant identity: for any matrix `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` whose
columns sum to zero, `det (A + β e e_N^T) = (m + 1) * β * det M`, where `M` is the leading
`m × m` principal submatrix of `A`. -/
theorem det_rankOneLastColShift_of_sum_col_eq_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hsum : ∀ j : Fin (m + 1), ∑ i, A i j = 0)
    (β : ℝ) :
    (rankOneLastColShift A β).det =
      ((m + 1 : ℕ) : ℝ) * β * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := rankOneLastColShift A β
  let s : Finset (Fin (m + 1)) := Finset.univ.erase (Fin.last m)
  let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    B.updateRow (Fin.last m) (B (Fin.last m) + ∑ k ∈ s, B k)
  have hdet_eq : B'.det = B.det := by
    have h := Matrix.det_updateRow_sum_aux B s (Finset.notMem_erase _ _) (fun _ ↦ (1 : ℝ)) 1
    simpa [B'] using h
  have hlast_row : ∀ j : Fin (m + 1),
      B' (Fin.last m) j = if j = Fin.last m then ((m + 1 : ℕ) : ℝ) * β else 0 := by
    intro j
    have hupd : B' (Fin.last m) j = B (Fin.last m) j + ∑ k ∈ s, B k j := by
      dsimp only [B']; rw [Matrix.updateRow_self, Pi.add_apply]
      congr 1; exact Finset.sum_apply j s (fun k l ↦ B k l)
    rw [hupd, Finset.add_sum_erase Finset.univ (fun k ↦ B k j) (Finset.mem_univ (Fin.last m))]
    have hsumB : ∑ k : Fin (m + 1), B k j =
        (∑ k : Fin (m + 1), A k j) + ∑ _k : Fin (m + 1), (if j = Fin.last m then β else 0) := by
      simp [B, Finset.sum_add_distrib]
    rw [hsumB, hsum j, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hj : j = Fin.last m <;> simp [hj]
  have hsub : B'.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
      A.submatrix Fin.castSucc Fin.castSucc := by
    ext r c
    have hr : (Fin.last m).succAbove r ≠ Fin.last m := by
      rw [Fin.succAbove_last]; exact (Fin.castSucc_lt_last r).ne
    change B' ((Fin.last m).succAbove r) ((Fin.last m).succAbove c) = A r.castSucc c.castSucc
    dsimp only [B']; rw [Matrix.updateRow_ne hr]; simp [B]
  rw [← hdet_eq, Matrix.det_succ_row B' (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have hsign : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      simp [← two_mul, pow_mul]
    rw [hsign, one_mul, hlast_row (Fin.last m), hsub]; simp
  · intro j _ hj; rw [hlast_row j]; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ (Fin.last m))).elim

/-- Specialization of `det_rankOneLastColShift_of_sum_col_eq_zero` to property `S_c` matrices. -/
theorem IsPropertySc.det_rankOneLastColShift {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) (β : ℝ) :
    (rankOneLastColShift A β).det =
      ((m + 1 : ℕ) : ℝ) * β * (A.submatrix Fin.castSucc Fin.castSucc).det :=
  det_rankOneLastColShift_of_sum_col_eq_zero hA.sum_col β

/-- Characterization of invertibility of `rankOneLastColShift A β` for any `S_c` matrix `A`:
`A + β e e_N^T` is invertible if and only if `β ≠ 0` and the leading `m × m` minor of `A` is
nonzero. -/
theorem IsPropertySc.isUnit_rankOneLastColShift_iff {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) (β : ℝ) :
    IsUnit (rankOneLastColShift A β) ↔
      β ≠ 0 ∧ (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hA.det_rankOneLastColShift β]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun ⟨⟨_, hβ⟩, hdet⟩ ↦ ⟨hβ, hdet⟩, fun ⟨hβ, hdet⟩ ↦ ⟨⟨hm, hβ⟩, hdet⟩⟩

end RankOneShift

section BoundaryCounterexamples

/-- Boundary example at `N = 2` showing that without Lemma 1's no-zero-off-diagonal hypothesis
(`dipa_algorithm_revised_final.tex:365-386`) or Lemma 2's symmetric-zero-pattern hypothesis
(`392-395`), a reducible `S_c` matrix `A = 1 - P = !![0, -1; 0, 1]` of rank `1 = 2 - 1` can have a
singular leading `1 × 1` principal submatrix. -/
theorem singular_leadingMinor_of_isPropertySc_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - P
    P ∈ Matrix.colStochastic ℝ (Fin 2) ∧ A = !![0, -1; 0, 1] ∧ IsPropertySc A ∧
      A.rank = 1 ∧ (A.submatrix Fin.castSucc Fin.castSucc).det = 0 ∧
        ¬IsUnit (A.submatrix Fin.castSucc Fin.castSucc) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - P
  have hP : P ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun j ↦ by fin_cases j <;> simp [P, Fin.sum_univ_two]⟩
  have hA_eq : A = !![0, -1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P, Matrix.one_apply]
  have hSc : IsPropertySc A := one_sub_isPropertySc_of_mem_colStochastic hP
  have hle : A.rank ≤ 1 := by simpa using rank_le_card_sub_one_of_sum_col_eq_zero hSc.sum_col
  have hge : 1 ≤ A.rank := by
    have hsub : A.submatrix (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [hA_eq]
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
      _ = (A.submatrix (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))).rank := by
            rw [hsub]
      _ ≤ A.rank := Matrix.rank_submatrix_le A _ _
  have hdet : (A.submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [Matrix.det_fin_one]; simp [hA_eq]
  have hnot : ¬IsUnit (A.submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  exact ⟨hP, hA_eq, hSc, le_antisymm hle hge, hdet, hnot⟩

/-- Boundary example at `N = 3` with zero-diagonal column-stochastic `P` (`P i i = 0`,
`A i i = 1 > 0` for all `i`) showing that without Lemma 1's no-zero-off-diagonal hypothesis
(`dipa_algorithm_revised_final.tex:365-386`) or Lemma 2's symmetric-zero-pattern hypothesis
(`392-395`), a reducible `S_c` matrix `A = 1 - P` of rank `2 = 3 - 1` can have a singular leading
`2 × 2` principal submatrix. -/
theorem singular_leadingMinor_of_isPropertySc_zero_diag_fin_three :
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1 / 2; 1, 0, 1 / 2; 0, 0, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1 - P
    P ∈ Matrix.colStochastic ℝ (Fin 3) ∧ (∀ i, P i i = 0) ∧ (∀ i, 0 < A i i) ∧
      IsPropertySc A ∧ A.rank = 2 ∧ (A.submatrix Fin.castSucc Fin.castSucc).det = 0 ∧
        ¬IsUnit (A.submatrix Fin.castSucc Fin.castSucc) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1 / 2; 1, 0, 1 / 2; 0, 0, 0]
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1 - P
  have hP : P ∈ Matrix.colStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun j ↦ by fin_cases j <;> norm_num [P, Fin.sum_univ_three]⟩
  have hPdiag : ∀ i : Fin 3, P i i = 0 := fun i ↦ by fin_cases i <;> norm_num [P]
  have hAdiag : ∀ i : Fin 3, 0 < A i i := fun i ↦ by simp [A, hPdiag i]
  have hSc : IsPropertySc A := one_sub_isPropertySc_of_mem_colStochastic hP
  have hle : A.rank ≤ 2 := by simpa using rank_le_card_sub_one_of_sum_col_eq_zero hSc.sum_col
  have hge : 2 ≤ A.rank := by
    let idx : Fin 2 → Fin 3 := ![0, 2]
    have hSdet : (A.submatrix idx idx).det ≠ 0 := by
      rw [Matrix.det_fin_two]; norm_num [idx, A, P, Matrix.one_apply]
    calc 2 = (A.submatrix idx idx).rank := (Matrix.rank_of_det_ne_zero hSdet).symm
      _ ≤ A.rank := Matrix.rank_submatrix_le A idx idx
  have hdet : (A.submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [Matrix.det_fin_two]; norm_num [A, P, Matrix.one_apply]
  have hnot : ¬IsUnit (A.submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  exact ⟨hP, hPdiag, hAdiag, hSc, le_antisymm hle hge, hdet, hnot⟩

/-- Parametric family on `Fin (m + 2)` with `Fin.castSucc`: `P i j = 1` if `i = 0` else `0` yields
reducible `A = 1 - P` with `IsPropertySc A`, `A.rank = m + 1`, and singular leading
`(m + 1) × (m + 1)` principal minor (contrasting with Corollary 4 and Lemma 2). -/
theorem singular_leadingMinor_of_isPropertySc_fin_succ (m : ℕ) :
    ∃ P ∈ Matrix.colStochastic ℝ (Fin (m + 2)),
      IsPropertySc (1 - P) ∧ (1 - P).rank = m + 1 ∧
        ((1 - P).submatrix Fin.castSucc Fin.castSucc).det = 0 ∧
        ¬IsUnit ((1 - P).submatrix Fin.castSucc Fin.castSucc) := by
  let P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hP : P ∈ Matrix.colStochastic ℝ (Fin (m + 2)) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    exact ⟨fun i _ ↦ by dsimp [P]; split_ifs <;> norm_num, fun _ ↦ by simp [P]⟩
  have hSc : IsPropertySc (1 - P) := one_sub_isPropertySc_of_mem_colStochastic hP
  have hle : (1 - P).rank ≤ m + 1 := by
    simpa using rank_le_card_sub_one_of_sum_col_eq_zero hSc.sum_col
  have hge : m + 1 ≤ (1 - P).rank := by
    have hsub : ((1 - P).submatrix Fin.succ Fin.succ) =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp [P, Fin.succ_ne_zero r]
      · simp [P, Fin.succ_ne_zero r, hrc]
    calc m + 1 = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).rank := by simp
      _ = ((1 - P).submatrix Fin.succ Fin.succ).rank := by rw [hsub]
      _ ≤ (1 - P).rank := Matrix.rank_submatrix_le (1 - P) Fin.succ Fin.succ
  have hdet : ((1 - P).submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, P, Matrix.of_apply, Fin.castSucc_zero]
    by_cases hi : i.castSucc = 0
    · simp [hi, Matrix.one_apply]
    · simp [Matrix.one_apply_ne hi, hi]
  have hnot : ¬IsUnit ((1 - P).submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  exact ⟨P, hP, hSc, le_antisymm hle hge, hdet, hnot⟩

/-- Parametric family on `Fin n` for every `n ≥ 2` using `Fin.castLE`: reducible `S_c` matrices of
rank `n - 1` can have a singular leading `(n - 1) × (n - 1)` principal minor when neither Lemma 1's
no-zero-off-diagonal hypothesis nor Lemma 2's symmetric-zero-pattern hypothesis holds. -/
theorem singular_leadingMinor_of_isPropertySc_forall_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ P ∈ Matrix.colStochastic ℝ (Fin n),
      IsPropertySc (1 - P) ∧ (1 - P).rank = n - 1 ∧
        ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
          (Fin.castLE (by omega : n - 1 ≤ n))).det = 0 ∧
        ¬IsUnit ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
          (Fin.castLE (by omega : n - 1 ≤ n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  have hP : P ∈ Matrix.colStochastic ℝ (Fin n) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i _ ↦ by dsimp [P]; split_ifs <;> norm_num, fun _ ↦ ?_⟩
    have heq : (fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) else 0) =
        fun i : Fin n ↦ if i = ⟨0, by omega⟩ then (1 : ℝ) else 0 := by ext i; simp [Fin.ext_iff]
    simp [P, heq]
  have hSc : IsPropertySc (1 - P) := one_sub_isPropertySc_of_mem_colStochastic hP
  have hle : (1 - P).rank ≤ n - 1 := by
    simpa using rank_le_card_sub_one_of_sum_col_eq_zero hSc.sum_col
  have hge : n - 1 ≤ (1 - P).rank := by
    let f : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
    have hf : Function.Injective f := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
    have hsub : (1 - P).submatrix f f = (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
      ext r c
      have hne0 : (f r).1 ≠ 0 := by dsimp [f]; omega
      by_cases hrc : r = c
      · subst hrc; simp [P, hne0]
      · have hfrc : f r ≠ f c := fun h ↦ hrc (hf h)
        simp [P, hne0, hfrc, hrc]
    calc n - 1 = (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ).rank := by simp
      _ = ((1 - P).submatrix f f).rank := by rw [hsub]
      _ ≤ (1 - P).rank := Matrix.rank_submatrix_le (1 - P) f f
  have hdet : ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
      (Fin.castLE (by omega : n - 1 ≤ n))).det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨0, by omega⟩ fun i ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, P, Matrix.of_apply]
    by_cases hi : i.1 = 0
    · have h0 : Fin.castLE (by omega : n - 1 ≤ n) i =
          Fin.castLE (by omega : n - 1 ≤ n) ⟨0, by omega⟩ := Fin.ext hi
      simp [h0, Matrix.one_apply]
    · have hne : Fin.castLE (by omega : n - 1 ≤ n) i ≠
          Fin.castLE (by omega : n - 1 ≤ n) ⟨0, by omega⟩ :=
        fun h ↦ hi (by simpa using congrArg Fin.val h)
      simp [Matrix.one_apply_ne hne, hi]
  have hnot : ¬IsUnit ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
      (Fin.castLE (by omega : n - 1 ≤ n))) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  exact ⟨P, hP, hSc, le_antisymm hle hge, hdet, hnot⟩

/-- Universally quantified boundary statement over column-stochastic matrices (`n ≥ 2`): without
Lemma 1's no-zero-off-diagonal hypothesis or Lemma 2's symmetric-zero-pattern hypothesis,
`IsPropertySc (1 - P)` and `(1 - P).rank = n - 1` do not force nonsingularity of the leading
`(n - 1) × (n - 1)` principal minor. -/
theorem not_leadingMinor_isUnit_of_colStochastic_rank (n : ℕ) (hn : 2 ≤ n) :
    ¬ (∀ P : Matrix (Fin n) (Fin n) ℝ, P ∈ Matrix.colStochastic ℝ (Fin n) →
      IsPropertySc (1 - P) → (1 - P).rank = n - 1 →
      IsUnit ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
        (Fin.castLE (by omega : n - 1 ≤ n)))) := by
  intro hall
  obtain ⟨P, hP, hSc, hrank, _, hnot⟩ := singular_leadingMinor_of_isPropertySc_forall_ge_two n hn
  exact hnot (hall P hP hSc hrank)

/-- Universally quantified boundary statement over all property-`S_c` matrices (`n ≥ 2`): without
additional hypotheses such as Lemma 1's no-zero-off-diagonal condition, Lemma 2's symmetric
zero-entry pattern, or block irreducibility, `IsPropertySc A` and `A.rank = n - 1` do not force
nonsingularity of the leading `(n - 1) × (n - 1)` principal minor. -/
theorem not_leadingMinor_isUnit_of_isPropertySc_rank (n : ℕ) (hn : 2 ≤ n) :
    ¬ (∀ A : Matrix (Fin n) (Fin n) ℝ, IsPropertySc A → A.rank = n - 1 →
      IsUnit (A.submatrix (Fin.castLE (by omega : n - 1 ≤ n))
        (Fin.castLE (by omega : n - 1 ≤ n)))) := by
  intro hall
  obtain ⟨P, _, hSc, hrank, _, hnot⟩ := singular_leadingMinor_of_isPropertySc_forall_ge_two n hn
  exact hnot (hall (1 - P) hSc hrank)

/-- Contrast between `IsPropertySc` and `IsPropertySr` under `rankOneLastColShift`: whereas
`IsPropertySr A` with `A.rank = m + 1` makes `rankOneLastColShift A α` invertible for every
`α ≠ 0` (`isUnit_rankOneLastColShift_of_isPropertySr_of_rank`), reducible `S_c` matrices of rank
`m + 1` on `Fin (m + 2)` need not make `rankOneLastColShift A α` a unit (by
`IsPropertySc.isUnit_rankOneLastColShift_iff` whenever the leading minor vanishes). -/
theorem not_isUnit_rankOneLastColShift_of_isPropertySc_rank (m : ℕ) :
    ¬ (∀ (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (α : ℝ),
      IsPropertySc A → A.rank = m + 1 → α ≠ 0 → IsUnit (rankOneLastColShift A α)) := by
  intro hall
  obtain ⟨P, _, hSc, hrank, hdet, _⟩ := singular_leadingMinor_of_isPropertySc_fin_succ m
  exact ((hSc.isUnit_rankOneLastColShift_iff 1).mp (hall (1 - P) 1 hSc hrank one_ne_zero)).2 hdet

end BoundaryCounterexamples

section SufficientConditions

/-- A block-irreducible property-`S_c` matrix is a singular almost non-singular M-matrix (as is its
transpose). -/
theorem isAlmostNonsingularMMatrix_of_isPropertySc_of_isBlockIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsPropertySc A) (hirr : A.IsBlockIrreducible) :
    A.IsAlmostNonsingularMMatrix ∧ A.det = 0 := by
  have hZT : Aᵀ.IsZMatrix := (isPropertySc_iff.mp hA).2.1.transpose
  have hirrT : Aᵀ.IsBlockIrreducible := Matrix.isBlockIrreducible_transpose_iff.mpr hirr
  obtain ⟨hAT, hdetT⟩ := hZT.isAlmostNonsingularMMatrix_and_det_eq_zero_iff.mpr
    ⟨hirrT, 1, fun _ ↦ zero_lt_one, hA.transpose_mulVec_one⟩
  have hdet : A.det = 0 := by simpa using hdetT
  refine ⟨⟨(isPropertySc_iff.mp hA).2.1, hdet.ge, fun s hs hs_ne ↦ ?_⟩, hdet⟩
  rw [← Matrix.principalMinor_transpose]
  exact hAT.principalMinor_pos hs hs_ne

/-- Sufficient condition under block irreducibility: if `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`
has property `S_c` and is block-irreducible, then `A.rank = m`, all proper nonempty principal minors
of `A` are strictly positive, the leading `m × m` principal minor is strictly positive, and
`rankOneLastColShift A β` is a unit for every `β ≠ 0`. -/
theorem leadingMinor_pos_of_isPropertySc_of_isBlockIrreducible {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A)
    (hirr : A.IsBlockIrreducible) :
    A.rank = m ∧
      (∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s) ∧
      0 < (A.submatrix Fin.castSucc Fin.castSucc).det ∧
      ∀ β : ℝ, β ≠ 0 → IsUnit (rankOneLastColShift A β) := by
  have hrank : A.rank = m := by simpa using rank_of_isPropertySc_of_isBlockIrreducible hA hirr
  obtain ⟨hAlmost, _⟩ := isAlmostNonsingularMMatrix_of_isPropertySc_of_isBlockIrreducible hA hirr
  have hminors : ∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ →
      0 < A.principalMinor s := fun s hs hs_ne ↦ hAlmost.principalMinor_pos hs hs_ne
  have hlead : 0 < (A.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [det_submatrix_castSucc_eq_principalMinor]
    cases m with
    | zero =>
      have hsub : ({Fin.last 0}ᶜ : Finset (Fin 1)) = ∅ := by ext x; simp [Fin.eq_zero x]
      rw [hsub, Matrix.principalMinor_empty]; exact zero_lt_one
    | succ k =>
      have hne : ({Fin.last (k + 1)}ᶜ : Finset (Fin (k + 2))).Nonempty :=
        ⟨0, Finset.mem_compl.mpr (by simp [Fin.ext_iff])⟩
      have hnu : ({Fin.last (k + 1)}ᶜ : Finset (Fin (k + 2))) ≠ Finset.univ := fun h ↦
        (Finset.notMem_singleton.mp (Finset.mem_compl.mp (h ▸ Finset.mem_univ (Fin.last (k + 1)))))
          rfl
      exact hminors _ hne hnu
  exact ⟨hrank, hminors, hlead, fun β hβ ↦ (hA.isUnit_rankOneLastColShift_iff β).mpr ⟨hβ,
    hlead.ne'⟩⟩

/-- Characterization: if `A : Matrix ι ι ℝ` has both property `S_c` and property `S_r` (in
particular `A = 1 - P` for doubly stochastic `P`) and `A.rank = Fintype.card ι - 1`, then `A` is
block-irreducible. -/
theorem isBlockIrreducible_of_isPropertySc_of_isPropertySr_of_rank {ι : Type*} [Fintype ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hSc : IsPropertySc A) (hSr : IsPropertySr A)
    (hrank : A.rank = Fintype.card ι - 1) : A.IsBlockIrreducible := by
  classical
  refine ⟨‹Nonempty ι›, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
  have hcol_s : ∀ j ∈ s, ∑ i ∈ s, A i j = 0 := fun j hj ↦ by
    have htot := hSc.sum_col j
    have hsplit := Finset.sum_add_sum_compl s (fun i ↦ A i j)
    have hcompl : ∑ i ∈ sᶜ, A i j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_compl.mp hi) j hj
    linarith
  have hsum_ss : ∑ i ∈ s, ∑ j ∈ s, A i j = 0 := by
    calc ∑ i ∈ s, ∑ j ∈ s, A i j = ∑ j ∈ s, ∑ i ∈ s, A i j := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun j hj ↦ hcol_s j hj
  have hsum_sc : ∑ i ∈ s, ∑ j ∈ sᶜ, A i j = 0 := by
    have htot : ∑ i ∈ s, ∑ j : ι, A i j = 0 := Finset.sum_eq_zero fun i _ ↦ hSr.sum_row i
    have hsplit : ∑ i ∈ s, ((∑ j ∈ s, A i j) + ∑ j ∈ sᶜ, A i j) = 0 := by
      simpa [Finset.sum_add_sum_compl] using htot
    rw [Finset.sum_add_distrib, hsum_ss, zero_add] at hsplit; exact hsplit
  have hnonpos_row : ∀ i ∈ s, ∑ j ∈ sᶜ, A i j ≤ 0 := fun i hi ↦
    Finset.sum_nonpos fun j hj ↦ hSc.offDiag_nonpos (fun heq ↦ Finset.mem_compl.mp hj (heq ▸ hi))
  have hzero_sc : ∀ i ∈ s, ∀ j ∉ s, A i j = 0 := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonpos hnonpos_row).mp hsum_sc
    intro i hi j hj
    exact (Finset.sum_eq_zero_iff_of_nonpos fun j' hj' ↦
      hSc.offDiag_nonpos (fun heq ↦ Finset.mem_compl.mp hj' (heq ▸ hi))).mp
      (hrow i hi) j (Finset.mem_compl.mpr hj)
  exact not_rank_eq_of_block_zero_symm hSc hrank hs hs_ne hzero hzero_sc

/-- Under `IsPropertySc A ∧ IsPropertySr A ∧ A.rank = m` (in particular for doubly stochastic `P`),
every proper nonempty principal minor and the leading `m × m` principal minor are strictly
positive. -/
theorem leadingMinor_pos_of_isPropertySc_of_isPropertySr_of_rank {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSc : IsPropertySc A) (hSr : IsPropertySr A)
    (hrank : A.rank = m) :
    (∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s) ∧
      0 < (A.submatrix Fin.castSucc Fin.castSucc).det := by
  have hirr := isBlockIrreducible_of_isPropertySc_of_isPropertySr_of_rank hSc hSr
    (by simpa using hrank)
  have hres := leadingMinor_pos_of_isPropertySc_of_isBlockIrreducible hSc hirr
  exact ⟨hres.2.1, hres.2.2.1⟩

/-- Under `IsPropertySc A ∧ IsPropertySr A ∧ A.rank = m` (in particular for doubly stochastic `P`),
`rankOneLastColShift A β` is invertible for every `β ≠ 0`. -/
theorem isUnit_rankOneLastColShift_of_isPropertySc_of_isPropertySr_of_rank {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSc : IsPropertySc A) (hSr : IsPropertySr A)
    (hrank : A.rank = m) {β : ℝ} (hβ : β ≠ 0) : IsUnit (rankOneLastColShift A β) := by
  have hirr := isBlockIrreducible_of_isPropertySc_of_isPropertySr_of_rank hSc hSr
    (by simpa using hrank)
  exact (leadingMinor_pos_of_isPropertySc_of_isBlockIrreducible hSc hirr).2.2.2 β hβ

private lemma adjugate_ne_zero_of_rank_eq_card_sub_one {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field K] {A : Matrix ι ι K} (hrank : A.rank = Fintype.card ι - 1) :
    A.adjugate ≠ 0 := by
  obtain ⟨V, U, e, _, _, hVU⟩ := A.exists_rank_normal_form
  have hcard1 : Fintype.card ι - A.rank = 1 := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos; omega
  let k₀ : Fin (Fintype.card ι - A.rank) := ⟨0, by omega⟩
  let D : Matrix (Fin A.rank ⊕ Fin (Fintype.card ι - A.rank))
      (Fin A.rank ⊕ Fin (Fintype.card ι - A.rank)) K := Matrix.fromBlocks 1 0 0 0
  have hsub1 : Subsingleton (Fin (Fintype.card ι - A.rank)) :=
    Fin.subsingleton_iff_le_one.mpr hcard1.le
  have hupd : D.updateRow (Sum.inr k₀) (Pi.single (Sum.inr k₀) (1 : K)) = 1 := by
    ext (r | r) (c | c)
    · by_cases hrc : r = c <;> simp [D, hrc, Matrix.one_apply]
    · simp [D]
    · have hr : r = k₀ := Subsingleton.elim r k₀; subst hr; simp
    · have hr : r = k₀ := Subsingleton.elim r k₀; have hc : c = k₀ := Subsingleton.elim c k₀
      subst hr; subst hc; simp
  have hDadj : D.adjugate (Sum.inr k₀) (Sum.inr k₀) = 1 := by
    rw [Matrix.adjugate_apply, hupd, Matrix.det_one]
  have hVUadj : (V * A * U).adjugate ≠ 0 := by
    rw [hVU, Matrix.adjugate_submatrix_equiv_self]
    intro hzero
    have h0 := congr_fun₂ hzero (e.symm (Sum.inr k₀)) (e.symm (Sum.inr k₀))
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.zero_apply] at h0
    exact one_ne_zero (hDadj.symm.trans h0)
  intro hA0; apply hVUadj
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hA0, Matrix.zero_mul,
    Matrix.mul_zero]

private lemma adjugate_diag_eq_principalMinor_compl {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (k : ι) :
    A.adjugate k k = A.principalMinor ({k}ᶜ) := by
  let e : ↥({k}ᶜ : Finset ι) ⊕ Unit ≃ ι :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ k)
      invFun := fun x ↦ if hx : x = k then Sum.inr () else Sum.inl ⟨x, by simp [hx]⟩
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨⟩
        · simp [Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)]
        · simp
      right_inv := fun x ↦ by by_cases hx : x = k <;> simp [hx] }
  rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e]
  have hblocks :
      (A.updateRow k (Pi.single k (1 : R))).submatrix e e =
        Matrix.fromBlocks (A.submatrix (Subtype.val : ↥({k}ᶜ : Finset ι) → ι) Subtype.val)
          (Matrix.of fun (r : ({k}ᶜ : Finset ι)) (_ : Unit) ↦ A r.1 k) 0 1 := by
    ext (r | ⟨⟩) (c | ⟨⟩)
    · exact congrFun
        (Matrix.updateRow_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2))) c.1
    · exact congrFun
        (Matrix.updateRow_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2))) k
    · change (A.updateRow k (Pi.single k (1 : R))) k c.1 = 0
      rw [Matrix.updateRow_self,
        Pi.single_eq_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp c.2))]
    · change (A.updateRow k (Pi.single k (1 : R))) k k = 1
      rw [Matrix.updateRow_self, Pi.single_eq_same]
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, ← Matrix.principalMinor_def]

/-- Even without block irreducibility, every property-`S_c` matrix of rank `Fintype.card ι - 1`
has at least one strictly positive complementary `(n - 1) × (n - 1)` principal minor
`A.principalMinor {k}ᶜ`. -/
theorem exists_principalMinor_compl_pos_of_isPropertySc_of_rank {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsPropertySc A)
    (hrank : A.rank = Fintype.card ι - 1) : ∃ k : ι, 0 < A.principalMinor {k}ᶜ := by
  have hnull := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  have hdom : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi ℝ
  change Aᵀ.rank + Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) =
    Module.finrank ℝ (ι → ℝ) at hnull
  rw [hdom, Matrix.rank_transpose, hrank] at hnull
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hker_dim : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = 1 := by omega
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1ne : (1 : ι → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨i₀, one_ne_zero⟩
  have hspan_le : Submodule.span ℝ ({(1 : ι → ℝ)} : Set (ι → ℝ)) ≤
      LinearMap.ker Aᵀ.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hA.transpose_mulVec_one
  have hker_eq : Submodule.span ℝ ({(1 : ι → ℝ)} : Set (ι → ℝ)) = LinearMap.ker Aᵀ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton h1ne, hker_dim])
  have hdet0 : A.det = 0 := by
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, h1ne, hA.transpose_mulVec_one⟩
  have hadj_mul : Aᵀ * A.adjugateᵀ = 0 := by
    rw [← Matrix.transpose_mul, Matrix.adjugate_mul, hdet0, zero_smul, Matrix.transpose_zero]
  have hadj_const : ∀ i j : ι, A.adjugate i j = A.adjugate i i := by
    intro i j
    have hmul : Aᵀ *ᵥ A.adjugate i = 0 := by
      ext l; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun₂ hadj_mul l i
    have hmem : A.adjugate i ∈ Submodule.span ℝ ({(1 : ι → ℝ)} : Set (ι → ℝ)) := by
      rw [hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hmul
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [show A.adjugate i j = c by simpa using (congrFun hc j).symm,
      show A.adjugate i i = c by simpa using (congrFun hc i).symm]
  have hadj_ne : A.adjugate ≠ 0 := adjugate_ne_zero_of_rank_eq_card_sub_one hrank
  have hex : ∃ i j : ι, A.adjugate i j ≠ 0 := by
    by_contra hno; push Not at hno; exact hadj_ne (Matrix.ext fun i j ↦ hno i j)
  obtain ⟨k, j, hkj⟩ := hex
  rw [hadj_const k j, adjugate_diag_eq_principalMinor_compl] at hkj
  have hM : Aᵀ.IsMMatrix :=
    (isPropertySc_iff.mp hA).2.1.transpose.isMMatrix_of_exists_pos_mulVec_eq_zero
      ⟨1, fun _ ↦ zero_lt_one, hA.transpose_mulVec_one⟩
  have hnonneg : 0 ≤ A.principalMinor {k}ᶜ := by
    rw [← Matrix.principalMinor_transpose]; exact hM.principalMinor_nonneg {k}ᶜ
  exact ⟨k, lt_of_le_of_ne hnonneg hkj.symm⟩

/-- For any `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` with `IsPropertySc A` and `A.rank = m`,
there exists `k : Fin (m + 1)` such that `A.principalMinor {k}ᶜ ≠ 0`. -/
theorem exists_principalMinor_compl_ne_zero_of_isPropertySc_of_rank {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) (hrank : A.rank = m) :
    ∃ k : Fin (m + 1), A.principalMinor {k}ᶜ ≠ 0 := by
  obtain ⟨k, hk⟩ :=
    exists_principalMinor_compl_pos_of_isPropertySc_of_rank hA (by simpa using hrank)
  exact ⟨k, hk.ne'⟩

/-- Permutation repair: for any `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` with `IsPropertySc A`
and `A.rank = m`, there exists a simultaneous row-and-column permutation `σ` such that
`A.submatrix σ σ` still has property `S_c` and rank `m`, its leading `m × m` principal minor is
strictly positive, and `rankOneLastColShift (A.submatrix σ σ) β` is a unit for all `β ≠ 0`. -/
theorem exists_perm_leadingMinor_pos_of_isPropertySc_of_rank {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) (hrank : A.rank = m) :
    ∃ σ : Equiv.Perm (Fin (m + 1)),
      IsPropertySc (A.submatrix σ σ) ∧ (A.submatrix σ σ).rank = m ∧
        0 < ((A.submatrix σ σ).submatrix Fin.castSucc Fin.castSucc).det ∧
        ∀ β : ℝ, β ≠ 0 → IsUnit (rankOneLastColShift (A.submatrix σ σ) β) := by
  obtain ⟨k, hk⟩ :=
    exists_principalMinor_compl_pos_of_isPropertySc_of_rank hA (by simpa using hrank)
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
  have hScσ : IsPropertySc (A.submatrix σ σ) := (isPropertySc_submatrix_equiv σ).mpr hA
  have hrankσ : (A.submatrix σ σ).rank = m := by simpa [Matrix.rank_submatrix] using hrank
  have hmap : ({Fin.last m}ᶜ : Finset (Fin (m + 1))).map σ.toEmbedding = {k}ᶜ := by
    ext x; rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simp only [Finset.mem_compl, Finset.mem_singleton] at ha ⊢
      intro hswap; apply ha; simpa [σ] using congrArg σ hswap
    · intro hx
      simp only [Finset.mem_compl, Finset.mem_singleton] at hx
      refine ⟨σ x, Finset.mem_compl.mpr ?_, by simp [σ]⟩
      simp only [Finset.mem_singleton]
      intro hswap; apply hx; simpa [σ] using congrArg σ hswap
  have hlead : 0 < ((A.submatrix σ σ).submatrix Fin.castSucc Fin.castSucc).det := by
    rw [det_submatrix_castSucc_eq_principalMinor]
    change 0 < (A.submatrix σ.toEmbedding σ.toEmbedding).principalMinor {Fin.last m}ᶜ
    rw [Matrix.principalMinor_submatrix, hmap]; exact hk
  exact ⟨σ, hScσ, hrankσ, hlead, fun β hβ ↦ (hScσ.isUnit_rankOneLastColShift_iff β).mpr ⟨hβ,
    hlead.ne'⟩⟩

end SufficientConditions

section CorollaryFour

private lemma isBlockIrreducible_of_no_zero_offDiag {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hoff : ∀ i j : ι, i ≠ j → A i j ≠ 0) : A.IsBlockIrreducible := by
  refine ⟨‹Nonempty ι›, fun ⟨s, ⟨j, hj⟩, hs_ne, hzero⟩ ↦ ?_⟩
  have hex : ∃ i : ι, i ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi⟩ := hex
  exact hoff i j (fun heq ↦ hi (heq ▸ hj)) (hzero i hi j hj)

/-- Corollary 4 (`dipa_algorithm_revised_final.tex:384-386`, contextual to Lemma 1 at `365-382`):
if `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` has property `S_c` and no zero off-diagonal entries,
then `A.rank = m`, the leading `m × m` principal minor is strictly positive and invertible, and
every proper nonempty principal minor of `A` is strictly positive. -/
theorem corollary4_leadingMinor_nonsingular_of_no_zero_offDiag {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A)
    (hoff : ∀ i j : Fin (m + 1), i ≠ j → A i j ≠ 0) :
    A.rank = m ∧
      0 < (A.submatrix Fin.castSucc Fin.castSucc).det ∧
      IsUnit (A.submatrix Fin.castSucc Fin.castSucc) ∧
      ∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s := by
  have hirr : A.IsBlockIrreducible := isBlockIrreducible_of_no_zero_offDiag hoff
  obtain ⟨hrank, hminors, hlead, _⟩ :=
    leadingMinor_pos_of_isPropertySc_of_isBlockIrreducible hA hirr
  have hunit : IsUnit (A.submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hlead.ne'
  exact ⟨hrank, hlead, hunit, hminors⟩

/-- Corollary 4 (`dipa_algorithm_revised_final.tex:384-386`), general
`[Fintype ι] [LinearOrder ι] [Nonempty ι]` version: if a property-`S_c` matrix `A` has no zero
off-diagonal entries, then `A.rank = Fintype.card ι - 1`, every proper nonempty principal minor is
strictly positive, and the complementary `(n - 1) × (n - 1)` submatrix at the maximum index is
invertible. -/
theorem corollary4_leadingMinor_nonsingular_of_no_zero_offDiag_general {ι : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsPropertySc A)
    (hoff : ∀ i j : ι, i ≠ j → A i j ≠ 0) :
    A.rank = Fintype.card ι - 1 ∧
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s) ∧
      ∀ iMax : ι, (∀ j : ι, j ≤ iMax) →
        IsUnit (A.submatrix (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι)
          (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι)) := by
  have hirr : A.IsBlockIrreducible := isBlockIrreducible_of_no_zero_offDiag hoff
  have hrank : A.rank = Fintype.card ι - 1 := rank_of_isPropertySc_of_isBlockIrreducible hA hirr
  have hAlmost := (isAlmostNonsingularMMatrix_of_isPropertySc_of_isBlockIrreducible hA hirr).1
  have hminors : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s :=
    fun s hs hs_ne ↦ hAlmost.principalMinor_pos hs hs_ne
  refine ⟨hrank, hminors, fun iMax _ ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.principalMinor_def, isUnit_iff_ne_zero]
  by_cases hcard : ({iMax}ᶜ : Finset ι) = ∅
  · rw [hcard, Matrix.principalMinor_empty]; exact one_ne_zero
  · have hne : ({iMax}ᶜ : Finset ι).Nonempty := Finset.nonempty_iff_ne_empty.mpr hcard
    have hnu : ({iMax}ᶜ : Finset ι) ≠ Finset.univ := fun h ↦
      (Finset.notMem_singleton.mp (Finset.mem_compl.mp (h ▸ Finset.mem_univ iMax))) rfl
    exact (hminors _ hne hnu).ne'

end CorollaryFour

section LemmaTwoSymmZeroPattern

private lemma det_castLE_ne_zero_of_proper_minors_pos {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hminors : ∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s)
    {k : ℕ} (hk : k ≤ m) :
    (A.submatrix (Fin.castLE (Nat.le_succ_of_le hk))
      (Fin.castLE (Nat.le_succ_of_le hk))).det ≠ 0 := by
  cases k with
  | zero => rw [Matrix.det_isEmpty]; exact one_ne_zero
  | succ k' =>
    let f : Fin (k' + 1) → Fin (m + 1) := Fin.castLE (Nat.le_succ_of_le hk)
    let s : Finset (Fin (m + 1)) := Finset.univ.image f
    have hlt : ∀ x : s, x.1.1 < k' + 1 := fun ⟨x, hx⟩ ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    let e : Fin (k' + 1) ≃ s :=
      { toFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
        invFun := fun x ↦ ⟨x.1.1, hlt x⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    have hdet : (A.submatrix f f).det = A.principalMinor s := by
      rw [Matrix.principalMinor_def,
        ← Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val),
        Matrix.submatrix_submatrix]
      rfl
    have hne : s.Nonempty := ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩
    have hnu : s ≠ Finset.univ := fun huniv ↦ by
      rcases Finset.mem_image.mp (huniv ▸ Finset.mem_univ (Fin.last m)) with ⟨y, _, hy⟩
      have hval := congrArg Fin.val hy; dsimp [f] at hval; omega
    rw [hdet]; exact (hminors s hne hnu).ne'

/-- Block irreducibility from symmetric zero-entry pattern
(`dipa_algorithm_revised_final.tex:392-395`): if `A : Matrix ι ι ℝ` has property `S_c`,
symmetric zero pattern (`A i j = 0 ↔ A j i = 0`), and `A.rank = Fintype.card ι - 1`, then `A` is
block-irreducible. -/
theorem isBlockIrreducible_of_isPropertySc_of_symm_zero_pattern_of_rank {ι : Type*} [Fintype ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsPropertySc A)
    (hsymm : ∀ i j : ι, A i j = 0 ↔ A j i = 0) (hrank : A.rank = Fintype.card ι - 1) :
    A.IsBlockIrreducible := by
  classical
  refine ⟨‹Nonempty ι›, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
  exact not_rank_eq_of_block_zero_symm hA hrank hs hs_ne hzero
    fun i hi j hj ↦ (hsymm i j).mpr (hzero j hj i hi)

/-- Sharp form of Lemma 2 (`dipa_algorithm_revised_final.tex:392-395`) on `Fin (m + 1)` without
requiring `A ≠ 0` (covering `m = 0` where the `0 × 0` leading minor has determinant `1`): if
`IsPropertySc A`, `A i j = 0 ↔ A j i = 0`, and `A.rank = m`, then `A` is block-irreducible, the
leading `m × m` minor is positive and invertible, all proper nonempty principal minors are positive,
and `A` has a unique unit-lower LU factorization with `0 < U i i` for all `i < Fin.last m` and
`U (Fin.last m) (Fin.last m) = 0`. -/
theorem lemma2_leadingMinor_pos_of_isPropertySc_of_symm_zero_pattern {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A)
    (hsymm : ∀ i j : Fin (m + 1), A i j = 0 ↔ A j i = 0) (hrank : A.rank = m) :
    A.IsBlockIrreducible ∧
      0 < (A.submatrix Fin.castSucc Fin.castSucc).det ∧
      IsUnit (A.submatrix Fin.castSucc Fin.castSucc) ∧
      (∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s) ∧
      (∃! LU : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        IsUnitLowerUpperFactor A LU.1 LU.2) ∧
      ∀ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsUnitLowerUpperFactor A L U →
        (∀ i < Fin.last m, 0 < U i i) ∧ U (Fin.last m) (Fin.last m) = 0 := by
  have hirr : A.IsBlockIrreducible :=
    isBlockIrreducible_of_isPropertySc_of_symm_zero_pattern_of_rank hA hsymm (by simpa using hrank)
  obtain ⟨_, hminors, hlead, _⟩ := leadingMinor_pos_of_isPropertySc_of_isBlockIrreducible hA hirr
  have hunit : IsUnit (A.submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hlead.ne'
  have hdet : ∀ (k : ℕ) (hk : k ≤ m),
      (A.submatrix (Fin.castLE (Nat.le_succ_of_le hk))
        (Fin.castLE (Nat.le_succ_of_le hk))).det ≠ 0 :=
    fun _ hk ↦ det_castLE_ne_zero_of_proper_minors_pos hminors hk
  obtain ⟨L₀, U₀, hLU₀, _, _, _, _, _⟩ := exists_lu_with_props_of_isPropertySc hA
  have hexuniq : ∃! LU : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsUnitLowerUpperFactor A LU.1 LU.2 := by
    refine ⟨(L₀, U₀), hLU₀, fun ⟨L, U⟩ hLU ↦ ?_⟩
    obtain ⟨hL, hU⟩ := eq_of_isUnitLowerUpperFactor_of_leadingMinors_ne_zero hLU₀ hLU hdet
    exact Prod.ext hL.symm hU.symm
  refine ⟨hirr, hlead, hunit, hminors, hexuniq, fun L U hLU ↦ ?_⟩
  have hUne := (forall_diag_lt_last_ne_zero_iff_forall_leadingMinor_ne_zero hLU).mpr hdet
  obtain ⟨_, _, hlast, hdiag, _⟩ := lu_props_of_isPropertySc_of_leadingMinors_ne_zero hA hLU hdet
  exact ⟨fun i hi ↦ lt_of_le_of_ne (hdiag i) (hUne i hi).symm, hlast⟩

/-- Lemma 2 (`dipa_algorithm_revised_final.tex:392-395`) on `Fin (m + 1)`: if `A ≠ 0` has
property `S_c`, symmetric zero pattern, and rank `m`, then `A` is block-irreducible, the leading
`m × m` minor is positive and invertible, all proper nonempty principal minors are positive, and
`A` admits a unique unit-lower LU factorization with `0 < U i i` for `i < Fin.last m` and
`U (Fin.last m) (Fin.last m) = 0`. -/
theorem lemma2_leadingMinor_nonsingular_of_isPropertySc {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySc A) (_hAne : A ≠ 0)
    (hsymm : ∀ i j : Fin (m + 1), A i j = 0 ↔ A j i = 0) (hrank : A.rank = m) :
    A.IsBlockIrreducible ∧
      0 < (A.submatrix Fin.castSucc Fin.castSucc).det ∧
      IsUnit (A.submatrix Fin.castSucc Fin.castSucc) ∧
      (∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s) ∧
      (∃! LU : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        IsUnitLowerUpperFactor A LU.1 LU.2) ∧
      ∀ L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsUnitLowerUpperFactor A L U →
        (∀ i < Fin.last m, 0 < U i i) ∧ U (Fin.last m) (Fin.last m) = 0 :=
  lemma2_leadingMinor_pos_of_isPropertySc_of_symm_zero_pattern hA hsymm hrank

/-- Lemma 2 (`dipa_algorithm_revised_final.tex:392-395`), general
`[Fintype ι] [LinearOrder ι] [Nonempty ι]` version via `Fintype.orderIsoFinOfCardEq`. -/
theorem lemma2_leadingMinor_nonsingular_of_isPropertySc_general {ι : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsPropertySc A) (_hAne : A ≠ 0)
    (hsymm : ∀ i j : ι, A i j = 0 ↔ A j i = 0) (hrank : A.rank = Fintype.card ι - 1) :
    A.IsBlockIrreducible ∧
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s) ∧
      (∀ iMax : ι, (∀ j : ι, j ≤ iMax) →
        0 < (A.submatrix (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι)
          (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι)).det ∧
        IsUnit (A.submatrix (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι)
          (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι))) ∧
      (∃! LU : Matrix ι ι ℝ × Matrix ι ι ℝ, IsUnitLowerUpperFactor A LU.1 LU.2) ∧
      ∀ L U : Matrix ι ι ℝ, IsUnitLowerUpperFactor A L U →
        (∀ i : ι, (∃ j : ι, i < j) → 0 < U i i) ∧
        ∀ i : ι, (∀ j : ι, j ≤ i) → U i i = 0 := by
  let m : ℕ := Fintype.card ι - 1
  let e : Fin (m + 1) ≃o ι :=
    Fintype.orderIsoFinOfCardEq ι (Nat.sub_add_cancel Fintype.card_pos).symm
  have hA' : IsPropertySc (A.submatrix e e) := (isPropertySc_submatrix_equiv e.toEquiv).mpr hA
  have hrank' : (A.submatrix e e).rank = m :=
    (Matrix.rank_submatrix A e.toEquiv e.toEquiv).trans hrank
  obtain ⟨hirr', _, _, hminors', hexuniq', hprops'⟩ :=
    lemma2_leadingMinor_pos_of_isPropertySc_of_symm_zero_pattern hA'
      (fun i j ↦ hsymm (e i) (e j)) hrank'
  have hirr : A.IsBlockIrreducible :=
    (Matrix.isBlockIrreducible_submatrix_equiv_iff e.toEquiv).mp hirr'
  have hminors : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s := by
    intro s hs hs_ne
    have hnu : s.map e.symm.toEquiv.toEmbedding ≠ Finset.univ := fun huniv ↦ hs_ne (by
      ext x; rcases Finset.mem_map.mp (huniv ▸ Finset.mem_univ (e.symm x)) with ⟨y, hy, hyx⟩
      simpa [e.symm.injective hyx] using hy)
    have hpm : (A.submatrix e e).principalMinor (s.map e.symm.toEquiv.toEmbedding) =
        A.principalMinor s := by
      change (A.submatrix e.toEquiv.toEmbedding e.toEquiv.toEmbedding).principalMinor
        (s.map e.symm.toEquiv.toEmbedding) = A.principalMinor s
      rw [Matrix.principalMinor_submatrix]; congr 1; ext x; simp
    rw [← hpm]; exact hminors' _ hs.map hnu
  have hsubA : (A.submatrix e e).submatrix e.symm e.symm = A := by ext i j; simp
  have hexuniq : ∃! LU : Matrix ι ι ℝ × Matrix ι ι ℝ, IsUnitLowerUpperFactor A LU.1 LU.2 := by
    obtain ⟨⟨L₀', U₀'⟩, hLU₀', huniq'⟩ := hexuniq'
    dsimp only at hLU₀'
    refine ⟨(L₀'.submatrix e.symm e.symm, U₀'.submatrix e.symm e.symm),
      by simpa only [hsubA] using hLU₀'.submatrix_orderIso e.symm, fun ⟨L, U⟩ hLU ↦ ?_⟩
    have hEq := huniq' (L.submatrix e e, U.submatrix e e) (hLU.submatrix_orderIso e)
    have hL : L.submatrix e e = L₀' := congrArg Prod.fst hEq
    have hU : U.submatrix e e = U₀' := congrArg Prod.snd hEq
    refine Prod.ext ?_ ?_
    · rw [← hL]; ext i j; simp
    · rw [← hU]; ext i j; simp
  refine ⟨hirr, hminors, fun iMax _ ↦ ?_, hexuniq, fun L U hLU ↦ ?_⟩
  · have hpos : 0 < (A.submatrix (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι)
        (Subtype.val : ↥({iMax}ᶜ : Finset ι) → ι)).det := by
      rw [← Matrix.principalMinor_def]
      by_cases hcard : ({iMax}ᶜ : Finset ι) = ∅
      · rw [hcard, Matrix.principalMinor_empty]; exact zero_lt_one
      · have hnu : ({iMax}ᶜ : Finset ι) ≠ Finset.univ := fun h ↦
          (Finset.notMem_singleton.mp (Finset.mem_compl.mp (h ▸ Finset.mem_univ iMax))) rfl
        exact hminors _ (Finset.nonempty_iff_ne_empty.mpr hcard) hnu
    refine ⟨hpos, ?_⟩; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hpos.ne'
  · obtain ⟨hU'pos, hU'last⟩ :=
    hprops' (L.submatrix e e) (U.submatrix e e) (hLU.submatrix_orderIso e)
    refine ⟨fun i ⟨j, hij⟩ ↦ ?_, fun i hi ↦ ?_⟩
    · simpa using hU'pos (e.symm i) (lt_of_lt_of_le (e.symm.strictMono hij) (Fin.le_last _))
    · have hlast : e.symm i = Fin.last m :=
        le_antisymm (Fin.le_last _) (e.le_symm_apply.mpr (hi (e (Fin.last m))))
      rw [← hlast] at hU'last; simpa using hU'last

/-- Dual of Lemma 2 (`dipa_algorithm_revised_final.tex:392-395`) for property `S_r` matrices on
`Fin (m + 1)`. -/
theorem lemma2_leadingMinor_nonsingular_of_isPropertySr {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A) (hAne : A ≠ 0)
    (hsymm : ∀ i j : Fin (m + 1), A i j = 0 ↔ A j i = 0) (hrank : A.rank = m) :
    A.IsBlockIrreducible ∧
      0 < (A.submatrix Fin.castSucc Fin.castSucc).det ∧
      IsUnit (A.submatrix Fin.castSucc Fin.castSucc) ∧
      ∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s := by
  obtain ⟨hirrT, hleadT, _, hminorsT, _⟩ := lemma2_leadingMinor_nonsingular_of_isPropertySc
    (isPropertySr_iff_transpose_isPropertySc.mp hA) (mt Matrix.transpose_eq_zero.mp hAne)
    (fun i j ↦ hsymm j i) ((Matrix.rank_transpose A).trans hrank)
  have htr : Aᵀ.submatrix Fin.castSucc Fin.castSucc = (A.submatrix Fin.castSucc Fin.castSucc)ᵀ :=
    rfl
  have hlead : 0 < (A.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [← Matrix.det_transpose, ← htr]; exact hleadT
  have hunit : IsUnit (A.submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hlead.ne'
  refine ⟨Matrix.isBlockIrreducible_transpose_iff.mp hirrT, hlead, hunit, fun s hs hs_ne ↦ ?_⟩
  rw [← Matrix.principalMinor_transpose]; exact hminorsT s hs hs_ne

end LemmaTwoSymmZeroPattern

section EquivalentObjectives

private def shiftConjRight (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if j = Fin.last m then 1 else if i = j then 1 else 0

private def shiftConjLeft (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = Fin.last m then -1 else 0

private lemma sum_shiftConjLeft_row (m : ℕ) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), shiftConjLeft m i j = if i = Fin.last m then 1 else 0 := by
  by_cases hi : i = Fin.last m
  · subst hi; rw [Finset.sum_eq_single (Fin.last m)]
    · simp [shiftConjLeft]
    · intro j _ hj; simp [shiftConjLeft, hj, hj.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m)),
      ← Finset.add_sum_erase (Finset.univ.erase (Fin.last m)) _
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
    have h0 : ∑ j ∈ (Finset.univ.erase (Fin.last m)).erase i, shiftConjLeft m i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [shiftConjLeft, hj1.symm, hj2]
    rw [h0]; simp [shiftConjLeft, hi]

private lemma shiftConjLeft_mul_shiftConjRight (m : ℕ) :
    shiftConjLeft m * shiftConjRight m = 1 := by
  ext i k; rw [Matrix.mul_apply]
  by_cases hk : k = Fin.last m
  · subst hk
    simp_rw [show ∀ j, shiftConjRight m j (Fin.last m) = 1 from fun j ↦ by simp [shiftConjRight],
      mul_one, sum_shiftConjLeft_row m i, Matrix.one_apply]
  · rw [Finset.sum_eq_single k]
    · simp [shiftConjLeft, shiftConjRight, hk, Matrix.one_apply]
    · intro j _ hj; simp [shiftConjRight, hk, hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma shiftConjRight_mul_shiftConjLeft (m : ℕ) :
    shiftConjRight m * shiftConjLeft m = 1 := by
  ext i k; rw [Matrix.mul_apply]
  by_cases hi : i = Fin.last m
  · subst hi; rw [Finset.sum_eq_single (Fin.last m)]
    · by_cases hk : k = Fin.last m <;>
        simp [shiftConjRight, shiftConjLeft, hk, Matrix.one_apply, eq_comm]
    · intro j _ hj; simp [shiftConjRight, hj, hj.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m)),
      Finset.sum_eq_single i]
    · by_cases hk : k = Fin.last m <;>
        simp [shiftConjRight, shiftConjLeft, hi, hk, Matrix.one_apply, eq_comm]
    · intro j hj hji
      simp [shiftConjRight, (Finset.mem_erase.mp hj).1, hji.symm]
    · intro hm; exact (hm (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).elim

private lemma charpoly_fin_one_of_const (c : ℝ) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).charpoly = Polynomial.X - Polynomial.C c := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ c) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  rw [hdiag, Matrix.charpoly_diagonal]; simp

private noncomputable def shiftConjReduced {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (shiftConjLeft m * A * shiftConjRight m).submatrix Fin.castSucc Fin.castSucc

private lemma shiftConj_mul_add_smul_vecMulVec_one {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A *ᵥ 1 = 0) (w : Fin (m + 1) → ℝ)
    (α : ℝ) :
    let M := A + α • Matrix.vecMulVec 1 w
    let L := shiftConjLeft m
    let R := shiftConjRight m
    (L * M * R).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks (shiftConjReduced A) 0
        (Matrix.of fun (_ : Fin 1) (c : Fin m) ↦ (L * M * R) (Fin.last m) c.castSucc)
        (Matrix.of fun _ _ : Fin 1 ↦ α * (w ⬝ᵥ 1)) := by
  intro M L R
  have hAQ_last : ∀ r, (A * R) r (Fin.last m) = 0 := fun r ↦ by
    rw [Matrix.mul_apply]
    have hmul : ∑ j, A r j * R j (Fin.last m) = (A *ᵥ 1) r :=
      Finset.sum_congr rfl fun j _ ↦ by simp [R, shiftConjRight]
    rw [hmul, hA, Pi.zero_apply]
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := α • Matrix.vecMulVec 1 w
  have hW_const : ∀ (r k : Fin (m + 1)), (W * R) r k =
      if k = Fin.last m then α * (w ⬝ᵥ 1) else α * w k := fun r k ↦ by
    rw [Matrix.mul_apply]
    simp only [W, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply, smul_eq_mul]
    by_cases hk : k = Fin.last m
    · subst hk; simp [R, shiftConjRight, dotProduct, Finset.mul_sum]
    · rw [Finset.sum_eq_single k]
      · simp [R, shiftConjRight, hk]
      · intro j _ hj; simp [R, shiftConjRight, hk, hj]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hL_shift : ∀ (i k : Fin (m + 1)), (L * (W * R)) i k =
        if i = Fin.last m then (if k = Fin.last m then α * (w ⬝ᵥ 1) else α * w k) else 0 := by
    intro i k; rw [Matrix.mul_apply]
    have hconst : ∑ j, L i j * (W * R) j k =
        (∑ j, L i j) * (if k = Fin.last m then α * (w ⬝ᵥ 1) else α * w k) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hW_const j k]
    rw [hconst, sum_shiftConjLeft_row m i]; by_cases hi : i = Fin.last m <;> simp [hi]
  have hsplit : L * M * R = L * A * R + L * (W * R) := by
    simp only [M, W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hLAR_last : ∀ i, (L * A * R) i (Fin.last m) = 0 := fun i ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hAQ_last r, mul_zero]
  have he_inl : ∀ r : Fin m, finSumFinEquiv (Sum.inl r) = r.castSucc := fun r ↦
    Fin.ext (by simp [finSumFinEquiv_apply_left])
  have he_inr : ∀ z : Fin 1, finSumFinEquiv (Sum.inr z) = Fin.last m := fun z ↦
    Fin.ext (by rw [Fin.eq_zero z]; simp [finSumFinEquiv_apply_right])
  ext (r | r) (c | c)
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inl,
      Matrix.fromBlocks_apply₁₁, shiftConjReduced]
    rw [hsplit, Matrix.add_apply, hL_shift, ite_eq_right (Fin.castSucc_lt_last r).ne, add_zero]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inl, he_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [hsplit, Matrix.add_apply, hLAR_last, hL_shift, ite_eq_right (Fin.castSucc_lt_last r).ne,
      zero_add]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inl, he_inr,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    rw [hsplit, Matrix.add_apply, hLAR_last, hL_shift, ite_eq_left rfl, ite_eq_left rfl, zero_add]

private lemma charpoly_and_det_shiftConj {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A *ᵥ 1 = 0) (w : Fin (m + 1) → ℝ)
    (α : ℝ) :
    (A + α • Matrix.vecMulVec 1 w).charpoly =
        (shiftConjReduced A).charpoly * (Polynomial.X - Polynomial.C (α * (w ⬝ᵥ 1))) ∧
      (A + α • Matrix.vecMulVec 1 w).det = (α * (w ⬝ᵥ 1)) * (shiftConjReduced A).det := by
  let M := A + α • Matrix.vecMulVec 1 w
  let L := shiftConjLeft m
  let R := shiftConjRight m
  have hcp_eq : M.charpoly = (L * M * R).charpoly := by
    calc M.charpoly = (M * (R * L)).charpoly := by rw [shiftConjRight_mul_shiftConjLeft, mul_one]
      _ = ((M * R) * L).charpoly := by rw [Matrix.mul_assoc]
      _ = (L * (M * R)).charpoly := Matrix.charpoly_mul_comm (M * R) L
      _ = (L * M * R).charpoly := by rw [Matrix.mul_assoc]
  have hdet_eq : M.det = (L * M * R).det := by
    calc M.det = (L * R).det * M.det := by
          rw [shiftConjLeft_mul_shiftConjRight, Matrix.det_one, one_mul]
      _ = (L.det * M.det) * R.det := by rw [Matrix.det_mul]; ring
      _ = (L * M * R).det := by rw [Matrix.det_mul, Matrix.det_mul]
  have hblk := shiftConj_mul_add_smul_vecMulVec_one hA w α
  constructor
  · rw [hcp_eq, ← Matrix.charpoly_reindex finSumFinEquiv.symm (L * M * R), hblk,
      Matrix.charpoly_fromBlocks_zero₁₂, charpoly_fin_one_of_const]
  · rw [hdet_eq, ← Matrix.det_reindex_self finSumFinEquiv.symm (L * M * R), hblk,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    simp [mul_comm]

private lemma allOnes_eq_vecMulVec (m : ℕ) :
    (Matrix.of fun _ _ : Fin (m + 1) ↦ (1 : ℝ)) = Matrix.vecMulVec 1 1 := by
  ext i j; rw [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.one_apply, Pi.one_apply, one_mul]

private lemma rankOneLastColShift_eq_add_smul_vecMulVec {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (α : ℝ) :
    rankOneLastColShift A α = A + α • Matrix.vecMulVec 1 (Pi.single (Fin.last m) (1 : ℝ)) := by
  ext i j
  rw [rankOneLastColShift_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, one_mul, smul_eq_mul]
  by_cases hj : j = Fin.last m <;> simp [hj]

/-- Section 3.2 characteristic-polynomial and determinant shift identity
(`dipa_algorithm_revised_final.tex:399-415`): whenever `A *ᵥ 1 = 0`, shifting `A` by any rank-one
matrix `α • Matrix.vecMulVec 1 w` leaves all `m` eigenvalues of the reduced `m × m` block `B`
unchanged while shifting the single `0` eigenvalue to `α * (w ⬝ᵥ 1)`. -/
theorem charpoly_add_smul_vecMulVec_one {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A *ᵥ 1 = 0)
    (w : Fin (m + 1) → ℝ) (α : ℝ) :
    (∃ B : Matrix (Fin m) (Fin m) ℝ,
      A.charpoly = B.charpoly * Polynomial.X ∧
      (A + α • Matrix.vecMulVec 1 w).charpoly =
        B.charpoly * (Polynomial.X - Polynomial.C (α * (w ⬝ᵥ 1))) ∧
      (A + α • Matrix.vecMulVec 1 w).det = (α * (w ⬝ᵥ 1)) * B.det) ∧
      Polynomial.X * (A + α • Matrix.vecMulVec 1 w).charpoly =
        (Polynomial.X - Polynomial.C (α * (w ⬝ᵥ 1))) * A.charpoly := by
  obtain ⟨hcp0, _⟩ := charpoly_and_det_shiftConj hA 0 0
  have hAcp : A.charpoly = (shiftConjReduced A).charpoly * Polynomial.X := by simpa using hcp0
  obtain ⟨hMcp, hMdet⟩ := charpoly_and_det_shiftConj hA w α
  refine ⟨⟨shiftConjReduced A, hAcp, hMcp, hMdet⟩, ?_⟩
  rw [hAcp, hMcp]; ring

/-- Section 3.2 `eqn-problemee` (`dipa_algorithm_revised_final.tex:401-406`): when `A *ᵥ 1 = 0`,
`A + α e e^T` replaces the `0` eigenvalue of `A` by `(m + 1) * α` while keeping the remaining `m`
eigenvalues unchanged. -/
theorem charpoly_add_alpha_one_of_mulVec_one_eq_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A *ᵥ 1 = 0) (α : ℝ) :
    (∃ B : Matrix (Fin m) (Fin m) ℝ,
      A.charpoly = B.charpoly * Polynomial.X ∧
      (A + α • Matrix.of fun _ _ ↦ (1 : ℝ)).charpoly =
        B.charpoly * (Polynomial.X - Polynomial.C (((m + 1 : ℕ) : ℝ) * α)) ∧
      (A + α • Matrix.of fun _ _ ↦ (1 : ℝ)).det = ((m + 1 : ℕ) : ℝ) * α * B.det) ∧
      Polynomial.X * (A + α • Matrix.of fun _ _ ↦ (1 : ℝ)).charpoly =
        (Polynomial.X - Polynomial.C (((m + 1 : ℕ) : ℝ) * α)) * A.charpoly := by
  have hdot : (1 : Fin (m + 1) → ℝ) ⬝ᵥ 1 = ((m + 1 : ℕ) : ℝ) := by simp [dotProduct]
  have h := charpoly_add_smul_vecMulVec_one hA 1 α
  rw [← allOnes_eq_vecMulVec, hdot, mul_comm α ((m + 1 : ℕ) : ℝ)] at h
  exact h

/-- Section 3.2 `eqn-problemeen` (`dipa_algorithm_revised_final.tex:408-415`): when `A *ᵥ 1 = 0`,
`rankOneLastColShift A α = A + α e e_n^T` replaces the `0` eigenvalue of `A` by `α` while
keeping the remaining `m` eigenvalues unchanged. -/
theorem charpoly_rankOneLastColShift_of_mulVec_one_eq_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A *ᵥ 1 = 0) (α : ℝ) :
    (∃ B : Matrix (Fin m) (Fin m) ℝ,
      A.charpoly = B.charpoly * Polynomial.X ∧
      (rankOneLastColShift A α).charpoly = B.charpoly * (Polynomial.X - Polynomial.C α) ∧
      (rankOneLastColShift A α).det = α * B.det) ∧
      Polynomial.X * (rankOneLastColShift A α).charpoly =
        (Polynomial.X - Polynomial.C α) * A.charpoly := by
  have hdot : (Pi.single (Fin.last m) (1 : ℝ)) ⬝ᵥ (1 : Fin (m + 1) → ℝ) = 1 := by simp [dotProduct]
  have h := charpoly_add_smul_vecMulVec_one hA (Pi.single (Fin.last m) (1 : ℝ)) α
  rw [← rankOneLastColShift_eq_add_smul_vecMulVec, hdot, mul_one] at h
  exact h

/-- Exact determinant scaling equivalence between (`eqn-problemee`) and (`eqn-problemeen`)
(`dipa_algorithm_revised_final.tex:401-415`) whenever `A *ᵥ 1 = 0`:
`det (A + α e e^T) = (m + 1) * det (A + α e e_n^T)`. -/
theorem det_add_alpha_one_eq_card_mul_det_rankOneLastColShift_of_mulVec_one_eq_zero {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A *ᵥ 1 = 0) (α : ℝ) :
    (A + α • Matrix.of fun _ _ ↦ (1 : ℝ)).det =
      ((m + 1 : ℕ) : ℝ) * (rankOneLastColShift A α).det := by
  have h1 := (charpoly_and_det_shiftConj hA 1 α).2
  have h2 := (charpoly_and_det_shiftConj hA (Pi.single (Fin.last m) (1 : ℝ)) α).2
  have hdot1 : (1 : Fin (m + 1) → ℝ) ⬝ᵥ 1 = ((m + 1 : ℕ) : ℝ) := by simp [dotProduct]
  have hdot2 : (Pi.single (Fin.last m) (1 : ℝ)) ⬝ᵥ (1 : Fin (m + 1) → ℝ) = 1 := by simp [dotProduct]
  rw [allOnes_eq_vecMulVec, h1, rankOneLastColShift_eq_add_smul_vecMulVec, h2, hdot1, hdot2]
  ring

/-- For any property-`S_r` matrix `A`, the all-ones vector `1` does not lie in the column space
`LinearMap.range A.mulVecLin`. -/
theorem one_notMem_range_mulVecLin_of_isPropertySr {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A) :
    (1 : Fin (m + 1) → ℝ) ∉ LinearMap.range A.mulVecLin := by
  rintro ⟨x, hx⟩
  rw [Matrix.mulVecLin_apply] at hx
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have hle : (1 : ℝ) ≤ 0 := by
    calc (1 : ℝ) = (A *ᵥ x) i₀ := (congrFun hx i₀).symm
      _ = ∑ j, A i₀ j * x j - (∑ j, A i₀ j) * x i₀ := by
          rw [hA.sum_row i₀, zero_mul, sub_zero]; rfl
      _ = ∑ j, A i₀ j * (x j - x i₀) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
          by_cases hj : j = i₀
          · subst hj; simp
          · exact mul_nonpos_of_nonpos_of_nonneg (hA.offDiag_nonpos (Ne.symm hj))
              (sub_nonneg.mpr (hi₀ j (Finset.mem_univ j)))
  linarith

/-- Nonsingularity for rank-one shifts of property-`S_r` matrices
(`dipa_algorithm_revised_final.tex:414-415`): if `IsPropertySr A`, `A.rank = m`, `α ≠ 0`, and
`w ⬝ᵥ 1 ≠ 0`, then `A + α • Matrix.vecMulVec 1 w` is invertible. -/
theorem isUnit_add_smul_vecMulVec_one_of_isPropertySr_of_rank {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A) (hrank : A.rank = m)
    {w : Fin (m + 1) → ℝ} {α : ℝ} (hα : α ≠ 0) (hw : w ⬝ᵥ 1 ≠ 0) :
    IsUnit (A + α • Matrix.vecMulVec 1 w) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hW : (α • Matrix.vecMulVec 1 w) *ᵥ v = (α * (w ⬝ᵥ v)) • (1 : Fin (m + 1) → ℝ) := by
    ext i
    simp only [Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      smul_eq_mul, mul_one, dotProduct, Finset.mul_sum, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hAv : A *ᵥ v = (-(α * (w ⬝ᵥ v))) • (1 : Fin (m + 1) → ℝ) := by
    have hadd : A *ᵥ v + (α * (w ⬝ᵥ v)) • (1 : Fin (m + 1) → ℝ) = 0 := by
      rw [← hW, ← Matrix.add_mulVec]; exact hMv
    exact (eq_neg_of_add_eq_zero_left hadd).trans (neg_smul _ _).symm
  have hcoeff0 : α * (w ⬝ᵥ v) = 0 := by
    by_contra hne
    have hmem : (1 : Fin (m + 1) → ℝ) ∈ LinearMap.range A.mulVecLin := by
      refine ⟨(-(α * (w ⬝ᵥ v)))⁻¹ • v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hAv, smul_smul,
        inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul]
    exact one_notMem_range_mulVecLin_of_isPropertySr hA hmem
  have hwv : w ⬝ᵥ v = 0 := (mul_eq_zero.mp hcoeff0).resolve_left hα
  have hAv0 : A *ᵥ v = 0 := by simp [hAv, hcoeff0]
  have h1ne : (1 : Fin (m + 1) → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨0, one_ne_zero⟩
  have hspan_le : Submodule.span ℝ ({(1 : Fin (m + 1) → ℝ)} : Set (Fin (m + 1) → ℝ)) ≤
      LinearMap.ker A.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hA.mulVec_one
  have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdom : Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := by simp
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℝ (Fin (m + 1) → ℝ) at hnull
  have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by omega
  have hker_eq : Submodule.span ℝ ({(1 : Fin (m + 1) → ℝ)} : Set (Fin (m + 1) → ℝ)) =
      LinearMap.ker A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton h1ne, hker_dim])
  have hv_mem : v ∈ Submodule.span ℝ ({(1 : Fin (m + 1) → ℝ)} : Set (Fin (m + 1) → ℝ)) := by
    rw [hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hAv0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
  have hc : c * (w ⬝ᵥ 1) = 0 := by simpa [dotProduct_smul, smul_eq_mul, mul_comm] using hwv
  exact hv_ne (by simp [(mul_eq_zero.mp hc).resolve_right hw])

/-- Invertibility of `rankOneLastColShift A α = A + α e e_n^T` for property-`S_r` matrices of
rank `m` (`dipa_algorithm_revised_final.tex:414-415`). -/
theorem isUnit_rankOneLastColShift_of_isPropertySr_of_rank {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A) (hrank : A.rank = m)
    {α : ℝ} (hα : α ≠ 0) : IsUnit (rankOneLastColShift A α) := by
  have hdot : (Pi.single (Fin.last m) (1 : ℝ)) ⬝ᵥ (1 : Fin (m + 1) → ℝ) ≠ 0 := by
    simp [dotProduct]
  rw [rankOneLastColShift_eq_add_smul_vecMulVec]
  exact isUnit_add_smul_vecMulVec_one_of_isPropertySr_of_rank hA hrank hα hdot

/-- Invertibility of `A + α e e^T` (`eqn-problemee`, `dipa_algorithm_revised_final.tex:401-406`)
for property-`S_r` matrices of rank `m` and `α ≠ 0`. -/
theorem isUnit_add_alpha_one_of_isPropertySr_of_rank {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A) (hrank : A.rank = m)
    {α : ℝ} (hα : α ≠ 0) : IsUnit (A + α • Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  have hdot : (1 : Fin (m + 1) → ℝ) ⬝ᵥ 1 = ((m + 1 : ℕ) : ℝ) := by simp [dotProduct]
  rw [allOnes_eq_vecMulVec]
  exact isUnit_add_smul_vecMulVec_one_of_isPropertySr_of_rank hA hrank hα (by rw [hdot]; positivity)

/-- Specialization of `isUnit_rankOneLastColShift_of_isPropertySr_of_rank` to row-stochastic
matrices `P ∈ Matrix.rowStochastic ℝ (Fin (m + 1))` (`dipa_algorithm_revised_final.tex:414-415`):
whenever `(1 - P).rank = m` and `α ≠ 0`, `rankOneLastColShift (1 - P) α` is invertible. -/
theorem isUnit_one_sub_rankOneLastColShift_of_mem_rowStochastic_of_rank {m : ℕ}
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin (m + 1)))
    (hrank : (1 - P).rank = m) {α : ℝ} (hα : α ≠ 0) :
    IsUnit (rankOneLastColShift (1 - P) α) :=
  isUnit_rankOneLastColShift_of_isPropertySr_of_rank
    (one_sub_isPropertySr_of_mem_rowStochastic hP) hrank hα

end EquivalentObjectives

end Papers.arxiv_1503_01815
