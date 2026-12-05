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
public import Papers.arxiv_1503_01815.DeflationAndRounding
public import Papers.arxiv_1503_01815.NullSpace
public import Papers.arxiv_1503_01815.ObjectiveAndBarrier
public import Papers.arxiv_1503_01815.RefutedRankResults

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_1503_01815.PreliminariesLU

/-!
# Section 2 Row-Stochastic Refutation, LU Sparsity, `Reordering A`, and Arc-Removal Symmetry

This module completes the formalization items from Haythorpe and Murray
(`arXiv:1503.01815v2`, `dipa_algorithm_revised_final.tex:246, 263, 397, 425, 563-600, 719`):

1. **Section 2 / Section 3.2 `P ∈ S` (`rowStochastic`) leading-minor refutation and adjusted
   theorems** (`dipa_algorithm_revised_final.tex:246, 263, 425`): a concrete zero-diagonal
   graph-supported `stochasticFeasible` counterexample on `completeGraph (Fin 3)` and a general
   counterexample family for every `n ≥ 2` with `(1 - P).rank = n - 1` and singular leading
   principal minor (even while `det (1 - P + α e e_nᵀ) ≠ 0` and `rankOneShiftDetObj P ≠ 0`),
   together with sharp positive theorems under block irreducibility and interior (`0 < x d`)
   stochasticity (`211, 246, 263`).
2. **LU sparsity pattern under symmetric zero entries** (`dipa_algorithm_revised_final.tex:397`):
   under Lemma 2's symmetric zero-entry pattern and rank `m`, no numerical cancellation occurs in
   the lower triangle of `L` (`A i j ≠ 0 → L i j ≠ 0`) and `L` and `Uᵀ` share identical off-diagonal
   nonzero positions (`L i j = 0 ↔ U j i = 0`).
3. **Constructive `Reordering A` algorithm for `dsConstraintMatrix`**
   (`dipa_algorithm_revised_final.tex:563-600`): existence and correctness of row-selection, column
   permutation, `0/1` lower-unitriangular basis `B`, and `{-1, 0, 1}` null-space matrix `Z`
   spanning `ker (dsConstraintMatrix G)` with full column rank of `[A_Rᵀ | Z]` and `[Aᵀ | Z]`.
4. **Section 6 single-variable removal reverse-cycle symmetry**
   (`dipa_algorithm_revised_final.tex:719`): removing any directed arc `(u, v)` preserves the
   existence of a spanning directed cycle (`IndexedCycle`) and preserves Hamiltonian-cycle
   attainment by binary doubly stochastic points.

## Main declarations

* `Papers.«arxiv-1503.01815».rowStochastic_rank_sub_one_nonempty`,
  `Papers.«arxiv-1503.01815».refuted_sec2_rowStochastic_zero_diag_fin_three`,
  `Papers.«arxiv-1503.01815».refuted_sec3_leadingMinor_ratio_rowStochastic`,
  `Papers.«arxiv-1503.01815».refuted_sec2_rowStochastic_forall_ge_two`,
  `Papers.«arxiv-1503.01815».refuted_sec2_rowStochastic`,
  `Papers.«arxiv-1503.01815».refuted_sec2_stochasticFeasible_completeGraph_fin_three`
* `Papers.«arxiv-1503.01815».leadingMinor_pos_of_isPropertySr_of_isBlockIrreducible`,
  `Papers.«arxiv-1503.01815».leadingMinor_pos_of_interior_stochasticFeasible_of_connected`
* `Papers.«arxiv-1503.01815».lu_zero_pattern_symm_of_isPropertySc_of_symm_zero_pattern`
* `Papers.«arxiv-1503.01815».exists_pivot_row_dart_of_linearIndependent`,
  `Papers.«arxiv-1503.01815».reordering_dsConstraintMatrix_of_linearIndependent`,
  `Papers.«arxiv-1503.01815».exists_reordering_dsConstraintMatrix`
* `Papers.«arxiv-1503.01815».nonempty_indexedCycle_deleteArc_iff`,
  `Papers.«arxiv-1503.01815».isHamiltonian_iff_exists_binary_doublyStochastic_avoiding_dart`

## Source correspondence

* Section 2 & Section 3.1–3.2 (`dipa_algorithm_revised_final.tex:211, 246, 263, 397, 425`)
* Section 5 (`Reordering A algorithm`, `dipa_algorithm_revised_final.tex:563-600`)
* Section 6 (`dipa_algorithm_revised_final.tex:719`)

## Formalization notes

See `Papers/arxiv-1503.01815/README.md` regarding the Section 2 / Section 3.1–3.2 `P ∈ S`
leading-minor surrogate claim (`dipa_algorithm_revised_final.tex:246, 263, 425`).
-/

public section

namespace Papers.arxiv_1503_01815

open Matrix SimpleGraph Finset

section RowStochasticRankAndMinor

/-- Non-vacuity witness for Section 2 / Section 3 (`dipa_algorithm_revised_final.tex:246, 263,
425`): for every `n ≥ 2`, there exists `P ∈ Matrix.rowStochastic ℝ (Fin n)` with
`IsPropertySr (1 - P)`, `(1 - P).rank = n - 1`, and `(1 - P).IsBlockIrreducible`. -/
theorem rowStochastic_rank_sub_one_nonempty (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      P ∈ Matrix.rowStochastic ℝ (Fin n) ∧ IsPropertySr (1 - P) ∧
        (1 - P).rank = n - 1 ∧ (1 - P).IsBlockIrreducible := by
  obtain ⟨P, hcol, hSc, hrank, hirr⟩ := propertySc_rank_sub_one_nonempty n hn
  refine ⟨Pᵀ, Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hcol,
    ?_, ?_, ?_⟩
  · rw [isPropertySr_iff_transpose_isPropertySc, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
    exact hSc
  · rw [show (1 - Pᵀ : Matrix (Fin n) (Fin n) ℝ) = (1 - P)ᵀ by simp, Matrix.rank_transpose]
    exact hrank
  · rw [show (1 - Pᵀ : Matrix (Fin n) (Fin n) ℝ) = (1 - P)ᵀ by simp]
    exact Matrix.isBlockIrreducible_transpose_iff.mpr hirr

/-- Refutation of the unguarded row-stochastic (`P ∈ S`) leading-minor surrogate claim
(`dipa_algorithm_revised_final.tex:263, 425`, cf. `246`) with a zero-diagonal graph-supported
`stochasticFeasible` vector on `completeGraph (Fin 3)` (`P = !![0, 1, 0; 1, 0, 0; 1/2, 1/2, 0]`). -/
theorem refuted_sec2_rowStochastic_zero_diag_fin_three :
    let G := completeGraph (Fin 3)
    let x : G.Dart → ℝ := fun d ↦
      if d.fst = 0 then (if d.snd = 1 then 1 else 0)
      else if d.fst = 1 then (if d.snd = 0 then 1 else 0)
      else (if d.snd = 2 then 0 else 1 / 2)
    let P : Matrix (Fin 3) (Fin 3) ℝ := dartMatrix G x
    x ∈ stochasticFeasible G ∧ P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      (∀ i : Fin 3, P i i = 0) ∧ IsPropertySr (1 - P) ∧ (1 - P).rank = 2 ∧
      ((1 - P).submatrix Fin.castSucc Fin.castSucc).det = 0 ∧
      ¬IsUnit ((1 - P).submatrix Fin.castSucc Fin.castSucc) := by
  intro G x P
  have hP_eq : P = !![(0 : ℝ), 1, 0; 1, 0, 0; 1 / 2, 1 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, G, x]
  have hx_nonneg : ∀ d : G.Dart, 0 ≤ x d := fun d ↦ by
    dsimp only [x]
    split_ifs <;> norm_num
  have hP_row : P ∈ Matrix.rowStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [hP_eq]; fin_cases i <;> fin_cases j <;> norm_num
    · rw [hP_eq]; fin_cases i <;> simp [Fin.sum_univ_three]; norm_num
  have hx_mem : x ∈ stochasticFeasible G := by
    rw [mem_stochasticFeasible_iff_rowStochastic]
    exact ⟨hx_nonneg, hP_row⟩
  have hP_diag : ∀ i : Fin 3, P i i = 0 := fun i ↦ dartMatrix_diag G x i
  have hSr : IsPropertySr (1 - P) := one_sub_isPropertySr_of_mem_rowStochastic hP_row
  have hScT : IsPropertySc (1 - P)ᵀ := isPropertySr_iff_transpose_isPropertySc.mp hSr
  have hrank : (1 - P).rank = 2 := by
    rw [← Matrix.rank_transpose]
    have hle : (1 - P)ᵀ.rank ≤ 2 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker (1 - P)ᵀᵀ.mulVecLin
      have hdom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_pi ℝ
      change (1 - P)ᵀᵀ.rank + Module.finrank ℝ (LinearMap.ker (1 - P)ᵀᵀ.mulVecLin) =
        Module.finrank ℝ (Fin 3 → ℝ) at hnull
      have h1ne : (1 : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨0, one_ne_zero⟩
      have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker (1 - P)ᵀᵀ.mulVecLin) := by
        calc 1 = Module.finrank ℝ (Submodule.span ℝ ({(1 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ))) :=
              (finrank_span_singleton h1ne).symm
          _ ≤ Module.finrank ℝ (LinearMap.ker (1 - P)ᵀᵀ.mulVecLin) := Submodule.finrank_mono <| by
              rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
              exact hScT.transpose_mulVec_one
      rw [hdom, Matrix.rank_transpose] at hnull
      omega
    have hge : 2 ≤ (1 - P)ᵀ.rank := by
      let idx : Fin 2 → Fin 3 := ![0, 2]
      let S : Matrix (Fin 2) (Fin 2) ℝ := ((1 - P)ᵀ).submatrix idx idx
      have hSdet : S.det ≠ 0 := by
        dsimp only [S, idx]
        rw [hP_eq, Matrix.det_fin_two]
        norm_num [Matrix.one_apply]
      calc 2 = S.rank := (Matrix.rank_of_det_ne_zero hSdet).symm
        _ ≤ (1 - P)ᵀ.rank := Matrix.rank_submatrix_le _ idx idx
    exact le_antisymm hle hge
  have hdet : ((1 - P).submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [Matrix.det_fin_two, hP_eq]
    norm_num [Matrix.one_apply]
  have hnot : ¬IsUnit ((1 - P).submatrix Fin.castSucc Fin.castSucc) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  exact ⟨hx_mem, hP_row, hP_diag, hSr, hrank, hdet, hnot⟩

/-- Direct refutation of the Section 3.1/3.2 proportionality claim
(`dipa_algorithm_revised_final.tex:263, 425`) for row-stochastic `P ∈ S`: on the `K₃` witness `P`
of `refuted_sec2_rowStochastic_zero_diag_fin_three`, `(1 - P).rank = 2` and the leading `2 × 2`
principal minor vanishes (`leadingMinorObj P = 0`), yet `rankOneLastColShift (1 - P) α` is
invertible for every `α ≠ 0` and `rankOneShiftDetObj P ≠ 0`, so no nonzero constant `γ : ℝ`
(in particular no `γ > 0`) satisfies `det(M) = γ * det(A + α e e_n^T)` or
`leadingMinorObj P = γ * rankOneShiftDetObj P`. -/
theorem refuted_sec3_leadingMinor_ratio_rowStochastic :
    let G := completeGraph (Fin 3)
    let x : G.Dart → ℝ := fun d ↦
      if d.fst = 0 then (if d.snd = 1 then 1 else 0)
      else if d.fst = 1 then (if d.snd = 0 then 1 else 0)
      else (if d.snd = 2 then 0 else 1 / 2)
    let P : Matrix (Fin 3) (Fin 3) ℝ := dartMatrix G x
    x ∈ stochasticFeasible G ∧ P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      (1 - P).rank = 2 ∧
      ((1 - P).submatrix Fin.castSucc Fin.castSucc).det = 0 ∧
      (∀ α : ℝ, α ≠ 0 → IsUnit (rankOneLastColShift (1 - P) α)) ∧
      (∀ α : ℝ, α ≠ 0 → ∀ γ : ℝ, γ ≠ 0 →
        ((1 - P).submatrix Fin.castSucc Fin.castSucc).det ≠
          γ * (rankOneLastColShift (1 - P) α).det) ∧
      rankOneShiftDetObj P ≠ 0 ∧
      ∀ γ : ℝ, γ ≠ 0 → leadingMinorObj P ≠ γ * rankOneShiftDetObj P := by
  intro G x P
  obtain ⟨hx_mem, hP_row, _, hSr, hrank, hdet, _⟩ :=
    refuted_sec2_rowStochastic_zero_diag_fin_three
  have hunit : ∀ α : ℝ, α ≠ 0 → IsUnit (rankOneLastColShift (1 - P) α) := fun α hα ↦
    isUnit_one_sub_rankOneLastColShift_of_mem_rowStochastic_of_rank hP_row hrank hα
  have hdet_shift_ne : ∀ α : ℝ, α ≠ 0 → (rankOneLastColShift (1 - P) α).det ≠ 0 := fun α hα ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hunit α hα))
  have hobj_ne : rankOneShiftDetObj P ≠ 0 := by
    rw [← neg_ne_zero, neg_rankOneShiftDetObj]
    have hmul : (1 - P + (1 / ((3 : ℕ) : ℝ)) • Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)).det =
        ((3 : ℕ) : ℝ) * (rankOneLastColShift (1 - P) (1 / ((3 : ℕ) : ℝ))).det :=
      det_add_alpha_one_eq_card_mul_det_rankOneLastColShift_of_mulVec_one_eq_zero hSr.mulVec_one _
    have h3 : ((3 : ℕ) : ℝ) ≠ 0 := by norm_num
    have h13 : (1 / ((3 : ℕ) : ℝ)) ≠ 0 := by norm_num
    rw [hmul]
    exact mul_ne_zero h3 (hdet_shift_ne _ h13)
  have hlead0 : leadingMinorObj P = 0 := by
    rw [← neg_eq_zero, neg_leadingMinorObj, hdet]
  refine ⟨hx_mem, hP_row, hrank, hdet, hunit, fun α hα γ hγ hEq ↦ ?_, hobj_ne,
    fun γ hγ hEq ↦ ?_⟩
  · exact hdet_shift_ne α hα ((mul_eq_zero.mp (hEq.symm.trans hdet)).resolve_left hγ)
  · exact hobj_ne ((mul_eq_zero.mp (hEq.symm.trans hlead0)).resolve_left hγ)

/-- Parametric counterexample to the Section 2 / Section 3.1–3.2 `P ∈ S` leading-minor surrogate
claim (`dipa_algorithm_revised_final.tex:246, 263, 425`) for every `n ≥ 2`. -/
theorem refuted_sec2_rowStochastic_forall_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ P ∈ Matrix.rowStochastic ℝ (Fin n),
      IsPropertySr (1 - P) ∧ (1 - P).rank = n - 1 ∧
        ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
          (Fin.castLE (by omega : n - 1 ≤ n))).det = 0 ∧
        ¬IsUnit ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
          (Fin.castLE (by omega : n - 1 ≤ n))) := by
  obtain ⟨P₀, hP₀, hSc, hrank, hdet, hnot⟩ :=
    singular_leadingMinor_of_isPropertySc_forall_ge_two n hn
  refine ⟨P₀ᵀ, Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP₀, ?_, ?_, ?_, ?_⟩
  · rw [isPropertySr_iff_transpose_isPropertySc, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
    exact hSc
  · rw [show (1 - P₀ᵀ : Matrix (Fin n) (Fin n) ℝ) = (1 - P₀)ᵀ by simp, Matrix.rank_transpose]
    exact hrank
  · have htr : (1 - P₀ᵀ).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
        (Fin.castLE (by omega : n - 1 ≤ n)) =
        ((1 - P₀).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
          (Fin.castLE (by omega : n - 1 ≤ n)))ᵀ := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [htr, Matrix.det_transpose]
    exact hdet
  · have htr : (1 - P₀ᵀ).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
        (Fin.castLE (by omega : n - 1 ≤ n)) =
        ((1 - P₀).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
          (Fin.castLE (by omega : n - 1 ≤ n)))ᵀ := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [htr, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hnot

/-- Universally quantified disproof of the Section 2 / Section 3.1–3.2 `P ∈ S` leading-minor
surrogate claim (`dipa_algorithm_revised_final.tex:246, 263, 425`) for every `n ≥ 2`. -/
theorem refuted_sec2_rowStochastic (n : ℕ) (hn : 2 ≤ n) :
    ¬ (∀ P : Matrix (Fin n) (Fin n) ℝ, P ∈ Matrix.rowStochastic ℝ (Fin n) →
      IsPropertySr (1 - P) → (1 - P).rank = n - 1 →
      IsUnit ((1 - P).submatrix (Fin.castLE (by omega : n - 1 ≤ n))
        (Fin.castLE (by omega : n - 1 ≤ n)))) := by
  intro hall
  obtain ⟨P, hP, hSr, hrank, _, hnot⟩ := refuted_sec2_rowStochastic_forall_ge_two n hn
  exact hnot (hall P hP hSr hrank)

/-- Universally quantified disproof on `stochasticFeasible (completeGraph (Fin 3))` showing
that `x ∈ stochasticFeasible G` and `rank (1 - P(x)) = N - 1` do not force nonsingularity of the
leading principal minor (`dipa_algorithm_revised_final.tex:246, 263, 425`). -/
theorem refuted_sec2_stochasticFeasible_completeGraph_fin_three :
    ¬ (∀ x : (completeGraph (Fin 3)).Dart → ℝ,
      x ∈ stochasticFeasible (completeGraph (Fin 3)) →
      (1 - dartMatrix (completeGraph (Fin 3)) x).rank = 2 →
      IsUnit ((1 - dartMatrix (completeGraph (Fin 3)) x).submatrix Fin.castSucc Fin.castSucc)) := by
  intro hall
  obtain ⟨hx, _, _, _, hrank, _, hnot⟩ := refuted_sec2_rowStochastic_zero_diag_fin_three
  exact hnot (hall _ hx hrank)

/-- Adjusted formulation for property `S_r` (`P ∈ S`) under block irreducibility: `A.rank = m`,
every proper nonempty principal minor is strictly positive, and the leading `m × m` principal minor
is strictly positive. -/
theorem leadingMinor_pos_of_isPropertySr_of_isBlockIrreducible {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsPropertySr A)
    (hirr : A.IsBlockIrreducible) :
    A.rank = m ∧
      (∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s) ∧
      0 < (A.submatrix Fin.castSucc Fin.castSucc).det := by
  have hres := leadingMinor_pos_of_isPropertySc_of_isBlockIrreducible
    (isPropertySr_iff_transpose_isPropertySc.mp hA)
    (Matrix.isBlockIrreducible_transpose_iff.mpr hirr)
  refine ⟨by rw [← Matrix.rank_transpose]; exact hres.1,
    fun s hs hs_ne ↦ by rw [← Matrix.principalMinor_transpose]; exact hres.2.1 s hs hs_ne, ?_⟩
  rw [← Matrix.det_transpose]
  exact hres.2.2.1

/-- On any connected simple graph `G`, a strictly positive dart vector (`∀ d, 0 < x d`) makes
`1 - dartMatrix G x` block-irreducible. -/
theorem isBlockIrreducible_one_sub_dartMatrix_of_pos_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    {x : G.Dart → ℝ} (hx : ∀ d : G.Dart, 0 < x d) :
    (1 - dartMatrix G x).IsBlockIrreducible := by
  refine ⟨‹Nonempty V›, fun ⟨s, ⟨j₀, hj₀⟩, hs_ne, hzero⟩ ↦ ?_⟩
  have hex : ∃ i₀ : V, i₀ ∉ s := by
    by_contra hall
    push Not at hall
    exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hnot_adj : ∀ u ∉ s, ∀ v ∈ s, ¬G.Adj u v := by
    intro u hu v hv hadj
    have huv : u ≠ v := fun heq ↦ hu (heq ▸ hv)
    have hval := hzero u hu v hv
    rw [Matrix.sub_apply, Matrix.one_apply_ne huv, zero_sub, dartMatrix_apply_of_adj x hadj,
      neg_eq_zero] at hval
    exact (hx ⟨(u, v), hadj⟩).ne' hval
  have hwalk_stay : ∀ {a b : V} (w : G.Walk a b), a ∉ s → b ∉ s := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u v c hadj _ ih =>
      intro hu
      apply ih
      intro hv
      exact hnot_adj u hu v hv hadj
  obtain ⟨w⟩ := hconn.preconnected i₀ j₀
  exact (hwalk_stay w hi₀) hj₀

/-- Interior-point adjusted theorem for Section 2 (`dipa_algorithm_revised_final.tex:211, 246,
263`): if `G` is connected and `x ∈ stochasticFeasible G` is strictly positive (`∀ d, 0 < x d`),
then `1 - dartMatrix G x` has rank `m` and strictly positive leading `m × m` principal minor. -/
theorem leadingMinor_pos_of_interior_stochasticFeasible_of_connected {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} (hconn : G.Connected) {x : G.Dart → ℝ}
    (hx : x ∈ stochasticFeasible G) (hpos : ∀ d : G.Dart, 0 < x d) :
    (1 - dartMatrix G x).rank = m ∧
      (∀ s : Finset (Fin (m + 1)), s.Nonempty → s ≠ Finset.univ →
        0 < (1 - dartMatrix G x).principalMinor s) ∧
      0 < ((1 - dartMatrix G x).submatrix Fin.castSucc Fin.castSucc).det := by
  rw [mem_stochasticFeasible_iff_rowStochastic] at hx
  exact leadingMinor_pos_of_isPropertySr_of_isBlockIrreducible
    (one_sub_isPropertySr_of_mem_rowStochastic hx.2)
    (isBlockIrreducible_one_sub_dartMatrix_of_pos_of_connected hconn hpos)

end RowStochasticRankAndMinor

section LUSparsityPattern

private lemma zero_iff_of_lu_symm_aux {m : ℕ}
    {A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : IsPropertySc A) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hLU : IsUnitLowerUpperFactor A L U)
    (hLbounds : ∀ i j, i ≠ j → -1 ≤ L i j ∧ L i j ≤ 0)
    (hUZ : U.IsZMatrix) (hUpos : ∀ i < Fin.last m, 0 < U i i) :
    ∀ k : ℕ, ∀ j i : Fin (m + 1), j.1 = k → j < i →
      (A i j ≠ 0 → L i j ≠ 0 ∧ U j i ≠ 0) ∧ (L i j = 0 ↔ U j i = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j i hjk hji
    subst hjk
    obtain ⟨hLtri, hUtri, hmul⟩ := isUnitLowerUpperFactor_iff.mp hLU
    have hj_last : j < Fin.last m := lt_of_lt_of_le hji (Fin.le_last i)
    have hUjj_pos : 0 < U j j := hUpos j hj_last
    have hAij : A i j = L i j * U j j +
        ∑ r : Fin (m + 1), if r < j then L i r * U r j else 0 := by
      have h := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
      have hrest : ∑ r ∈ Finset.univ.erase j, L i r * U r j =
          ∑ r : Fin (m + 1), if r < j then L i r * U r j else 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun r ↦ if r < j then L i r * U r j else 0)
          (Finset.mem_univ j), ite_eq_right (lt_irrefl j), zero_add]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj := (Finset.mem_erase.mp hr).1
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · simp [hlt]
        · simp [not_lt_of_ge hgt.le, hUtri hgt]
      linarith
    have hAji : A j i = U j i + ∑ r : Fin (m + 1), if r < j then L j r * U r i else 0 := by
      have h := congrFun (congrFun hmul j) i
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hLtri.apply_diag j,
        one_mul] at h
      have hrest : ∑ r ∈ Finset.univ.erase j, L j r * U r i =
          ∑ r : Fin (m + 1), if r < j then L j r * U r i else 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun r ↦ if r < j then L j r * U r i else 0)
          (Finset.mem_univ j), ite_eq_right (lt_irrefl j), zero_add]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj := (Finset.mem_erase.mp hr).1
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · simp [hlt]
        · simp [not_lt_of_ge hgt.le,
              hLtri.isLowerTriangular (show OrderDual.toDual r < OrderDual.toDual j from hgt)]
      linarith
    have hterm1 : ∀ r : Fin (m + 1), 0 ≤ (if r < j then L i r * U r j else 0) := fun r ↦ by
      split_ifs with hr
      · exact mul_nonneg_of_nonpos_of_nonpos (hLbounds i r (lt_trans hr hji).ne').2
          (hUZ.offDiag_nonpos hr.ne)
      · exact le_rfl
    have hterm2 : ∀ r : Fin (m + 1), 0 ≤ (if r < j then L j r * U r i else 0) := fun r ↦ by
      split_ifs with hr
      · exact mul_nonneg_of_nonpos_of_nonpos (hLbounds j r hr.ne').2
          (hUZ.offDiag_nonpos (lt_trans hr hji).ne)
      · exact le_rfl
    have hsum1 : 0 ≤ ∑ r : Fin (m + 1), if r < j then L i r * U r j else 0 :=
      Finset.sum_nonneg fun r _ ↦ hterm1 r
    have hsum2 : 0 ≤ ∑ r : Fin (m + 1), if r < j then L j r * U r i else 0 :=
      Finset.sum_nonneg fun r _ ↦ hterm2 r
    have hAij_le : A i j ≤ 0 := hA.offDiag_nonpos hji.ne'
    have hAji_le : A j i ≤ 0 := hA.offDiag_nonpos hji.ne
    have hL_neg_of_ne : A i j ≠ 0 → L i j ≠ 0 := fun hne hL0 ↦ by
      have hlt : A i j < 0 := lt_of_le_of_ne hAij_le hne
      rw [hL0, zero_mul, zero_add] at hAij
      linarith
    have hU_neg_of_ne : A i j ≠ 0 → U j i ≠ 0 := fun hne hU0 ↦ by
      have hne' : A j i ≠ 0 := fun h0 ↦ hne ((hsymm i j).mpr h0)
      have hlt : A j i < 0 := lt_of_le_of_ne hAji_le hne'
      rw [hU0, zero_add] at hAji
      linarith
    refine ⟨fun hne ↦ ⟨hL_neg_of_ne hne, hU_neg_of_ne hne⟩, ?_⟩
    have hLU_prod_le : L i j * U j j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hLbounds i j hji.ne').2 hUjj_pos.le
    have hUji_le : U j i ≤ 0 := hUZ.offDiag_nonpos hji.ne
    have h1 : L i j * U j j = 0 ↔
        A i j = 0 ∧ ∀ r : Fin (m + 1), r < j → L i r * U r j = 0 := by
      constructor
      · intro h0
        rw [h0, zero_add] at hAij
        have hsum0 : ∑ r : Fin (m + 1), (if r < j then L i r * U r j else 0) = 0 := by linarith
        have hA0 : A i j = 0 := by linarith
        refine ⟨hA0, fun r hr ↦ ?_⟩
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm1 r).mp hsum0 r
          (Finset.mem_univ r)
        simpa [hr] using hterm0
      · rintro ⟨hA0, hr0⟩
        have hsum0 : ∑ r : Fin (m + 1), (if r < j then L i r * U r j else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by split_ifs with hr <;> [exact hr0 r hr; rfl]
        linarith
    have h2 : U j i = 0 ↔
        A j i = 0 ∧ ∀ r : Fin (m + 1), r < j → L j r * U r i = 0 := by
      constructor
      · intro h0
        rw [h0, zero_add] at hAji
        have hsum0 : ∑ r : Fin (m + 1), (if r < j then L j r * U r i else 0) = 0 := by linarith
        have hA0 : A j i = 0 := by linarith
        refine ⟨hA0, fun r hr ↦ ?_⟩
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm2 r).mp hsum0 r
          (Finset.mem_univ r)
        simpa [hr] using hterm0
      · rintro ⟨hA0, hr0⟩
        have hsum0 : ∑ r : Fin (m + 1), (if r < j then L j r * U r i else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by split_ifs with hr <;> [exact hr0 r hr; rfl]
        linarith
    have hprod_iff : ∀ r : Fin (m + 1), r < j → (L i r * U r j = 0 ↔ L j r * U r i = 0) :=
      fun r hr ↦ by
        have h_ir := (ih r.1 hr r i rfl (lt_trans hr hji)).2
        have h_jr := (ih r.1 hr r j rfl hr).2
        rw [mul_eq_zero, mul_eq_zero, h_ir, h_jr, or_comm]
    constructor
    · intro hL0
      obtain ⟨hA0, hr0⟩ := h1.mp (by rw [hL0, zero_mul])
      exact h2.mpr ⟨(hsymm i j).mp hA0, fun r hr ↦ (hprod_iff r hr).mp (hr0 r hr)⟩
    · intro hU0
      obtain ⟨hA0, hr0⟩ := h2.mp hU0
      have hmul0 : L i j * U j j = 0 :=
        h1.mpr ⟨(hsymm i j).mpr hA0, fun r hr ↦ (hprod_iff r hr).mpr (hr0 r hr)⟩
      exact (mul_eq_zero.mp hmul0).resolve_right hUjj_pos.ne'

/-- LU sparsity-pattern theorem (`dipa_algorithm_revised_final.tex:397`): for a property-`S_c`
matrix `A` of rank `m` with symmetric zero-entry pattern, its unique unit-lower LU factorization
`A = L * U` preserves every lower-triangular nonzero entry (`j < i → A i j ≠ 0 → L i j ≠ 0` and
`U j i ≠ 0`) and satisfies `L i j = 0 ↔ U j i = 0` for all `i ≠ j` (and for all `i = j < Fin.last m`
where `L i i = 1` and `0 < U i i`). -/
theorem lu_zero_pattern_symm_of_isPropertySc_of_symm_zero_pattern {m : ℕ}
    {A L U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : IsPropertySc A) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (hrank : A.rank = m)
    (hLU : IsUnitLowerUpperFactor A L U) :
    (∀ i j : Fin (m + 1), j < i → A i j ≠ 0 → L i j ≠ 0 ∧ U j i ≠ 0) ∧
      (∀ i j : Fin (m + 1), i ≠ j → (L i j = 0 ↔ U j i = 0)) ∧
      (∀ i : Fin (m + 1), i < Fin.last m → (L i i = 0 ↔ U i i = 0)) := by
  obtain ⟨_, _, _, _, _, hUprops⟩ :=
    lemma2_leadingMinor_pos_of_isPropertySc_of_symm_zero_pattern hA hsymm hrank
  obtain ⟨hUpos, _⟩ := hUprops L U hLU
  have hUne : ∀ i < Fin.last m, U i i ≠ 0 := fun i hi ↦ (hUpos i hi).ne'
  obtain ⟨hLbounds, _, _, _, hUZ⟩ := lu_props_of_isPropertySc_of_diag_lt_last_ne_zero hA hLU hUne
  obtain ⟨hLtri, hUtri, _⟩ := isUnitLowerUpperFactor_iff.mp hLU
  have haux := zero_iff_of_lu_symm_aux hA hsymm hLU hLbounds hUZ hUpos
  refine ⟨fun i j hji hne ↦ (haux j.1 j i rfl hji).1 hne, fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · have hL0 : L i j = 0 :=
        hLtri.isLowerTriangular (OrderDual.toDual_lt_toDual.mpr hij_lt)
      have hU0 : U j i = 0 := hUtri hij_lt
      simp [hL0, hU0]
    · exact (haux j.1 j i rfl hji_lt).2
  · have hL1 : L i i ≠ 0 := by rw [hLtri.apply_diag i]; exact one_ne_zero
    simp [hL1, hUne i hi]

end LUSparsityPattern

section ReorderingAlgorithm

private lemma dsConstraintMatrix_apply_eq_cast {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r : V ⊕ V) (d : G.Dart) :
    dsConstraintMatrix G r d = (dsConstraintMatrixInt G r d : ℝ) := by
  cases r <;> simp

private lemma dsConstraintMatrixInt_zero_or_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r : V ⊕ V) (d : G.Dart) :
    dsConstraintMatrixInt G r d = 0 ∨ dsConstraintMatrixInt G r d = 1 := by
  cases r with
  | inl i => rw [dsConstraintMatrixInt_apply_inl]; split_ifs <;> simp
  | inr j => rw [dsConstraintMatrixInt_apply_inr]; split_ifs <;> simp

/-- Key combinatorial invariant of the `Reordering A` algorithm
(`dipa_algorithm_revised_final.tex:577-583`): for any nonempty finite subset `R : Finset (V ⊕ V)`
of linearly independent rows of `dsConstraintMatrix G`, there exists a row `r₀ ∈ R` and a dart
`d₀ : G.Dart` such that column `d₀` has entry `1` in row `r₀` and `0` in every other row of `R`. -/
theorem exists_pivot_row_dart_of_linearIndependent {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {R : Finset (V ⊕ V)} (hR : R.Nonempty)
    (hli : LinearIndependent ℝ (fun r : R ↦ dsConstraintMatrix G r.1)) :
    ∃ r₀ ∈ R, ∃ d₀ : G.Dart,
      dsConstraintMatrixInt G r₀ d₀ = 1 ∧
        ∀ r ∈ R.erase r₀, dsConstraintMatrixInt G r d₀ = 0 := by
  have hex_dart : ∃ d₀ : G.Dart, (Sum.inl d₀.fst ∈ R ↔ Sum.inr d₀.snd ∉ R) := by
    by_contra hnone
    push Not at hnone
    have heqv : ∀ d : G.Dart, (Sum.inl d.fst ∈ R ↔ Sum.inr d.snd ∈ R) := fun d ↦ by
      have hd := hnone d
      by_cases ha : Sum.inl d.fst ∈ R <;> by_cases hb : Sum.inr d.snd ∈ R <;> simp_all
    let c : R → ℝ := fun r ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) r.1
    have hsum : ∑ r : R, c r • dsConstraintMatrix G r.1 = 0 := by
      ext d
      rw [Finset.sum_apply]
      have hrewrite : ∑ r : R, c r * dsConstraintMatrix G r.1 d =
          ∑ r ∈ R, ((if r = Sum.inl d.fst then (1 : ℝ) else 0) +
            (if r = Sum.inr d.snd then (-1 : ℝ) else 0)) := by
        rw [← Finset.sum_coe_sort R]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        cases hr : r.1 with
        | inl i =>
          simp [c, hr, eq_comm]
        | inr j =>
          simp [c, hr, eq_comm]
      change ∑ r : R, c r * dsConstraintMatrix G r.1 d = 0
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      by_cases ha : Sum.inl d.fst ∈ R
      · have hb : Sum.inr d.snd ∈ R := (heqv d).mp ha
        simp [ha, hb]
      · have hb : Sum.inr d.snd ∉ R := fun h ↦ ha ((heqv d).mpr h)
        simp [ha, hb]
    have hc0 := Fintype.linearIndependent_iff.mp hli c hsum
    obtain ⟨r₀, hr₀⟩ := hR
    have hzero := hc0 ⟨r₀, hr₀⟩
    cases r₀ with
    | inl i => simp [c] at hzero
    | inr j => simp [c] at hzero
  obtain ⟨d₀, hd₀⟩ := hex_dart
  by_cases ha : Sum.inl d₀.fst ∈ R
  · have hb : Sum.inr d₀.snd ∉ R := hd₀.mp ha
    refine ⟨Sum.inl d₀.fst, ha, d₀, by simp, fun r hr ↦ ?_⟩
    obtain ⟨hne, hrR⟩ := Finset.mem_erase.mp hr
    cases r with
    | inl i =>
      simp only [dsConstraintMatrixInt_apply_inl]
      split_ifs with heq
      · exact absurd (congrArg Sum.inl heq.symm) hne
      · rfl
    | inr j =>
      simp only [dsConstraintMatrixInt_apply_inr]
      split_ifs with heq
      · rw [← heq] at hrR; exact absurd hrR hb
      · rfl
  · have hb : Sum.inr d₀.snd ∈ R := by
      by_contra hnb
      exact ha (hd₀.mpr hnb)
    refine ⟨Sum.inr d₀.snd, hb, d₀, by simp, fun r hr ↦ ?_⟩
    obtain ⟨hne, hrR⟩ := Finset.mem_erase.mp hr
    cases r with
    | inl i =>
      simp only [dsConstraintMatrixInt_apply_inl]
      split_ifs with heq
      · rw [← heq] at hrR; exact absurd hrR ha
      · rfl
    | inr j =>
      simp only [dsConstraintMatrixInt_apply_inr]
      split_ifs with heq
      · exact absurd (congrArg Sum.inr heq.symm) hne
      · rfl

/-- Constructive `Reordering A` induction (`dipa_algorithm_revised_final.tex:565-594`): any
finite linearly independent row subset `R` of `dsConstraintMatrix G` admits a row ordering
`rowOrd : Fin R.card ≃ R` and injective column basis `colBasis : Fin R.card → G.Dart` yielding
a `0/1` lower-unitriangular square submatrix `B`. -/
theorem reordering_dsConstraintMatrix_of_linearIndependent {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset (V ⊕ V))
    (hli : LinearIndependent ℝ (fun r : R ↦ dsConstraintMatrix G r.1)) :
    ∃ (rowOrd : Fin R.card ≃ R) (colBasis : Fin R.card → G.Dart),
      Function.Injective colBasis ∧
        (let B := (dsConstraintMatrixInt G).submatrix (fun i ↦ (rowOrd i).1) colBasis
        B.IsLowerUnitriangular ∧ ∀ i j, B i j = 0 ∨ B i j = 1) := by
  suffices h : ∀ (k : ℕ) (R : Finset (V ⊕ V)), R.card = k →
      LinearIndependent ℝ (fun r : R ↦ dsConstraintMatrix G r.1) →
      ∃ (rowOrd : Fin k ≃ R) (colBasis : Fin k → G.Dart),
        Function.Injective colBasis ∧
          (let B := (dsConstraintMatrixInt G).submatrix (fun i ↦ (rowOrd i).1) colBasis
          B.IsLowerUnitriangular ∧ ∀ i j, B i j = 0 ∨ B i j = 1) by
    exact h R.card R rfl hli
  intro k
  induction k with
  | zero =>
    intro R hcard _
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    refine ⟨Equiv.equivOfIsEmpty (Fin 0) (↥(∅ : Finset (V ⊕ V))), Fin.elim0,
      fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    rw [Matrix.isLowerUnitriangular_def]
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    intro R hcard hli
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hr₀, d₀, h1, h0⟩ := exists_pivot_row_dart_of_linearIndependent G hRne hli
    let R' : Finset (V ⊕ V) := R.erase r₀
    have hcard' : R'.card = k := by
      rw [Finset.card_erase_of_mem hr₀, hcard, Nat.add_sub_cancel]
    have hli' : LinearIndependent ℝ (fun r : R' ↦ dsConstraintMatrix G r.1) := by
      have hinj : Function.Injective (fun r : R' ↦ (⟨r.1, Finset.mem_of_mem_erase r.2⟩ : R)) :=
        fun a b hab ↦ Subtype.ext (congrArg (fun x : R ↦ x.1) hab)
      exact hli.comp _ hinj
    obtain ⟨rowOrd', colBasis', hinj', hB', _⟩ := ih R' hcard' hli'
    have hd₀_not_range : ∀ j : Fin k, colBasis' j ≠ d₀ := by
      intro j heq
      have hdiag : (dsConstraintMatrixInt G (rowOrd' j).1 (colBasis' j)) = 1 := hB'.apply_diag j
      have hzero := h0 (rowOrd' j).1 (rowOrd' j).2
      rw [heq] at hdiag
      omega
    let rowOrd : Fin (k + 1) ≃ R :=
      { toFun := fun i ↦ if h : i.1 < k
          then ⟨(rowOrd' ⟨i.1, h⟩).1, Finset.mem_of_mem_erase (rowOrd' ⟨i.1, h⟩).2⟩
          else ⟨r₀, hr₀⟩
        invFun := fun r ↦ if h : r.1 = r₀
          then Fin.last k
          else (rowOrd'.symm ⟨r.1, Finset.mem_erase.mpr ⟨h, r.2⟩⟩).castSucc
        left_inv := fun i ↦ Fin.ext <| by
          by_cases h : i.1 < k
          · have hne : (rowOrd' ⟨i.1, h⟩).1 ≠ r₀ :=
              (Finset.mem_erase.mp (rowOrd' ⟨i.1, h⟩).2).1
            simp [h, hne]
          · have hi_eq : i.1 = k := by omega
            simp [hi_eq]
        right_inv := fun r ↦ Subtype.ext <| by
          by_cases h : r.1 = r₀
          · simp [h]
          · have hlt : (rowOrd'.symm ⟨r.1, Finset.mem_erase.mpr ⟨h, r.2⟩⟩).1 < k :=
              (rowOrd'.symm ⟨r.1, Finset.mem_erase.mpr ⟨h, r.2⟩⟩).isLt
            simp [h, hlt] }
    have hrowOrd_cast : ∀ i : Fin k, (rowOrd i.castSucc).1 = (rowOrd' i).1 := fun i ↦ by
      simp [rowOrd, i.isLt]
    have hrowOrd_last : (rowOrd (Fin.last k)).1 = r₀ := by
      simp [rowOrd]
    let colBasis : Fin (k + 1) → G.Dart := Fin.snoc colBasis' d₀
    have hcolBasis_inj : Function.Injective colBasis := by
      refine Fin.lastCases (fun j h ↦ ?_) (fun i j h ↦ ?_)
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' h' ↦ ?_) j h
        simp only [colBasis, Fin.snoc_last, Fin.snoc_castSucc] at h'
        exact absurd h'.symm (hd₀_not_range j')
      · refine Fin.lastCases (fun h' ↦ ?_) (fun j' h' ↦ ?_) j h
        · simp only [colBasis, Fin.snoc_last, Fin.snoc_castSucc] at h'
          exact absurd h' (hd₀_not_range i)
        · simp only [colBasis, Fin.snoc_castSucc] at h'
          exact congrArg Fin.castSucc (hinj' h')
    refine ⟨rowOrd, colBasis, hcolBasis_inj, ?_, fun i j ↦ dsConstraintMatrixInt_zero_or_one G _ _⟩
    rw [Matrix.isLowerUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases (fun hij' ↦ ?_) (fun i' hij' ↦ ?_) i hij
      · exact absurd hij' (not_lt_of_ge (Fin.le_last j))
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij'' ↦ ?_) j hij'
        · simp only [Matrix.submatrix_apply, hrowOrd_cast i', colBasis, Fin.snoc_last]
          exact h0 (rowOrd' i').1 (rowOrd' i').2
        · simp only [Matrix.submatrix_apply, hrowOrd_cast i', colBasis, Fin.snoc_castSucc]
          exact hB'.isLowerTriangular (show i' < j' from hij'')
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [Matrix.submatrix_apply, hrowOrd_last, colBasis, h1]
      · simpa [Matrix.submatrix_apply, hrowOrd_cast i', colBasis] using hB'.apply_diag i'

/-- Complete `Reordering A` + null-space theorem for `dsConstraintMatrix G`
(`dipa_algorithm_revised_final.tex:563-600`): for any finite simple graph `G`, deleting dependent
rows yields `r = (dsConstraintMatrix G).rank` linearly independent rows `rowSel : Fin r → V ⊕ V`, a
column partition `colPerm : Fin r ⊕ Fin (|G.Dart| - r) ≃ G.Dart`, a `0/1` lower-unitriangular
`r × r` matrix `B`, and a sparse `{-1, 0, 1}` null-space matrix `Z` satisfying `A * Z = 0`,
`range Z = ker A`, and full rank `|G.Dart|` for `[A_Rᵀ | Z]` and `[Aᵀ | Z]`. -/
theorem exists_reordering_dsConstraintMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (r : ℕ) (rowSel : Fin r → V ⊕ V) (colPerm : Fin r ⊕ Fin (Fintype.card G.Dart - r) ≃ G.Dart)
      (B : Matrix (Fin r) (Fin r) ℤ) (S : Matrix (Fin r) (Fin (Fintype.card G.Dart - r)) ℤ)
      (Z : Matrix G.Dart (Fin (Fintype.card G.Dart - r)) ℝ),
      r = (dsConstraintMatrix G).rank ∧
      Function.Injective rowSel ∧
      (dsConstraintMatrixInt G).submatrix rowSel colPerm = Matrix.fromCols B S ∧
      B.IsLowerUnitriangular ∧
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      B.det = 1 ∧
      IsUnit (B.map (Int.cast : ℤ → ℝ)) ∧
      (∀ d j, Z d j ∈ ({-1, 0, 1} : Set ℝ)) ∧
      dsConstraintMatrix G * Z = 0 ∧
      Function.Injective Z.mulVec ∧
      LinearMap.range Z.mulVecLin = LinearMap.ker (dsConstraintMatrix G).mulVecLin ∧
      IsUnit ((Matrix.fromCols ((dsConstraintMatrix G).submatrix rowSel id)ᵀ Z).submatrix
        id colPerm.symm) ∧
      (Matrix.fromCols ((dsConstraintMatrix G).submatrix rowSel id)ᵀ Z).rank =
        Fintype.card G.Dart ∧
      (Matrix.fromCols (dsConstraintMatrix G)ᵀ Z).rank = Fintype.card G.Dart := by
  let A : Matrix (V ⊕ V) G.Dart ℝ := dsConstraintMatrix G
  let rows : (V ⊕ V) → (G.Dart → ℝ) := fun x ↦ A x
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' (K := ℝ) rows
  let _ : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let R : Finset (V ⊕ V) := (Set.range a).toFinset
  have ha_mem : ∀ k : κ, a k ∈ R := fun k ↦ Set.mem_toFinset.mpr ⟨k, rfl⟩
  let e_κR : κ ≃ R :=
    { toFun := fun k ↦ ⟨a k, ha_mem k⟩
      invFun := fun x ↦ Classical.choose (Set.mem_toFinset.mp x.2)
      left_inv := fun k ↦ ha_inj (Classical.choose_spec (Set.mem_toFinset.mp (ha_mem k)))
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Set.mem_toFinset.mp x.2)) }
  have hli_R : LinearIndependent ℝ (fun r : R ↦ A r.1) := by
    have heq : (fun r : R ↦ A r.1) = (rows ∘ a) ∘ e_κR.symm := by
      ext x d
      change A x.1 d = A (a (e_κR.symm x)) d
      have hx : a (e_κR.symm x) = x.1 := Classical.choose_spec (Set.mem_toFinset.mp x.2)
      rw [hx]
    rw [heq]
    exact hli.comp e_κR.symm e_κR.symm.injective
  obtain ⟨rowOrd, colBasis, hcolInj, hB_unitri, hB_01⟩ :=
    reordering_dsConstraintMatrix_of_linearIndependent G R hli_R
  let r : ℕ := R.card
  let rowSel : Fin r → V ⊕ V := fun i ↦ (rowOrd i).1
  have hrowSel_inj : Function.Injective rowSel := fun i j h ↦
    rowOrd.injective (Subtype.ext h)
  have hli_sel : LinearIndependent ℝ (fun i : Fin r ↦ A (rowSel i)) :=
    hli_R.comp rowOrd rowOrd.injective
  have hspan_sel : Submodule.span ℝ (Set.range (fun i : Fin r ↦ A (rowSel i))) =
      Submodule.span ℝ (Set.range rows) := by
    rw [← hspan]
    congr 1
    ext v
    simp only [Set.mem_range, Function.comp_apply, rows, rowSel]
    constructor
    · rintro ⟨i, hi⟩
      have hval : a (e_κR.symm (rowOrd i)) = (rowOrd i).1 :=
        Classical.choose_spec (Set.mem_toFinset.mp (rowOrd i).2)
      exact ⟨e_κR.symm (rowOrd i), by simpa [hval] using hi⟩
    · rintro ⟨k, rfl⟩
      refine ⟨rowOrd.symm (e_κR k), ?_⟩
      simp [e_κR]
  have hrange_AT : LinearMap.range Aᵀ.mulVecLin = Submodule.span ℝ (Set.range rows) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hvec : Aᵀ *ᵥ c = ∑ x : V ⊕ V, c x • rows x := by
        ext d
        simp [Matrix.mulVec, dotProduct, rows, mul_comm]
      rw [Matrix.mulVecLin_apply, hvec]
      exact Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine ⟨Pi.single x (1 : ℝ), ?_⟩
      ext d
      simp [rows]
  have hr_eq : r = A.rank := by
    rw [← Matrix.rank_transpose]
    change r = Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin)
    rw [hrange_AT, ← hspan_sel, finrank_span_eq_card hli_sel, Fintype.card_fin]
  let remType := {d : G.Dart // d ∉ Set.range colBasis}
  let _ : DecidablePred (· ∈ Set.range colBasis) := Classical.decPred _
  let complFin : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ d ∉ Set.range colBasis)
  have hcompl_card : Fintype.card remType = Fintype.card G.Dart - r := by
    have hdisj : Disjoint (Finset.image colBasis Finset.univ) complFin := by
      rw [Finset.disjoint_left]
      intro d hd hdc
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd
      simp only [complFin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hdc
      exact hdc hd
    have hunion : Finset.image colBasis Finset.univ ∪ complFin = Finset.univ := by
      ext d
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        complFin, Finset.mem_filter, Set.mem_range, iff_true]
      exact em (∃ y, colBasis y = d)
    have hsum_card : r + complFin.card = Fintype.card G.Dart := by
      calc r + complFin.card
          = (Finset.image colBasis Finset.univ).card + complFin.card := by
            rw [Finset.card_image_of_injective _ hcolInj, Finset.card_fin]
        _ = (Finset.image colBasis Finset.univ ∪ complFin).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ = Fintype.card G.Dart := by rw [hunion, Finset.card_univ]
    have hrem : Fintype.card remType = complFin.card := by
      simpa [remType, complFin] using Fintype.card_subtype (fun d : G.Dart ↦ d ∉ Set.range colBasis)
    omega
  let e_rem : remType ≃ Fin (Fintype.card G.Dart - r) := Fintype.equivFinOfCardEq hcompl_card
  let colPerm : Fin r ⊕ Fin (Fintype.card G.Dart - r) ≃ G.Dart :=
    { toFun := Sum.elim colBasis (fun j ↦ (e_rem.symm j).1)
      invFun := fun d ↦ if h : d ∈ Set.range colBasis
        then Sum.inl (Classical.choose h)
        else Sum.inr (e_rem ⟨d, h⟩)
      left_inv := fun x ↦ by
        cases x with
        | inl i =>
          have hi : colBasis i ∈ Set.range colBasis := ⟨i, rfl⟩
          simp only [Sum.elim_inl, hi, ↓reduceDIte]
          exact congrArg Sum.inl (hcolInj (Classical.choose_spec hi))
        | inr j =>
          have hj : (e_rem.symm j).1 ∉ Set.range colBasis := (e_rem.symm j).2
          simp only [Sum.elim_inr, hj, ↓reduceDIte]
          exact congrArg Sum.inr (by simp)
      right_inv := fun d ↦ by
        by_cases h : d ∈ Set.range colBasis
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec h
        · simp only [h, ↓reduceDIte, Sum.elim_inr, e_rem.symm_apply_apply] }
  let B : Matrix (Fin r) (Fin r) ℤ := (dsConstraintMatrixInt G).submatrix rowSel colBasis
  let S : Matrix (Fin r) (Fin (Fintype.card G.Dart - r)) ℤ :=
    (dsConstraintMatrixInt G).submatrix rowSel (fun j ↦ (e_rem.symm j).1)
  have hsubInt : (dsConstraintMatrixInt G).submatrix rowSel colPerm = Matrix.fromCols B S := by
    ext i x
    cases x <;> rfl
  let Bℝ : Matrix (Fin r) (Fin r) ℝ := B.map Int.cast
  let Sℝ : Matrix (Fin r) (Fin (Fintype.card G.Dart - r)) ℝ := S.map Int.cast
  have hsubℝ : (A.submatrix rowSel id).submatrix id colPerm = Matrix.fromCols Bℝ Sℝ := by
    ext i x
    cases x with
    | inl j =>
      simp [A, Bℝ, B, colPerm, dsConstraintMatrix_apply_eq_cast]
    | inr j =>
      simp [A, Sℝ, S, colPerm, dsConstraintMatrix_apply_eq_cast]
  obtain ⟨hBdet, hBunit, _, _, hentries⟩ := lowerUnitriangular_basis_blockNullSpace_mem_of_tu
    (dsConstraintMatrixInt_isTotallyUnimodular G) rowSel colPerm hsubInt hB_unitri
  let Z : Matrix G.Dart (Fin (Fintype.card G.Dart - r)) ℝ :=
    (blockNullSpace Bℝ Sℝ).submatrix colPerm.symm id
  have hAZ_sel : A.submatrix rowSel id * Z = 0 :=
    mul_submatrix_blockNullSpace colPerm hsubℝ hBunit
  have hAZ_full : A * Z = 0 := by
    ext x j
    have hx_mem : rows x ∈ Submodule.span ℝ (Set.range (fun i : Fin r ↦ A (rowSel i))) := by
      rw [hspan_sel]
      exact Submodule.subset_span ⟨x, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
    obtain ⟨c, hc⟩ := hx_mem
    have hrow_eq : A x = ∑ i : Fin r, c i • A (rowSel i) := hc.symm
    change ∑ d : G.Dart, A x d * Z d j = 0
    rw [hrow_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congr_fun₂ hAZ_sel i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.zero_apply] at hi
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hi, mul_zero]
  have hker_eq : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin := by
    have hrange_sel :
        LinearMap.range Z.mulVecLin = LinearMap.ker (A.submatrix rowSel id).mulVecLin :=
      range_submatrix_blockNullSpace_eq_ker colPerm hsubℝ hBunit
    rw [hrange_sel]
    ext z
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hz
      ext x
      have hx_mem : rows x ∈ Submodule.span ℝ (Set.range (fun i : Fin r ↦ A (rowSel i))) := by
        rw [hspan_sel]
        exact Submodule.subset_span ⟨x, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
      obtain ⟨c, hc⟩ := hx_mem
      have hrow_eq : A x = ∑ i : Fin r, c i • A (rowSel i) := hc.symm
      change A x ⬝ᵥ z = 0
      rw [hrow_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      have hi := congrFun hz i
      simp only [Matrix.mulVec, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi
      rw [hi, mul_zero]
    · intro hz
      ext i
      simpa [Matrix.mulVec, Matrix.submatrix_apply] using congrFun hz (rowSel i)
  have hZ_inj : Function.Injective Z.mulVec :=
    submatrix_blockNullSpace_mulVec_injective colPerm Bℝ Sℝ
  have hunit_cols : IsUnit ((Matrix.fromCols (A.submatrix rowSel id)ᵀ Z).submatrix
      id colPerm.symm) :=
    isUnit_fromCols_transpose_submatrix_blockNullSpace colPerm hsubℝ hBunit
  have hrank_sel : (Matrix.fromCols (A.submatrix rowSel id)ᵀ Z).rank = Fintype.card G.Dart :=
    rank_fromCols_transpose_submatrix_blockNullSpace colPerm hsubℝ hBunit
  have hrank_full : (Matrix.fromCols Aᵀ Z).rank = Fintype.card G.Dart := by
    apply le_antisymm
    · exact Matrix.rank_le_card_height (Matrix.fromCols Aᵀ Z)
    · have hsub_cols : Matrix.fromCols (A.submatrix rowSel id)ᵀ Z =
          (Matrix.fromCols Aᵀ Z).submatrix id (Sum.map rowSel id) := by
        ext d c
        cases c <;> simp
      calc Fintype.card G.Dart = (Matrix.fromCols (A.submatrix rowSel id)ᵀ Z).rank := hrank_sel.symm
        _ = ((Matrix.fromCols Aᵀ Z).submatrix id (Sum.map rowSel id)).rank := by rw [hsub_cols]
        _ ≤ (Matrix.fromCols Aᵀ Z).rank := Matrix.rank_submatrix_le _ id (Sum.map rowSel id)
  refine ⟨r, rowSel, colPerm, B, S, Z, hr_eq, hrowSel_inj, hsubInt, hB_unitri, hB_01, hBdet,
    hBunit, fun d j ↦ ?_, hAZ_full, hZ_inj, hker_eq, hunit_cols, hrank_sel, hrank_full⟩
  simpa [Z] using hentries (colPerm.symm d) j

end ReorderingAlgorithm

section ReverseCycleArcRemovalSymmetry

private def reverseIndexedCycle {V : Type*} {G : SimpleGraph V} {t : ℕ} (ht : 0 < t)
    (C : G.toDigraph.IndexedCycle t) : G.toDigraph.IndexedCycle t where
  vertex k := C.vertex ⟨t - 1 - k.1, by omega⟩
  injective k₁ k₂ h := Fin.ext <| by
    have hinj := congrArg Fin.val (C.injective h)
    dsimp only at hinj
    have := k₁.isLt; have := k₂.isLt
    omega
  adj_step k := by
    rw [SimpleGraph.toDigraph_adj]
    by_cases hk : k.1 + 1 < t
    · have hstep := C.adj_step ⟨t - 1 - (k.1 + 1), by omega⟩
      rw [SimpleGraph.toDigraph_adj] at hstep
      have heq1 : (t - 1 - (k.1 + 1) + 1) % t = t - 1 - k.1 := by
        rw [show t - 1 - (k.1 + 1) + 1 = t - 1 - k.1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have hstep' : G.Adj (C.vertex ⟨t - 1 - (k.1 + 1), by omega⟩)
          (C.vertex ⟨t - 1 - k.1, by omega⟩) := by
        simpa [Fin.ext_iff, heq1] using hstep
      simpa [Nat.mod_eq_of_lt hk] using hstep'.symm
    · have hk_eq : k.1 + 1 = t := by omega
      have hstep := C.adj_step ⟨t - 1, by omega⟩
      rw [SimpleGraph.toDigraph_adj] at hstep
      have hmod0 : ((t - 1) + 1) % t = 0 := by
        rw [Nat.sub_add_cancel ht, Nat.mod_self]
      have hstep' : G.Adj (C.vertex ⟨t - 1, by omega⟩) (C.vertex ⟨0, ht⟩) := by
        simpa [Fin.ext_iff, hmod0] using hstep
      have hmodk : (k.1 + 1) % t = 0 := by rw [hk_eq, Nat.mod_self]
      simpa [hmodk, show t - 1 - k.1 = 0 by omega, show t - 1 - 0 = t - 1 by omega] using
        hstep'.symm

private lemma reverseIndexedCycle_not_traverses {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 3 ≤ t) (C : G.toDigraph.IndexedCycle t) {u v : V}
    (huv : ∃ k : Fin t, C.vertex k = u ∧
      C.vertex ⟨(k.1 + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = v) :
    ¬ ∃ l : Fin t, (reverseIndexedCycle (by omega : 0 < t) C).vertex l = u ∧
      (reverseIndexedCycle (by omega : 0 < t) C).vertex
        ⟨(l.1 + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt l.isLt)⟩ = v := by
  rintro ⟨l, hlu, hlv⟩
  apply indexedCycle_not_traverses_swap ht C huv
  by_cases hl : l.1 + 1 < t
  · refine ⟨⟨t - 2 - l.1, by omega⟩, ?_, ?_⟩
    · simpa [reverseIndexedCycle, Nat.mod_eq_of_lt hl, show t - 1 - (l.1 + 1) = t - 2 - l.1 by
        omega] using hlv
    · have heq : (t - 2 - l.1 + 1) % t = t - 1 - l.1 := by
        rw [show t - 2 - l.1 + 1 = t - 1 - l.1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      simpa [reverseIndexedCycle, heq] using hlu
  · have hl_eq : l.1 + 1 = t := by omega
    refine ⟨⟨t - 1, by omega⟩, ?_, ?_⟩
    · simpa [reverseIndexedCycle, hl_eq, Nat.mod_self] using hlv
    · have heq : ((t - 1) + 1) % t = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simpa [reverseIndexedCycle, heq, show t - 1 - l.1 = 0 by omega] using hlu

/-- Section 6 single-variable removal symmetry (`dipa_algorithm_revised_final.tex:719`): removing
any single directed arc `(u, v)` preserves the existence of a spanning directed cycle in
`G.toDigraph`. -/
theorem nonempty_indexedCycle_deleteArc_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (u v : V) :
    Nonempty ((G.toDigraph.deleteArc u v).IndexedCycle (Fintype.card V)) ↔
      Nonempty (G.toDigraph.IndexedCycle (Fintype.card V)) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨{
      vertex := C.vertex
      injective := C.injective
      adj_step := fun k ↦ (Digraph.deleteArc_le G.toDigraph u v) (C.adj_step k) }⟩
  · rintro ⟨C⟩
    by_cases huv : ∃ k : Fin (Fintype.card V), C.vertex k = u ∧
        C.vertex ⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = v
    · let C' := reverseIndexedCycle (by omega : 0 < Fintype.card V) C
      have hnot := reverseIndexedCycle_not_traverses hcard C huv
      refine ⟨{
        vertex := C'.vertex
        injective := C'.injective
        adj_step := fun k ↦ ?_ }⟩
      rw [Digraph.deleteArc_adj]
      exact ⟨C'.adj_step k, fun hpair ↦ hnot ⟨k, hpair⟩⟩
    · refine ⟨{
        vertex := C.vertex
        injective := C.injective
        adj_step := fun k ↦ ?_ }⟩
      rw [Digraph.deleteArc_adj]
      exact ⟨C.adj_step k, fun hpair ↦ huv ⟨k, hpair⟩⟩

/-- Bridge from `Digraph.IndexedCycle (Fintype.card V)` to `SimpleGraph.IsHamiltonian` for
`3 ≤ Fintype.card V`. -/
theorem isHamiltonian_iff_nonempty_indexedCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ Nonempty (G.toDigraph.IndexedCycle (Fintype.card V)) := by
  constructor
  · intro hG
    obtain ⟨a, p, hp⟩ := hG (by omega)
    let σ := permOfHamiltonianCycle hp
    obtain ⟨hcyc, _⟩ := permOfHamiltonianCycle_isCycle hp
    have hadj := permOfHamiltonianCycle_adj hp
    obtain ⟨C, _⟩ := (indexedCycle_iff_isCycle_of_perm (by omega : 2 ≤ Fintype.card V)
      (D := G.toDigraph) (fun v ↦ (SimpleGraph.toDigraph_adj G v (σ v)).mpr (hadj v))).mpr
      (permOfHamiltonianCycle_isCycle hp)
    exact ⟨C⟩
  · rintro ⟨C⟩
    rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard]
    refine ⟨⟨⟨C.vertex, fun {i j} hij ↦ ?_⟩, C.injective⟩⟩
    have key : ∀ {a b : Fin (Fintype.card V)}, (b - a).1 = 1 →
        G.Adj (C.vertex a) (C.vertex b) := by
      intro a b hab
      by_cases hlt : a < b
      · have hval : b.1 = a.1 + 1 := by
          rw [Fin.sub_val_of_le hlt.le] at hab
          omega
        have hstep := C.adj_step a
        rw [SimpleGraph.toDigraph_adj] at hstep
        have hb_eq : b = ⟨(a.1 + 1) % Fintype.card V,
            Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : a.1 + 1 < Fintype.card V), hval])
        rw [hb_eq]
        exact hstep
      · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (by
          intro heq; subst heq
          rw [Fin.coe_sub_iff_le.mpr le_rfl, Nat.sub_self] at hab
          exact one_ne_zero hab.symm)
        rw [Fin.coe_sub_iff_lt.mpr hgt] at hab
        have ha : a.1 = Fintype.card V - 1 := by omega
        have hb : b.1 = 0 := by omega
        have hstep := C.adj_step a
        rw [SimpleGraph.toDigraph_adj] at hstep
        have hmod : (a.1 + 1) % Fintype.card V = 0 := by
          rw [ha, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hb_eq : b = ⟨(a.1 + 1) % Fintype.card V,
            Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ :=
          Fin.ext (by simp [hmod, hb])
        rw [hb_eq]
        exact hstep
    exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun h ↦ (key h).symm) key

/-- Section 6 arc-removal equivalence in `IsHamiltonian` form: for `3 ≤ Fintype.card V` and
any edge/dart `d₀ : G.Dart`, `G` is Hamiltonian if and only if `G.toDigraph.deleteArc d₀.fst d₀.snd`
admits a spanning `IndexedCycle (Fintype.card V)`. -/
theorem isHamiltonian_iff_nonempty_indexedCycle_deleteArc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (d₀ : G.Dart) :
    G.IsHamiltonian ↔
      Nonempty ((G.toDigraph.deleteArc d₀.fst d₀.snd).IndexedCycle (Fintype.card V)) :=
  (isHamiltonian_iff_nonempty_indexedCycle hcard).trans
    (nonempty_indexedCycle_deleteArc_iff hcard d₀.fst d₀.snd).symm

/-- Section 6 optimization equivalence with one dart variable `d₀` fixed to `0`
(`dipa_algorithm_revised_final.tex:719`): a graph `G` on `Fin (m + 3)` is Hamiltonian if and only if
there exists a binary `x ∈ doublyStochasticFeasible G` with `x d₀ = 0` inducing a full-cycle
permutation and attaining `leadingMinorObj = -1` and `rankOneShiftDetObj = -(m + 3)`. -/
theorem isHamiltonian_iff_exists_binary_doublyStochastic_avoiding_dart {m : ℕ}
    {G : SimpleGraph (Fin (m + 3))} (d₀ : G.Dart) :
    G.IsHamiltonian ↔
      ∃ x ∈ doublyStochasticFeasible G,
        x d₀ = 0 ∧
        (∀ d : G.Dart, x d = 0 ∨ x d = 1) ∧
        (∃ σ : Equiv.Perm (Fin (m + 3)),
          dartMatrix G x = σ.permMatrix ℝ ∧ σ.IsCycle ∧ σ.support = Finset.univ) ∧
        leadingMinorObj (dartMatrix G x) = -1 ∧
        rankOneShiftDetObj (dartMatrix G x) = -((m + 3 : ℕ) : ℝ) := by
  have hcard : 3 ≤ Fintype.card (Fin (m + 3)) := by simp
  constructor
  · intro hG
    obtain ⟨C⟩ := (isHamiltonian_iff_nonempty_indexedCycle_deleteArc hcard d₀).mp hG
    let n : ℕ := Fintype.card (Fin (m + 3))
    have hn_pos : 0 < n := by dsimp [n]; omega
    let e : Fin n ≃ Fin (m + 3) :=
      Equiv.ofBijective C.vertex ((Fintype.bijective_iff_injective_and_card C.vertex).mpr
        ⟨C.injective, by simp⟩)
    let σ : Equiv.Perm (Fin (m + 3)) :=
      { toFun := fun u ↦ e ⟨((e.symm u).1 + 1) % n, Nat.mod_lt _ hn_pos⟩
        invFun := fun u ↦ e ⟨((e.symm u).1 + (n - 1)) % n, Nat.mod_lt _ hn_pos⟩
        left_inv := fun u ↦ by
          dsimp only
          rw [e.symm_apply_apply]
          have hlt := (e.symm u).isLt
          have heq : ((((e.symm u).1 + 1) % n) + (n - 1)) % n = (e.symm u).1 := by
            rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + (n - 1) = n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [show (⟨((((e.symm u).1 + 1) % n) + (n - 1)) % n, _⟩ : Fin n) = e.symm u from
            Fin.ext heq, e.apply_symm_apply]
        right_inv := fun u ↦ by
          dsimp only
          rw [e.symm_apply_apply]
          have hlt := (e.symm u).isLt
          have heq : ((((e.symm u).1 + (n - 1)) % n) + 1) % n = (e.symm u).1 := by
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hn_pos,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [show (⟨((((e.symm u).1 + (n - 1)) % n) + 1) % n, _⟩ : Fin n) = e.symm u from
            Fin.ext heq, e.apply_symm_apply] }
    have hstep : ∀ k : Fin n,
        C.vertex ⟨(k.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = σ (C.vertex k) := by
      intro k
      have hek : C.vertex k = e k := rfl
      dsimp only [σ, Equiv.coe_fn_mk]
      rw [hek, e.symm_apply_apply]
      rfl
    have hσ_del : ∀ u : Fin (m + 3), (G.toDigraph.deleteArc d₀.fst d₀.snd).Adj u (σ u) := by
      intro u
      obtain ⟨k, rfl⟩ := e.surjective u
      have hst := C.adj_step k
      rw [hstep k] at hst
      exact hst
    have hσ_adj : ∀ u : Fin (m + 3), G.Adj u (σ u) := fun u ↦
      (SimpleGraph.toDigraph_adj G u (σ u)).mp
        ((Digraph.deleteArc_le G.toDigraph d₀.fst d₀.snd) (hσ_del u))
    have hσ_cyc : σ.IsCycle ∧ σ.support = Finset.univ :=
      (indexedCycle_iff_isCycle_of_perm (by simp : 2 ≤ Fintype.card (Fin (m + 3)))
        hσ_del).mp ⟨C, hstep⟩
    have hσ_ne : σ d₀.fst ≠ d₀.snd := fun heq ↦ by
      have hdel := hσ_del d₀.fst
      rw [heq, Digraph.deleteArc_adj] at hdel
      exact hdel.2 ⟨rfl, rfl⟩
    let x := permDartIndicator G σ
    refine ⟨x, permDartIndicator_mem_doublyStochasticFeasible hσ_adj, ?_, ?_,
      ⟨σ, dartMatrix_permDartIndicator hσ_adj, hσ_cyc.1, hσ_cyc.2⟩, ?_, ?_⟩
    · simp [x, permDartIndicator_apply, hσ_ne.symm]
    · intro d; by_cases h : d.snd = σ d.fst <;> simp [x, permDartIndicator_apply, h]
    · rw [dartMatrix_permDartIndicator hσ_adj]
      exact leadingMinorObj_permMatrix_of_isCycle hσ_cyc.1 hσ_cyc.2
    · rw [dartMatrix_permDartIndicator hσ_adj]
      exact rankOneShiftDetObj_permMatrix_of_isCycle hσ_cyc.1 hσ_cyc.2
  · rintro ⟨x, hx, _, _, ⟨σ, hmat, hcyc, _⟩, _, _⟩
    have hadj : ∀ u : Fin (m + 3), G.Adj u (σ u) := fun u ↦ by
      by_contra hnot
      have h0 : dartMatrix G x u (σ u) = 0 := dartMatrix_apply_of_not_adj x hnot
      rw [hmat] at h0
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h0
    exact SimpleGraph.IsHamiltonian.of_perm hcyc hadj hcard

end ReverseCycleArcRemovalSymmetry

end Papers.arxiv_1503_01815
