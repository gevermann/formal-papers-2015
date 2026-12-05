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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Glynn Matrix, Birkhoff Cycles, and Non-Orthogonality to Birkhoff Edges

Formalization of the cycle-sum normal vector $\mathbf{V}_n$, Birkhoff cycles $\mathcal{M}_n$,
positive/negative cycles, worked examples (`fig2aCycle`, `fig2bCycle`), and the core cycle
non-orthogonality theorem from Trevor Glynn's *A Basis for Slicing Birkhoff Polytopes*
(`arXiv:1509.07597v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

- `definitions.tex`: `glynnMatrixInt`, `glynnMatrix`,
  `matrixDotInt`, `matrixDot`, `IsBirkhoffCycleMatrix`, `BirkhoffCycle`, `fig2aCycle`,
  `fig2bCycle`, `BirkhoffCycle.maximalPos`, `BirkhoffCycle.maximalValue`,
  `BirkhoffCycle.IsPositive`, `BirkhoffCycle.IsNegative`, `BirkhoffCycle.cycleSum`.
- `theorem.tex`: `cycleSum_pos_of_isPositive`,
  `cycleSum_neg_of_isNegative`, `cycleSum_ne_zero`, `matrixDot_glynnMatrix_ne_zero_of_isCycle`.
-/

public section

namespace Papers.arxiv_1509_07597

open Finset Matrix

/-! ### Glynn Normal Matrix and Matrix Inner Product -/

section GlynnMatrix

/-- Integer-valued Glynn normal matrix $\mathbf{V}_n$. -/
def glynnMatrixInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  if n = 1 then Matrix.of (fun _ _ ↦ 1)
  else Matrix.of (fun (i j : Fin n) ↦
    if (i : ℕ) = 0 then 0 else (j : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1))
theorem glynnMatrixInt_def (n : ℕ) :
    glynnMatrixInt n = if n = 1 then Matrix.of (fun (_ _ : Fin n) ↦ (1 : ℤ))
      else Matrix.of (fun (i j : Fin n) ↦
        if (i : ℕ) = 0 then 0 else (j : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1)) := by rfl
@[simp, grind =] theorem glynnMatrixInt_apply (n : ℕ) (i j : Fin n) :
    glynnMatrixInt n i j = if n = 1 then 1
      else if (i : ℕ) = 0 then 0 else (j : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1) := by
  rw [glynnMatrixInt_def]; split_ifs with h1 <;> simp [*]
/-- For $n = 1$, every entry of `glynnMatrixInt 1` equals $1$. -/
theorem glynnMatrixInt_one (i j : Fin 1) : glynnMatrixInt 1 i j = 1 := by simp
/-- Entrywise formula for `glynnMatrixInt n` when $2 \le n$. -/
theorem glynnMatrixInt_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    glynnMatrixInt n i j = if (i : ℕ) = 0 then 0 else (j : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1) := by
  rw [glynnMatrixInt_apply, ite_eq_right (by omega)]
/-- Row $0$ of `glynnMatrixInt n` is zero when $2 \le n$. -/
theorem glynnMatrixInt_zero_row {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : (i : ℕ) = 0)
    (j : Fin n) : glynnMatrixInt n i j = 0 := by
  rw [glynnMatrixInt_apply_of_two_le hn, ite_eq_left hi]
/-- Column $0$ of `glynnMatrixInt n` is zero when $2 \le n$. -/
theorem glynnMatrixInt_zero_col {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {j : Fin n}
    (hj : (j : ℕ) = 0) : glynnMatrixInt n i j = 0 := by
  rw [glynnMatrixInt_apply_of_two_le hn]; split_ifs <;> simp [hj]
/-- Entrywise formula for `glynnMatrixInt n` in positive rows when $2 \le n$. -/
theorem glynnMatrixInt_pos_apply {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : 0 < (i : ℕ))
    (j : Fin n) : glynnMatrixInt n i j = (j : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1) := by
  rw [glynnMatrixInt_apply_of_two_le hn, ite_eq_right hi.ne']
/-- Every entry of `glynnMatrixInt n` is nonnegative. -/
theorem glynnMatrixInt_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ glynnMatrixInt n i j := by
  rw [glynnMatrixInt_apply]; split_ifs <;> positivity
/-- Every row of `glynnMatrixInt n` is monotone in the column index. -/
theorem glynnMatrixInt_row_monotone (n : ℕ) (i : Fin n) {j₁ j₂ : Fin n} (h : j₁ ≤ j₂) :
    glynnMatrixInt n i j₁ ≤ glynnMatrixInt n i j₂ := by
  rw [glynnMatrixInt_apply, glynnMatrixInt_apply]; split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (by positivity)
/-- Difference of two entries in the same positive row of `glynnMatrixInt n`. -/
theorem glynnMatrixInt_row_sub_eq {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : 0 < (i : ℕ))
    (j₁ j₂ : Fin n) : glynnMatrixInt n i j₂ - glynnMatrixInt n i j₁ =
      ((j₂ : ℤ) - (j₁ : ℤ)) * (n : ℤ) ^ ((i : ℕ) - 1) := by
  rw [glynnMatrixInt_pos_apply hn hi j₂, glynnMatrixInt_pos_apply hn hi j₁, sub_mul]

/-- Real-valued Glynn normal matrix $\mathbf{V}_n$. -/
def glynnMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (glynnMatrixInt n).map Int.cast
theorem glynnMatrix_def (n : ℕ) : glynnMatrix n = (glynnMatrixInt n).map Int.cast := by rfl
@[simp, grind =] theorem glynnMatrix_apply (n : ℕ) (i j : Fin n) :
    glynnMatrix n i j = (glynnMatrixInt n i j : ℝ) := by rw [glynnMatrix_def, Matrix.map_apply]
/-- Every entry of `glynnMatrix n` is nonnegative. -/
theorem glynnMatrix_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ glynnMatrix n i j := by
  rw [glynnMatrix_apply]; have := glynnMatrixInt_nonneg n i j; positivity

/-- Frobenius inner product of two $n \times n$ integer matrices. -/
def matrixDotInt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j
theorem matrixDotInt_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matrixDotInt A B = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by rfl
/-- Symmetry of `matrixDotInt`. -/
theorem matrixDotInt_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matrixDotInt A B = matrixDotInt B A := by simp only [matrixDotInt_def, mul_comm]
@[simp] theorem matrixDotInt_neg_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matrixDotInt (-A) B = -matrixDotInt A B := by
  simp only [matrixDotInt_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
@[simp] theorem matrixDotInt_neg_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matrixDotInt A (-B) = -matrixDotInt A B := by
  simp only [matrixDotInt_def, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
/-- Left additivity of `matrixDotInt`. -/
theorem matrixDotInt_add_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℤ) :
    matrixDotInt (A + B) C = matrixDotInt A C + matrixDotInt B C := by
  simp only [matrixDotInt_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
/-- Left subtractivity of `matrixDotInt`. -/
theorem matrixDotInt_sub_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℤ) :
    matrixDotInt (A - B) C = matrixDotInt A C - matrixDotInt B C := by
  simp only [matrixDotInt_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Frobenius inner product of two $n \times n$ real matrices. -/
def matrixDot {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j
theorem matrixDot_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixDot A B = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by rfl
/-- Symmetry of `matrixDot`. -/
theorem matrixDot_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixDot A B = matrixDot B A := by simp only [matrixDot_def, mul_comm]
/-- Left linearity under subtraction for `matrixDot`. -/
theorem matrixDot_sub_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matrixDot (A - B) C = matrixDot A C - matrixDot B C := by
  simp only [matrixDot_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
/-- Right linearity under subtraction for `matrixDot`. -/
theorem matrixDot_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matrixDot A (B - C) = matrixDot A B - matrixDot A C := by
  simp only [matrixDot_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
/-- Left linearity under scalar multiplication for `matrixDot`. -/
theorem matrixDot_smul_left {n : ℕ} (r : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixDot (r • A) B = r * matrixDot A B := by
  simp only [matrixDot_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
/-- Right linearity under scalar multiplication for `matrixDot`. -/
theorem matrixDot_smul_right {n : ℕ} (r : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixDot A (r • B) = r * matrixDot A B := by
  rw [matrixDot_comm, matrixDot_smul_left, matrixDot_comm]
/-- Compatibility of `matrixDot` with integer casting. -/
theorem matrixDot_intCast {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matrixDot (A.map Int.cast) (B.map Int.cast) = (matrixDotInt A B : ℝ) := by
  simp only [matrixDot_def, matrixDotInt_def, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
/-- Compatibility of `matrixDot` with `glynnMatrix` and an integer-cast matrix. -/
theorem matrixDot_glynnMatrix_intCast_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixDot (glynnMatrix n) (A.map Int.cast) = (matrixDotInt A (glynnMatrixInt n) : ℝ) := by
  rw [matrixDot_comm, glynnMatrix_def, matrixDot_intCast]
/-- Compatibility of `matrixDot` with an integer-cast matrix and `glynnMatrix`. -/
theorem matrixDot_intCast_left_glynnMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixDot (A.map Int.cast) (glynnMatrix n) = (matrixDotInt A (glynnMatrixInt n) : ℝ) := by
  rw [glynnMatrix_def, matrixDot_intCast]

end GlynnMatrix

/-! ### Birkhoff Cycle Matrices and Bipartite Simple Cycles -/

section BirkhoffCycleDef

/-- A matrix `M` belongs to $\mathcal{M}_n$ when it equals `τ.permMatrix ℤ - σ.permMatrix ℤ`
for permutations `σ, τ` with `(σ⁻¹ * τ).IsCycle`. -/
def IsBirkhoffCycleMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), (σ⁻¹ * τ).IsCycle ∧ M = τ.permMatrix ℤ - σ.permMatrix ℤ
theorem isBirkhoffCycleMatrix_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsBirkhoffCycleMatrix n M =
      ∃ σ τ : Equiv.Perm (Fin n), (σ⁻¹ * τ).IsCycle ∧ M = τ.permMatrix ℤ - σ.permMatrix ℤ := by
  rfl
@[simp, grind =] theorem isBirkhoffCycleMatrix_iff (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsBirkhoffCycleMatrix n M ↔
      ∃ σ τ : Equiv.Perm (Fin n), (σ⁻¹ * τ).IsCycle ∧ M = τ.permMatrix ℤ - σ.permMatrix ℤ := by
  rfl
/-- Negation preserves `IsBirkhoffCycleMatrix`. -/
theorem isBirkhoffCycleMatrix_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsBirkhoffCycleMatrix n M) : IsBirkhoffCycleMatrix n (-M) := by
  obtain ⟨σ, τ, hcyc, rfl⟩ := (isBirkhoffCycleMatrix_iff n M).mp hM
  refine (isBirkhoffCycleMatrix_iff n _).mpr ⟨τ, σ, ?_, by simp⟩
  exact (show τ⁻¹ * σ = (σ⁻¹ * τ)⁻¹ by simp) ▸ hcyc.inv
/-- Negation equivalence for `IsBirkhoffCycleMatrix`. -/
theorem isBirkhoffCycleMatrix_neg_iff (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsBirkhoffCycleMatrix n (-M) ↔ IsBirkhoffCycleMatrix n M :=
  ⟨fun h ↦ neg_neg M ▸ isBirkhoffCycleMatrix_neg h, isBirkhoffCycleMatrix_neg⟩

private lemma permMatrix_int_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℤ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma finRotate_eq_mk_mod {s : ℕ} (hs : 2 ≤ s) (k : Fin s) :
    finRotate s k = ⟨(k.1 + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  apply Fin.ext; rw [coe_finRotate]; split_ifs with h
  · simp [show k.1 = m from congrArg Fin.val h]
  · have hk : k.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun e ↦ h (Fin.ext e))
    simp [Nat.mod_eq_of_lt (by omega : k.1 + 1 < m + 1)]

private lemma permMatrix_sub_eq_bipartiteSum {n s : ℕ} (hs : 2 ≤ s)
    {σ τ : Equiv.Perm (Fin n)} {rows cols : Fin s → Fin n}
    (hrows : Function.Injective rows) (hτ : ∀ k : Fin s, τ (rows k) = cols k)
    (hσ : ∀ k : Fin s, σ (rows ⟨(k.1 + 1) % s, Nat.mod_lt _ (by omega)⟩) = cols k)
    (hfix : ∀ i : Fin n, i ∉ Set.range rows → τ i = σ i) :
    τ.permMatrix ℤ - σ.permMatrix ℤ =
      ∑ k : Fin s, (Matrix.single (rows k) (cols k) (1 : ℤ) -
        Matrix.single (rows ⟨(k.1 + 1) % s, Nat.mod_lt _ (by omega)⟩) (cols k) (1 : ℤ)) := by
  classical
  let nxt : Fin s → Fin s := fun k ↦ ⟨(k.1 + 1) % s, Nat.mod_lt _ (by omega)⟩
  have hnxt : ∀ k, nxt k = finRotate s k := fun k ↦ (finRotate_eq_mk_mod hs k).symm
  ext i j; simp only [Matrix.sub_apply, Matrix.sum_apply, Finset.sum_sub_distrib,
    Matrix.single_apply, permMatrix_int_apply]
  by_cases hi : ∃ k₀ : Fin s, rows k₀ = i
  · obtain ⟨k₀, rfl⟩ := hi
    let k₁ := (finRotate s).symm k₀
    have hk₁ : nxt k₁ = k₀ := by rw [hnxt, Equiv.apply_symm_apply]
    have hsum1 : (∑ k : Fin s, if rows k = rows k₀ ∧ cols k = j then (1 : ℤ) else 0) =
        if τ (rows k₀) = j then 1 else 0 := by
      rw [Finset.sum_eq_single k₀
        (fun k _ hk ↦ ite_eq_right fun h ↦ hk (hrows h.1)) (by simp)]
      simp [hτ k₀]
    have hsum2 : (∑ k : Fin s, if rows (nxt k) = rows k₀ ∧ cols k = j then (1 : ℤ) else 0) =
        if σ (rows k₀) = j then 1 else 0 := by
      rw [Finset.sum_eq_single k₁
        (fun k _ hk ↦ ite_eq_right fun h ↦
          hk ((finRotate s).eq_symm_apply.mpr ((hnxt k).symm.trans (hrows h.1))))
        (by simp)]
      have hσk₀ : σ (rows k₀) = cols k₁ := hk₁ ▸ hσ k₁
      simp [hk₁, hσk₀]
    change (if τ (rows k₀) = j then (1 : ℤ) else 0) -
        (if σ (rows k₀) = j then 1 else 0) =
      (∑ k : Fin s, if rows k = rows k₀ ∧ cols k = j then (1 : ℤ) else 0) -
        (∑ k : Fin s, if rows (nxt k) = rows k₀ ∧ cols k = j then 1 else 0)
    rw [hsum1, hsum2]
  · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hi ⟨k, h.1⟩,
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hi ⟨nxt k, h.1⟩,
      sub_zero, hfix i (by simpa [Set.mem_range] using hi), sub_self]

/-- Equivalence between `IsBirkhoffCycleMatrix` and directed simple cycles in $K_{n,n}$. -/
theorem isBirkhoffCycleMatrix_iff_bipartiteCycle (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsBirkhoffCycleMatrix n M ↔
      ∃ (s : ℕ) (_ : 2 ≤ s) (rows cols : Fin s → Fin n),
        Function.Injective rows ∧ Function.Injective cols ∧
        M = ∑ k : Fin s, (Matrix.single (rows k) (cols k) (1 : ℤ) -
          Matrix.single (rows ⟨(k.1 + 1) % s, Nat.mod_lt _ (by omega)⟩) (cols k) (1 : ℤ)) := by
  classical
  constructor
  · intro hM
    obtain ⟨σ, τ, hcyc, rfl⟩ := (isBirkhoffCycleMatrix_iff n M).mp hM
    set π := σ⁻¹ * τ; set s := #π.support; have hs := hcyc.two_le_card_support
    obtain ⟨x₀, hx₀, -⟩ := id hcyc
    have hx₀s : x₀ ∈ π.support := Equiv.Perm.mem_support.mpr hx₀
    have hcycOn : π.IsCycleOn π.support :=
      (by ext; simp : (π.support : Set (Fin n)) = {x | π x ≠ x}) ▸ hcyc.isCycleOn
    let rows : Fin s → Fin n := fun k ↦ (π ^ (k : ℕ)) x₀
    let cols : Fin s → Fin n := fun k ↦ τ (rows k)
    have hrows : Function.Injective rows := fun k₁ k₂ hk ↦
      Fin.ext (hcycOn.injOn_pow_apply hx₀s k₁.2 k₂.2 hk)
    refine ⟨s, hs, rows, cols, hrows, τ.injective.comp hrows,
      permMatrix_sub_eq_bipartiteSum hs hrows (fun _ ↦ rfl) ?_ ?_⟩
    · intro k
      have hk' := (hcycOn.pow_apply_eq_pow_apply hx₀s).mpr (Nat.mod_modEq (k.1 + 1) s)
      change σ (π ^ ((k.1 + 1) % s) <| x₀) = cols k
      rw [hk', pow_succ', Equiv.Perm.mul_apply]; simp [π, cols, rows]
    · intro i hi
      by_cases his : i ∈ π.support
      · obtain ⟨k, hklt, hk⟩ := hcycOn.exists_pow_eq hx₀s his; exact absurd ⟨⟨k, hklt⟩, hk⟩ hi
      · rw [Equiv.Perm.notMem_support] at his; simpa [π] using congrArg σ his
  · rintro ⟨s, hs, rows, cols, hrows, hcols, rfl⟩
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair rows cols hrows hcols
    let eRows : Fin s ↪ Fin n := ⟨rows, hrows⟩
    let π := (finRotate s).viaFintypeEmbedding eRows; let σ := τ * π⁻¹
    have hπ : π.IsCycle := (isCycle_finRotate_of_le hs).extendDomain eRows.toEquivRange
    refine (isBirkhoffCycleMatrix_iff n _).mpr ⟨σ, τ,
      (show σ⁻¹ * τ = π by simp [σ, mul_assoc]) ▸ hπ,
      (permMatrix_sub_eq_bipartiteSum hs hrows hτ ?_ ?_).symm⟩
    · intro k
      have hπk : π (rows k) = rows ⟨(k.1 + 1) % s, Nat.mod_lt _ (by omega)⟩ :=
        (finRotate_eq_mk_mod hs k) ▸ (finRotate s).viaFintypeEmbedding_apply_image eRows k
      rw [← hπk]; simp [σ, hτ k]
    · intro i hi
      have hπi := (finRotate s).viaFintypeEmbedding_apply_notMem_range eRows hi
      change τ i = τ (π⁻¹ i); rw [Equiv.Perm.inv_eq_iff_eq.mpr hπi.symm]

/-- A Birkhoff cycle in dimension `n`, represented by its cycle-difference matrix in
$\mathcal{M}_n$. -/
@[ext] structure BirkhoffCycle (n : ℕ) where
  /-- Underlying `n × n` integer matrix in $\mathcal{M}_n$. -/
  mat : Matrix (Fin n) (Fin n) ℤ
  /-- Witness that `mat` belongs to $\mathcal{M}_n$. -/
  isCycle : IsBirkhoffCycleMatrix n mat

namespace BirkhoffCycle

/-- Construct a `BirkhoffCycle n` from two permutations whose ratio `σ⁻¹ * τ` is a cycle. -/
def ofPerms {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : (σ⁻¹ * τ).IsCycle) : BirkhoffCycle n :=
  ⟨τ.permMatrix ℤ - σ.permMatrix ℤ, (isBirkhoffCycleMatrix_iff n _).mpr ⟨σ, τ, h, rfl⟩⟩
theorem ofPerms_def {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : (σ⁻¹ * τ).IsCycle) :
    ofPerms h = ⟨τ.permMatrix ℤ - σ.permMatrix ℤ,
      (isBirkhoffCycleMatrix_iff n _).mpr ⟨σ, τ, h, rfl⟩⟩ := by rfl
@[simp, grind =] theorem mat_ofPerms {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : (σ⁻¹ * τ).IsCycle) :
    (ofPerms h).mat = τ.permMatrix ℤ - σ.permMatrix ℤ := by rfl

/-- Reverse all signs in a `BirkhoffCycle`. -/
def neg {n : ℕ} (c : BirkhoffCycle n) : BirkhoffCycle n :=
  ⟨-c.mat, isBirkhoffCycleMatrix_neg c.isCycle⟩
theorem neg_def {n : ℕ} (c : BirkhoffCycle n) :
    c.neg = ⟨-c.mat, isBirkhoffCycleMatrix_neg c.isCycle⟩ := by rfl
@[simp, grind =] theorem mat_neg {n : ℕ} (c : BirkhoffCycle n) : c.neg.mat = -c.mat := by rfl
@[simp] theorem neg_neg {n : ℕ} (c : BirkhoffCycle n) : c.neg.neg = c := by ext; simp

/-- Any dimension `n` admitting a `BirkhoffCycle n` satisfies `2 ≤ n`. -/
theorem two_le {n : ℕ} (c : BirkhoffCycle n) : 2 ≤ n := by
  classical
  obtain ⟨σ, τ, hcyc, -⟩ := (isBirkhoffCycleMatrix_iff n c.mat).mp c.isCycle
  exact hcyc.two_le_card_support.trans (by simpa using Finset.card_le_univ (σ⁻¹ * τ).support)
/-- Every entry of `c.mat` belongs to `{-1, 0, 1}`. -/
theorem entry_mem {n : ℕ} (c : BirkhoffCycle n) (i j : Fin n) :
    c.mat i j = -1 ∨ c.mat i j = 0 ∨ c.mat i j = 1 := by
  obtain ⟨σ, τ, -, hmat⟩ := (isBirkhoffCycleMatrix_iff n c.mat).mp c.isCycle
  rw [hmat, Matrix.sub_apply, permMatrix_int_apply, permMatrix_int_apply]; split_ifs <;> omega
/-- Every entry of `c.mat` lies in `[-1, 1]`. -/
theorem neg_one_le_entry {n : ℕ} (c : BirkhoffCycle n) (i j : Fin n) : -1 ≤ c.mat i j := by
  rcases c.entry_mem i j with h | h | h <;> omega
/-- Every entry of `c.mat` is at most `1`. -/
theorem entry_le_one {n : ℕ} (c : BirkhoffCycle n) (i j : Fin n) : c.mat i j ≤ 1 := by
  rcases c.entry_mem i j with h | h | h <;> omega
/-- An entry of `c.mat` is nonzero iff it equals `1` or `-1`. -/
theorem entry_ne_zero_iff {n : ℕ} (c : BirkhoffCycle n) (i j : Fin n) :
    c.mat i j ≠ 0 ↔ c.mat i j = 1 ∨ c.mat i j = -1 := by
  rcases c.entry_mem i j with h | h | h <;> simp [h]

private lemma sum_eq_zero_of_dichotomy {n : ℕ} {f : Fin n → ℤ}
    (hf : (∀ k, f k = 0) ∨
      ∃ a b : Fin n, a ≠ b ∧ f a = 1 ∧ f b = -1 ∧ ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin n, f k = 0 := by
  rcases hf with h0 | ⟨a, b, hne, ha, hb, hrest⟩
  · exact Finset.sum_eq_zero fun k _ ↦ h0 k
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
    have h0 : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 := Finset.sum_eq_zero fun k hk ↦
      hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
    omega

private lemma eq_of_dichotomy_one {n : ℕ} {f : Fin n → ℤ}
    (hf : (∀ k, f k = 0) ∨
      ∃ a b : Fin n, a ≠ b ∧ f a = 1 ∧ f b = -1 ∧ ∀ k, k ≠ a → k ≠ b → f k = 0)
    {x y : Fin n} (hx : f x = 1) (hy : f y = 1) : x = y := by
  rcases hf with h0 | ⟨a, b, _, ha, hb, hrest⟩
  · exact absurd (h0 x ▸ hx) (by decide)
  · by_contra hne; have h1 : x = a ∨ x = b := by by_contra h; simp_all
    have h2 : y = a ∨ y = b := by by_contra h; simp_all
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all

/-- Each row of `c.mat` is zero or has a unique `+1` and unique `-1`. -/
theorem row_dichotomy {n : ℕ} (c : BirkhoffCycle n) (i : Fin n) :
    (∀ j : Fin n, c.mat i j = 0) ∨
      ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ c.mat i j₁ = 1 ∧ c.mat i j₂ = -1 ∧
        ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → c.mat i j = 0 := by
  obtain ⟨σ, τ, -, hmat⟩ := (isBirkhoffCycleMatrix_iff n c.mat).mp c.isCycle
  by_cases h : τ i = σ i
  · exact Or.inl fun j ↦ by
      rw [hmat, Matrix.sub_apply, permMatrix_int_apply, permMatrix_int_apply, h, sub_self]
  · refine Or.inr ⟨τ i, σ i, h, ?_, ?_, ?_⟩ <;> (try intro j hj1 hj2) <;>
      rw [hmat, Matrix.sub_apply, permMatrix_int_apply, permMatrix_int_apply]
    · simp [Ne.symm h]
    · simp [h]
    · simp [Ne.symm hj1, Ne.symm hj2]

/-- Each column of `c.mat` is zero or has a unique `+1` and unique `-1`. -/
theorem col_dichotomy {n : ℕ} (c : BirkhoffCycle n) (j : Fin n) :
    (∀ i : Fin n, c.mat i j = 0) ∨
      ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ c.mat i₁ j = 1 ∧ c.mat i₂ j = -1 ∧
        ∀ i : Fin n, i ≠ i₁ → i ≠ i₂ → c.mat i j = 0 := by
  obtain ⟨σ, τ, -, hmat⟩ := (isBirkhoffCycleMatrix_iff n c.mat).mp c.isCycle
  by_cases h : τ.symm j = σ.symm j
  · refine Or.inl fun i ↦ ?_
    rw [hmat, Matrix.sub_apply, permMatrix_int_apply, permMatrix_int_apply]
    have hiff : τ i = j ↔ σ i = j := by rw [← τ.eq_symm_apply, ← σ.eq_symm_apply, h]
    split_ifs <;> simp_all
  · refine Or.inr ⟨τ.symm j, σ.symm j, h, ?_, ?_, ?_⟩ <;> (try intro i h1 h2) <;>
      rw [hmat, Matrix.sub_apply, permMatrix_int_apply, permMatrix_int_apply]
    · rw [ite_eq_left (τ.apply_symm_apply j), ite_eq_right (fun e ↦ h (σ.eq_symm_apply.mpr e)),
        sub_zero]
    · rw [ite_eq_right (fun e ↦ h (τ.eq_symm_apply.mpr e).symm), ite_eq_left (σ.apply_symm_apply j),
        zero_sub]
    · rw [ite_eq_right (fun e ↦ h1 (τ.eq_symm_apply.mpr e)),
        ite_eq_right (fun e ↦ h2 (σ.eq_symm_apply.mpr e)), sub_zero]

/-- Row sum of `c.mat` is zero in every row. -/
theorem row_sum_eq_zero {n : ℕ} (c : BirkhoffCycle n) (i : Fin n) :
    ∑ j : Fin n, c.mat i j = 0 := sum_eq_zero_of_dichotomy (c.row_dichotomy i)
/-- Column sum of `c.mat` is zero in every column. -/
theorem col_sum_eq_zero {n : ℕ} (c : BirkhoffCycle n) (j : Fin n) :
    ∑ i : Fin n, c.mat i j = 0 := sum_eq_zero_of_dichotomy (c.col_dichotomy j)
/-- Uniqueness of the `+1` entry in a row of `c.mat`. -/
theorem eq_of_mat_eq_one_row {n : ℕ} (c : BirkhoffCycle n) {i j₁ j₂ : Fin n}
    (h1 : c.mat i j₁ = 1) (h2 : c.mat i j₂ = 1) : j₁ = j₂ :=
  eq_of_dichotomy_one (c.row_dichotomy i) h1 h2
/-- Uniqueness of the `-1` entry in a row of `c.mat`. -/
theorem eq_of_mat_eq_neg_one_row {n : ℕ} (c : BirkhoffCycle n) {i j₁ j₂ : Fin n}
    (h1 : c.mat i j₁ = -1) (h2 : c.mat i j₂ = -1) : j₁ = j₂ :=
  c.neg.eq_of_mat_eq_one_row (i := i) (by simp [h1]) (by simp [h2])
/-- Uniqueness of the `+1` entry in a column of `c.mat`. -/
theorem eq_of_mat_eq_one_col {n : ℕ} (c : BirkhoffCycle n) {i₁ i₂ j : Fin n}
    (h1 : c.mat i₁ j = 1) (h2 : c.mat i₂ j = 1) : i₁ = i₂ :=
  eq_of_dichotomy_one (c.col_dichotomy j) h1 h2
/-- Uniqueness of the `-1` entry in a column of `c.mat`. -/
theorem eq_of_mat_eq_neg_one_col {n : ℕ} (c : BirkhoffCycle n) {i₁ i₂ j : Fin n}
    (h1 : c.mat i₁ j = -1) (h2 : c.mat i₂ j = -1) : i₁ = i₂ :=
  c.neg.eq_of_mat_eq_one_col (j := j) (by simp [h1]) (by simp [h2])
/-- A `+1` entry in a row is paired with a unique `-1` entry in the same row. -/
theorem exists_neg_of_pos_in_row {n : ℕ} (c : BirkhoffCycle n) {i j₁ : Fin n}
    (h1 : c.mat i j₁ = 1) : ∃ j₂ : Fin n, j₂ ≠ j₁ ∧ c.mat i j₂ = -1 ∧
      ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → c.mat i j = 0 := by
  rcases c.row_dichotomy i with h0 | ⟨a, b, hab, ha, hb, hrest⟩
  · exact absurd (h0 j₁ ▸ h1) (by decide)
  · obtain rfl : j₁ = a := c.eq_of_mat_eq_one_row h1 ha; exact ⟨b, hab.symm, hb, hrest⟩
/-- A `-1` entry in a row is paired with a unique `+1` entry in the same row. -/
theorem exists_pos_of_neg_in_row {n : ℕ} (c : BirkhoffCycle n) {i j₂ : Fin n}
    (h2 : c.mat i j₂ = -1) : ∃ j₁ : Fin n, j₁ ≠ j₂ ∧ c.mat i j₁ = 1 ∧
      ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → c.mat i j = 0 := by
  rcases c.row_dichotomy i with h0 | ⟨a, b, hab, ha, hb, hrest⟩
  · exact absurd (h0 j₂ ▸ h2) (by decide)
  · obtain rfl : j₂ = b := c.eq_of_mat_eq_neg_one_row h2 hb; exact ⟨a, hab, ha, hrest⟩

/-- Support of `c.mat`, i.e., positions `(i, j)` with nonzero entry. -/
def support {n : ℕ} (c : BirkhoffCycle n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ c.mat p.1 p.2 ≠ 0)
theorem support_def {n : ℕ} (c : BirkhoffCycle n) :
    c.support = Finset.univ.filter (fun p : Fin n × Fin n ↦ c.mat p.1 p.2 ≠ 0) := by rfl
@[simp, grind =] theorem mem_support_iff {n : ℕ} (c : BirkhoffCycle n) (p : Fin n × Fin n) :
    p ∈ c.support ↔ c.mat p.1 p.2 ≠ 0 := by rw [support_def, Finset.mem_filter]; simp
/-- The support of a `BirkhoffCycle` is nonempty. -/
theorem support_nonempty {n : ℕ} (c : BirkhoffCycle n) : c.support.Nonempty := by
  obtain ⟨σ, τ, hcyc, hmat⟩ := (isBirkhoffCycleMatrix_iff n c.mat).mp c.isCycle
  obtain ⟨i, hi, -⟩ := hcyc; have hne : τ i ≠ σ i := fun heq ↦ hi (by simp [heq])
  refine ⟨(i, τ i), (c.mem_support_iff _).mpr ?_⟩
  rw [hmat, Matrix.sub_apply, permMatrix_int_apply, permMatrix_int_apply]; simp [hne.symm]
@[simp, grind =] theorem neg_support {n : ℕ} (c : BirkhoffCycle n) :
    c.neg.support = c.support := by ext; simp

/-- Predicate characterizing the lexicographically largest position in `c.support`. -/
def IsMaximalPos {n : ℕ} (c : BirkhoffCycle n) (p : Fin n × Fin n) : Prop :=
  p ∈ c.support ∧ ∀ q ∈ c.support, q ≠ p → q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
theorem isMaximalPos_def {n : ℕ} (c : BirkhoffCycle n) (p : Fin n × Fin n) :
    c.IsMaximalPos p =
      (p ∈ c.support ∧ ∀ q ∈ c.support, q ≠ p → q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) := by rfl
@[simp, grind =] theorem isMaximalPos_iff {n : ℕ} (c : BirkhoffCycle n) (p : Fin n × Fin n) :
    c.IsMaximalPos p ↔
      p ∈ c.support ∧ ∀ q ∈ c.support, q ≠ p → q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2) := by rfl

/-- Unique lexicographically maximal (bottommost, then rightmost) element of `c.support`. -/
def maximalPos {n : ℕ} (c : BirkhoffCycle n) : Fin n × Fin n :=
  ofLex ((c.support.image toLex).max' (c.support_nonempty.image toLex))
theorem maximalPos_def {n : ℕ} (c : BirkhoffCycle n) :
    c.maximalPos = ofLex ((c.support.image toLex).max' (c.support_nonempty.image toLex)) := by rfl
/-- `c.maximalPos` belongs to `c.support`. -/
theorem maximalPos_mem_support {n : ℕ} (c : BirkhoffCycle n) : c.maximalPos ∈ c.support := by
  rw [maximalPos_def]
  rcases Finset.mem_image.mp (Finset.max'_mem _ (c.support_nonempty.image toLex)) with ⟨q, h, e⟩
  simpa [← e] using h
/-- Every other element of `c.support` precedes `c.maximalPos` in lexicographic order. -/
theorem isMaximalPos_maximalPos {n : ℕ} (c : BirkhoffCycle n) :
    ∀ p ∈ c.support, p ≠ c.maximalPos →
      p.1 < c.maximalPos.1 ∨ (p.1 = c.maximalPos.1 ∧ p.2 < c.maximalPos.2) := by
  intro p hp hpne
  have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem toLex hp)
  exact Prod.Lex.toLex_lt_toLex.mp (lt_of_le_of_ne
    (by rw [maximalPos_def, toLex_ofLex]; exact hle)
    (fun h ↦ hpne (by simpa using congrArg ofLex h)))
/-- `c.maximalPos` satisfies `c.IsMaximalPos`. -/
theorem maximalPos_isMaximalPos {n : ℕ} (c : BirkhoffCycle n) : c.IsMaximalPos c.maximalPos :=
  (c.isMaximalPos_iff _).mpr ⟨c.maximalPos_mem_support, c.isMaximalPos_maximalPos⟩
/-- Uniqueness of the maximal position in `c.support`. -/
theorem maximalPos_unique {n : ℕ} (c : BirkhoffCycle n) {p : Fin n × Fin n}
    (hp : c.IsMaximalPos p) : p = c.maximalPos := by
  by_contra hne
  rcases (c.isMaximalPos_iff p).mp hp with ⟨hp_mem, hp_max⟩
  exact lt_asymm (Prod.Lex.toLex_lt_toLex.mpr (c.isMaximalPos_maximalPos p hp_mem hne))
    (Prod.Lex.toLex_lt_toLex.mpr (hp_max c.maximalPos c.maximalPos_mem_support (Ne.symm hne)))
@[simp, grind =] theorem maximalPos_neg {n : ℕ} (c : BirkhoffCycle n) :
    c.neg.maximalPos = c.maximalPos := by
  symm; refine c.neg.maximalPos_unique ((c.neg.isMaximalPos_iff _).mpr
    ⟨by simpa using c.maximalPos_mem_support, fun q hq hqne ↦ ?_⟩)
  rw [neg_support] at hq; exact c.isMaximalPos_maximalPos q hq hqne

/-- The row index of `c.maximalPos` is at least `1`. -/
theorem one_le_maximalPos_fst {n : ℕ} (c : BirkhoffCycle n) : 1 ≤ (c.maximalPos.1 : ℕ) := by
  rcases c.col_dichotomy c.maximalPos.2 with h0 | ⟨i₁, i₂, h12, hi1, hi2, _⟩
  · exact absurd (h0 c.maximalPos.1) ((c.mem_support_iff _).mp c.maximalPos_mem_support)
  · obtain ⟨i', hi'ne, hi'nz⟩ : ∃ i', i' ≠ c.maximalPos.1 ∧ c.mat i' c.maximalPos.2 ≠ 0 := by
      by_cases h : c.maximalPos.1 = i₁ <;>
        [exact ⟨i₂, fun e ↦ h12 (h.symm.trans e.symm), by simp [hi2]⟩;
         exact ⟨i₁, Ne.symm h, by simp [hi1]⟩]
    rcases c.isMaximalPos_maximalPos _ ((c.mem_support_iff _).mpr hi'nz)
        (fun (h : (i', c.maximalPos.2) = c.maximalPos) ↦ hi'ne (congrArg Prod.fst h)) with
        hlt | ⟨_, hcol⟩
    · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    · exact absurd rfl hcol.ne
/-- The column index of `c.maximalPos` is at least `1`. -/
theorem one_le_maximalPos_snd {n : ℕ} (c : BirkhoffCycle n) : 1 ≤ (c.maximalPos.2 : ℕ) := by
  rcases c.row_dichotomy c.maximalPos.1 with h0 | ⟨j₁, j₂, h12, hj1, hj2, _⟩
  · exact absurd (h0 c.maximalPos.2) ((c.mem_support_iff _).mp c.maximalPos_mem_support)
  · obtain ⟨j', hj'ne, hj'nz⟩ : ∃ j', j' ≠ c.maximalPos.2 ∧ c.mat c.maximalPos.1 j' ≠ 0 := by
      by_cases h : c.maximalPos.2 = j₁ <;>
        [exact ⟨j₂, fun e ↦ h12 (h.symm.trans e.symm), by simp [hj2]⟩;
         exact ⟨j₁, Ne.symm h, by simp [hj1]⟩]
    rcases c.isMaximalPos_maximalPos _ ((c.mem_support_iff _).mpr hj'nz)
        (fun (h : (c.maximalPos.1, j') = c.maximalPos) ↦ hj'ne (congrArg Prod.snd h)) with
        hlt | ⟨_, hcol⟩
    · exact absurd rfl hlt.ne
    · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hcol)

/-- Value of the Glynn matrix $\mathbf{V}_n$ at `c.maximalPos`. -/
def maximalValue {n : ℕ} (c : BirkhoffCycle n) : ℤ :=
  glynnMatrixInt n c.maximalPos.1 c.maximalPos.2
theorem maximalValue_def {n : ℕ} (c : BirkhoffCycle n) :
    c.maximalValue = glynnMatrixInt n c.maximalPos.1 c.maximalPos.2 := by rfl
/-- Explicit formula for `c.maximalValue`. -/
theorem maximalValue_eq {n : ℕ} (c : BirkhoffCycle n) :
    c.maximalValue = (c.maximalPos.2 : ℤ) * (n : ℤ) ^ ((c.maximalPos.1 : ℕ) - 1) := by
  rw [maximalValue_def, glynnMatrixInt_pos_apply c.two_le c.one_le_maximalPos_fst]
/-- The maximal entry `c.maximalValue` in $\mathbf{V}_n$ is strictly positive. -/
theorem maximalValue_pos {n : ℕ} (c : BirkhoffCycle n) : 0 < c.maximalValue := by
  rw [c.maximalValue_eq]
  have hn := c.two_le; have hs := c.one_le_maximalPos_snd
  have hn0 : (0 : ℤ) < n := by omega
  have hs0 : (0 : ℤ) < c.maximalPos.2 := by omega
  positivity
@[simp, grind =] theorem maximalValue_neg {n : ℕ} (c : BirkhoffCycle n) :
    c.neg.maximalValue = c.maximalValue := by simp [maximalValue_def]

/-- A `BirkhoffCycle` is positive when its entry at `maximalPos` is `+1`. -/
def IsPositive {n : ℕ} (c : BirkhoffCycle n) : Prop :=
  c.mat c.maximalPos.1 c.maximalPos.2 = 1
theorem isPositive_def {n : ℕ} (c : BirkhoffCycle n) :
    c.IsPositive = (c.mat c.maximalPos.1 c.maximalPos.2 = 1) := by rfl
@[simp, grind =] theorem isPositive_iff {n : ℕ} (c : BirkhoffCycle n) :
    c.IsPositive ↔ c.mat c.maximalPos.1 c.maximalPos.2 = 1 := by rfl
/-- A `BirkhoffCycle` is negative when its entry at `maximalPos` is `-1`. -/
def IsNegative {n : ℕ} (c : BirkhoffCycle n) : Prop :=
  c.mat c.maximalPos.1 c.maximalPos.2 = -1
theorem isNegative_def {n : ℕ} (c : BirkhoffCycle n) :
    c.IsNegative = (c.mat c.maximalPos.1 c.maximalPos.2 = -1) := by rfl
@[simp, grind =] theorem isNegative_iff {n : ℕ} (c : BirkhoffCycle n) :
    c.IsNegative ↔ c.mat c.maximalPos.1 c.maximalPos.2 = -1 := by rfl
/-- Every `BirkhoffCycle` is either positive or negative. -/
theorem isPositive_or_isNegative {n : ℕ} (c : BirkhoffCycle n) : c.IsPositive ∨ c.IsNegative := by
  have h := (c.entry_ne_zero_iff _ _).mp ((c.mem_support_iff _).mp c.maximalPos_mem_support)
  rcases h with h | h
  · exact Or.inl (c.isPositive_iff.mpr h)
  · exact Or.inr (c.isNegative_iff.mpr h)
/-- No `BirkhoffCycle` is both positive and negative. -/
theorem not_isPositive_and_isNegative {n : ℕ} (c : BirkhoffCycle n) :
    ¬(c.IsPositive ∧ c.IsNegative) := by
  rintro ⟨h1, h2⟩; rw [c.isPositive_iff] at h1; rw [c.isNegative_iff] at h2; omega
/-- Negating a cycle swaps positivity to negativity. -/
theorem neg_isPositive_iff {n : ℕ} (c : BirkhoffCycle n) : c.neg.IsPositive ↔ c.IsNegative := by
  simp only [isPositive_iff, isNegative_iff, mat_neg, Matrix.neg_apply, maximalPos_neg]; omega
/-- Negating a cycle swaps negativity to positivity. -/
theorem neg_isNegative_iff {n : ℕ} (c : BirkhoffCycle n) : c.neg.IsNegative ↔ c.IsPositive := by
  simp only [isNegative_iff, isPositive_iff, mat_neg, Matrix.neg_apply, maximalPos_neg]; omega

/-- The integer cycle sum $\sum c = \mathbf{V}_n \cdot \mathbf{M}$. -/
def cycleSum {n : ℕ} (c : BirkhoffCycle n) : ℤ := matrixDotInt c.mat (glynnMatrixInt n)
theorem cycleSum_def {n : ℕ} (c : BirkhoffCycle n) :
    c.cycleSum = matrixDotInt c.mat (glynnMatrixInt n) := by rfl
@[simp, grind =] theorem cycleSum_neg {n : ℕ} (c : BirkhoffCycle n) :
    c.neg.cycleSum = -c.cycleSum := by simp [cycleSum_def]
/-- Cast of `c.cycleSum` to `ℝ` equals the real Frobenius dot product with `glynnMatrix n`. -/
theorem cycleSum_cast {n : ℕ} (c : BirkhoffCycle n) :
    (c.cycleSum : ℝ) = matrixDot (c.mat.map Int.cast) (glynnMatrix n) := by
  rw [cycleSum_def, matrixDot_intCast_left_glynnMatrix]
/-- Real inner product `matrixDot (glynnMatrix n) (c.mat.map Int.cast)` equals
`(c.cycleSum : ℝ)`. -/
theorem matrixDot_glynnMatrix_eq_cycleSum {n : ℕ} (c : BirkhoffCycle n) :
    matrixDot (glynnMatrix n) (c.mat.map Int.cast) = (c.cycleSum : ℝ) := by
  rw [matrixDot_comm, cycleSum_cast]

end BirkhoffCycle

end BirkhoffCycleDef

/-! ### Worked Examples (Figure 2a and Figure 2b) -/

section Examples

private def fig2aTau : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def fig2aSigma : Equiv.Perm (Fin 4) := fig2aTau * (finRotate 4)⁻¹
private lemma fig2a_isCycle : (fig2aSigma⁻¹ * fig2aTau).IsCycle :=
  (show fig2aSigma⁻¹ * fig2aTau = finRotate 4 by simp [fig2aSigma, mul_assoc]) ▸
    isCycle_finRotate_of_le (by omega)
/-- Worked positive $4 \times 4$ Birkhoff cycle of length $8$. -/
def fig2aCycle : BirkhoffCycle 4 := BirkhoffCycle.ofPerms fig2a_isCycle
/-- Exact matrix entries of `fig2aCycle`. -/
theorem fig2aCycle_mat_eq :
    fig2aCycle.mat = Matrix.of (fun i j : Fin 4 ↦
      if (i, j) = (0, 0) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 1) ∨ (i, j) = (3, 3) then 1
      else if (i, j) = (0, 3) ∨ (i, j) = (1, 0) ∨ (i, j) = (2, 2) ∨ (i, j) = (3, 1) then -1
      else 0) := by ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Maximal position of `fig2aCycle` is `(3, 3)`. -/
theorem fig2aCycle_maximalPos : fig2aCycle.maximalPos = (3, 3) := by decide
/-- Maximal entry of `fig2aCycle` in $\mathbf{V}_4$ is `48`. -/
theorem fig2aCycle_maximalValue : fig2aCycle.maximalValue = 48 := by decide
/-- `fig2aCycle` is a positive Birkhoff cycle. -/
theorem fig2aCycle_isPositive : fig2aCycle.IsPositive := by rw [fig2aCycle.isPositive_iff]; decide
/-- The cycle sum of `fig2aCycle` is `30`. -/
theorem fig2aCycle_cycleSum : fig2aCycle.cycleSum = 30 := by decide

private def fig2bEmb : Fin 3 ↪ Fin 4 where
  toFun | 0 => 0 | 1 => 3 | 2 => 2
  inj' := by decide
private def fig2bPi : Equiv.Perm (Fin 4) := (finRotate 3).viaFintypeEmbedding fig2bEmb
private def fig2bTau : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3
private def fig2bSigma : Equiv.Perm (Fin 4) := fig2bTau * fig2bPi⁻¹
private lemma fig2b_isCycle : (fig2bSigma⁻¹ * fig2bTau).IsCycle :=
  (show fig2bSigma⁻¹ * fig2bTau = fig2bPi by simp [fig2bSigma, mul_assoc]) ▸
    (isCycle_finRotate_of_le (by omega)).extendDomain fig2bEmb.toEquivRange
/-- Worked negative $4 \times 4$ Birkhoff cycle of length $6$. -/
def fig2bCycle : BirkhoffCycle 4 := BirkhoffCycle.ofPerms fig2b_isCycle
/-- Exact matrix entries of `fig2bCycle`. -/
theorem fig2bCycle_mat_eq :
    fig2bCycle.mat = Matrix.of (fun i j : Fin 4 ↦
      if (i, j) = (0, 2) ∨ (i, j) = (2, 3) ∨ (i, j) = (3, 0) then 1
      else if (i, j) = (0, 3) ∨ (i, j) = (2, 0) ∨ (i, j) = (3, 2) then -1
      else 0) := by ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Maximal position of `fig2bCycle` is `(3, 2)`. -/
theorem fig2bCycle_maximalPos : fig2bCycle.maximalPos = (3, 2) := by decide
/-- Maximal entry of `fig2bCycle` in $\mathbf{V}_4$ is `32`. -/
theorem fig2bCycle_maximalValue : fig2bCycle.maximalValue = 32 := by decide
/-- `fig2bCycle` is a negative Birkhoff cycle. -/
theorem fig2bCycle_isNegative : fig2bCycle.IsNegative := by rw [fig2bCycle.isNegative_iff]; decide
/-- The cycle sum of `fig2bCycle` is `-20`. -/
theorem fig2bCycle_cycleSum : fig2bCycle.cycleSum = -20 := by decide

end Examples

/-! ### Positivity / Negativity of Cycle Sums and Core Cycle Theorem -/

section CycleSumSign

private lemma strictMono_fin_le_sub {s : ℕ} {u : Fin s → ℕ} (hu : StrictMono u)
    {B : ℕ} (hB : ∀ k : Fin s, u k ≤ B) (k : Fin s) : u k + (s - 1 - k.1) ≤ B := by
  have hstep : ∀ d : ℕ, (hd : k.1 + d < s) → u k + d ≤ u ⟨k.1 + d, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (by omega))
        (hu (by simp [Fin.lt_def] : (⟨k.1 + d, by omega⟩ : Fin s) < ⟨k.1 + (d + 1), hd⟩)))
  exact (hstep (s - 1 - k.1) (by omega)).trans (hB ⟨k.1 + (s - 1 - k.1), by omega⟩)

private lemma worst_case_sum_lt_pow (n K : ℕ) :
    ∑ m ∈ Finset.range K, ((n : ℤ) - (K : ℤ) + (m : ℤ)) * (n : ℤ) ^ m < (n : ℤ) ^ K := by
  have hrem : 0 ≤ ∑ m ∈ Finset.range K, ((K : ℤ) - 1 - (m : ℤ)) * (n : ℤ) ^ m :=
    Finset.sum_nonneg fun m hm ↦ by
      have hm' := Finset.mem_range.mp hm; have hc : 0 ≤ (K : ℤ) - 1 - (m : ℤ) := by omega
      positivity
  have hcombine :
      ∑ m ∈ Finset.range K, ((n : ℤ) - (K : ℤ) + (m : ℤ)) * (n : ℤ) ^ m +
        ∑ m ∈ Finset.range K, ((K : ℤ) - 1 - (m : ℤ)) * (n : ℤ) ^ m =
        ∑ m ∈ Finset.range K, ((n : ℤ) ^ (m + 1) - (n : ℤ) ^ m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']; ring
  have htele := Finset.sum_range_sub (fun m ↦ (n : ℤ) ^ m) K
  rw [pow_zero] at htele; linarith

private lemma rowContrib_eq_sub {n : ℕ} (c : BirkhoffCycle n) {i jPos jNeg : Fin n}
    (hne : jPos ≠ jNeg) (hpos : c.mat i jPos = 1) (hneg : c.mat i jNeg = -1)
    (hrest : ∀ j : Fin n, j ≠ jPos → j ≠ jNeg → c.mat i j = 0) :
    ∑ j : Fin n, c.mat i j * glynnMatrixInt n i j =
      glynnMatrixInt n i jPos - glynnMatrixInt n i jNeg := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jPos),
    ← Finset.add_sum_erase (Finset.univ.erase jPos) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jNeg⟩),
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hrest j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        (Finset.mem_erase.mp hj).1, zero_mul],
    hpos, one_mul, hneg, neg_one_mul]; ring

/-- Every positive Birkhoff cycle has strictly positive cycle sum. -/
theorem cycleSum_pos_of_isPositive {n : ℕ} (c : BirkhoffCycle n) (hc : c.IsPositive) :
    0 < c.cycleSum := by
  classical
  have hn2 := c.two_le; set r := c.maximalPos.1; set s := c.maximalPos.2
  have hr1 := c.one_le_maximalPos_fst; have hrs : c.mat r s = 1 := (c.isPositive_iff).mp hc
  let rowContrib : Fin n → ℤ := fun i ↦ ∑ j : Fin n, c.mat i j * glynnMatrixInt n i j
  have hsum_eq : c.cycleSum = rowContrib r + ∑ i ∈ Finset.univ.erase r, rowContrib i := by
    rw [c.cycleSum_def, matrixDotInt_def]
    exact (Finset.add_sum_erase Finset.univ rowContrib (Finset.mem_univ r)).symm
  have hrow_r : (n : ℤ) ^ ((r : ℕ) - 1) ≤ rowContrib r := by
    obtain ⟨s', hs'ne, hs'mat, hs'rest⟩ := c.exists_neg_of_pos_in_row hrs
    have hs'_lt : s' < s := by
      rcases c.isMaximalPos_maximalPos (r, s')
          ((c.mem_support_iff (r, s')).mpr (by dsimp; omega))
          (fun (h : (r, s') = c.maximalPos) ↦ hs'ne (congrArg Prod.snd h)) with
          hlt | ⟨_, hcol⟩ <;> [exact absurd rfl hlt.ne; exact hcol]
    rw [show rowContrib r = glynnMatrixInt n r s - glynnMatrixInt n r s' from
      rowContrib_eq_sub c hs'ne.symm hrs hs'mat hs'rest, glynnMatrixInt_row_sub_eq hn2 hr1 s' s]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
      (by have : (s' : ℕ) < s := hs'_lt; omega) (by positivity))
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦
    1 ≤ (i : ℕ) ∧ (i : ℕ) < (r : ℕ) ∧ ∃ j : Fin n, c.mat i j = -1)
  have hI_sub : I ⊆ Finset.univ.erase r := fun i hi ↦
    Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Finset.mem_filter.mp hi).2.2.1, Finset.mem_univ i⟩
  have hsum_erase : ∑ i ∈ Finset.univ.erase r, rowContrib i = ∑ i ∈ I, rowContrib i := by
    rw [← Finset.sum_sdiff hI_sub]
    have hs0 : ∑ i ∈ (Finset.univ.erase r) \ I, rowContrib i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        obtain ⟨hi_er, hi_nI⟩ := Finset.mem_sdiff.mp hi
        by_cases hi0 : (i : ℕ) = 0
        · rw [glynnMatrixInt_zero_row hn2 hi0 j, mul_zero]
        · by_cases hir : (r : ℕ) < (i : ℕ)
          · have hz : c.mat i j = 0 := by_contra fun hnz ↦ by
              rcases c.isMaximalPos_maximalPos (i, j) ((c.mem_support_iff (i, j)).mpr hnz)
                  (fun (h : (i, j) = c.maximalPos) ↦
                    hir.ne' (congrArg Fin.val (congrArg Prod.fst h))) with hlt | ⟨heq, _⟩
              · exact lt_asymm hir hlt
              · exact hir.ne' (congrArg Fin.val heq)
            rw [hz, zero_mul]
          · have hne : i ≠ r := (Finset.mem_erase.mp hi_er).1
            rcases c.row_dichotomy i with h0 | ⟨_, j₂, _, _, hj2, _⟩
            · rw [h0 j, zero_mul]
            · exact absurd (Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, by omega, by omega, j₂, hj2⟩) hi_nI
    rw [hs0, zero_add]
  let jNeg : Fin n → Fin n := fun i ↦
    if h : ∃ j : Fin n, c.mat i j = -1 then Classical.choose h else ⟨0, by omega⟩
  have hjNeg_spec : ∀ i ∈ I, c.mat i (jNeg i) = -1 := fun i hi ↦ by
    have hex := (Finset.mem_filter.mp hi).2.2.2; dsimp [jNeg]; split_ifs
    exact Classical.choose_spec hex
  have hjNeg_inj : Set.InjOn jNeg I := fun i₁ hi₁ i₂ hi₂ heq ↦
    c.eq_of_mat_eq_neg_one_col (heq ▸ hjNeg_spec i₁ hi₁) (hjNeg_spec i₂ hi₂)
  have hrow_I_lb :
      ∑ i ∈ I, -((jNeg i : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1)) ≤ ∑ i ∈ I, rowContrib i :=
    Finset.sum_le_sum fun i hi ↦ by
      obtain ⟨jPos, hjne, hjpos, hjrest⟩ := c.exists_pos_of_neg_in_row (hjNeg_spec i hi)
      dsimp [rowContrib]; rw [rowContrib_eq_sub c hjne hjpos (hjNeg_spec i hi) hjrest,
        glynnMatrixInt_pos_apply hn2 (Finset.mem_filter.mp hi).2.1 (jNeg i)]
      linarith [glynnMatrixInt_nonneg n i jPos]
  have hcycle_lb :
      (n : ℤ) ^ ((r : ℕ) - 1) - ∑ i ∈ I, (jNeg i : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1) ≤ c.cycleSum := by
    rw [hsum_eq, hsum_erase, Finset.sum_neg_distrib] at *; linarith
  set K : ℕ := (r : ℕ) - 1
  by_cases hI_empty : I = ∅
  · rw [hI_empty, Finset.sum_empty, sub_zero] at hcycle_lb
    exact lt_of_lt_of_le (by positivity) hcycle_lb
  · set t := I.card
    have htK : t ≤ K := by
      have hsub : I.image Fin.val ⊆ Finset.Ico 1 (r : ℕ) := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hm := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr ⟨hm.1, hm.2.1⟩
      simpa [t, K, Finset.card_image_of_injective I Fin.val_injective] using
        Finset.card_le_card hsub
    have hKn : K ≤ n := by omega
    let J := I.image jNeg; have hJcard : J.card = t := Finset.card_image_of_injOn hjNeg_inj
    let rowEmb := I.orderEmbOfFin rfl; let colEmb := J.orderEmbOfFin hJcard
    let fT : Fin t → Fin t := fun k ↦ (J.orderIsoOfFin hJcard).symm ⟨jNeg (rowEmb k),
      Finset.mem_image_of_mem jNeg (Finset.orderEmbOfFin_mem I rfl k)⟩
    have hfT_inj : Function.Injective fT := fun a b hab ↦ rowEmb.injective (hjNeg_inj
      (Finset.orderEmbOfFin_mem I rfl a) (Finset.orderEmbOfFin_mem I rfl b)
      (congrArg Subtype.val ((J.orderIsoOfFin hJcard).symm.injective hab)))
    let permT := Equiv.ofBijective fT (Finite.injective_iff_bijective.mp hfT_inj)
    have hpermT : ∀ k : Fin t, colEmb (permT k) = jNeg (rowEmb k) := fun k ↦
      congrArg Subtype.val ((J.orderIsoOfFin hJcard).apply_symm_apply _)
    let rowIdx : Fin t → ℕ := fun k ↦ (rowEmb k : ℕ) - 1
    let colIdx : Fin t → ℕ := fun k ↦ (colEmb k : ℕ)
    have hrow_mem : ∀ k : Fin t, rowEmb k ∈ I := fun k ↦ Finset.orderEmbOfFin_mem I rfl k
    have hrowIdx_mono : StrictMono rowIdx := fun a b hab ↦ by
      have h1 := rowEmb.strictMono hab; have h2 := (Finset.mem_filter.mp (hrow_mem a)).2.1
      dsimp [rowIdx]; omega
    have hcolIdx_mono : StrictMono colIdx := fun _ _ hab ↦ colEmb.strictMono hab
    have hrowIdx_le : ∀ k : Fin t, rowIdx k ≤ K - t + k.1 := fun k ↦ by
      have := strictMono_fin_le_sub (B := K - 1) hrowIdx_mono (fun m ↦ by
        have hm := (Finset.mem_filter.mp (hrow_mem m)).2.2.1
        have hm1 := (Finset.mem_filter.mp (hrow_mem m)).2.1
        dsimp [rowIdx, K]; omega) k
      have hk := k.2; omega
    have hcolIdx_le : ∀ k : Fin t, colIdx k ≤ n - t + k.1 := fun k ↦ by
      have := strictMono_fin_le_sub (B := n - 1) hcolIdx_mono
        (fun m ↦ by have hm := (colEmb m).2; dsimp [colIdx]; omega) k
      have hk := k.2; omega
    let fPow : Fin t → ℤ := fun k ↦ (n : ℤ) ^ rowIdx k
    let gCol : Fin t → ℤ := fun k ↦ (colIdx k : ℤ)
    have hmv : Monovary fPow gCol := Monotone.monovary
      (fun _ _ hab ↦ pow_le_pow_right₀ (by omega) (hrowIdx_mono.monotone hab))
      (fun _ _ hab ↦ Int.ofNat_le.mpr (hcolIdx_mono.monotone hab))
    let shift : Fin t ↪ ℕ :=
      ⟨fun k ↦ K - t + k.1, fun _ _ hab ↦ Fin.ext (by dsimp only at hab; omega)⟩
    have hshift_apply : ∀ k : Fin t, shift k = K - t + k.1 := fun _ ↦ rfl
    have hshift_sub : (Finset.univ.map shift) ⊆ Finset.range K := fun _ hm ↦ by
      rcases Finset.mem_map.mp hm with ⟨k, _, rfl⟩
      have hk := k.2; rw [Finset.mem_range, hshift_apply]; omega
    have hrearr : ∑ i ∈ I, (jNeg i : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1) ≤
        ∑ k : Fin t, fPow k * gCol k := by
      calc ∑ i ∈ I, (jNeg i : ℤ) * (n : ℤ) ^ ((i : ℕ) - 1)
          = ∑ k : Fin t, fPow k * gCol (permT k) := by
            conv_lhs => rw [← Finset.image_orderEmbOfFin_univ I rfl]
            rw [Finset.sum_image (fun _ _ _ _ h ↦ rowEmb.injective h)]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← hpermT k, mul_comm]
        _ ≤ ∑ k : Fin t, fPow k * gCol k := hmv.sum_mul_comp_perm_le_sum_mul
    have hworst : ∑ k : Fin t, fPow k * gCol k ≤
        ∑ m ∈ Finset.range K, ((n : ℤ) - (K : ℤ) + (m : ℤ)) * (n : ℤ) ^ m := by
      calc ∑ k : Fin t, fPow k * gCol k
          ≤ ∑ k : Fin t, ((n : ℤ) - (K : ℤ) + (shift k : ℤ)) * (n : ℤ) ^ (shift k) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [mul_comm]; refine mul_le_mul
                (by have := hcolIdx_le k; rw [hshift_apply]; dsimp [gCol]; omega)
                (pow_le_pow_right₀ (by omega) ((hrowIdx_le k).trans_eq (hshift_apply k).symm))
                (by dsimp [fPow]; positivity) (by rw [hshift_apply]; omega)
        _ = ∑ m ∈ Finset.univ.map shift, ((n : ℤ) - (K : ℤ) + (m : ℤ)) * (n : ℤ) ^ m := by
            rw [Finset.sum_map]
        _ ≤ ∑ m ∈ Finset.range K, ((n : ℤ) - (K : ℤ) + (m : ℤ)) * (n : ℤ) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hshift_sub fun m _ _ ↦ by
              have hc : 0 ≤ (n : ℤ) - (K : ℤ) + (m : ℤ) := by omega
              positivity
    linarith [worst_case_sum_lt_pow n K]

/-- Every negative Birkhoff cycle has strictly negative cycle sum. -/
theorem cycleSum_neg_of_isNegative {n : ℕ} (c : BirkhoffCycle n) (hc : c.IsNegative) :
    c.cycleSum < 0 := by
  have h := cycleSum_pos_of_isPositive c.neg ((c.neg_isPositive_iff).mpr hc)
  rw [c.cycleSum_neg] at h; omega

/-- Every Birkhoff cycle has nonzero cycle sum. -/
theorem cycleSum_ne_zero {n : ℕ} (c : BirkhoffCycle n) : c.cycleSum ≠ 0 := by
  rcases c.isPositive_or_isNegative with hp | hn
  · exact (cycleSum_pos_of_isPositive c hp).ne'
  · exact (cycleSum_neg_of_isNegative c hn).ne

/-- Core cycle form of the non-orthogonality theorem: for any cycle `σ⁻¹ * τ`, the inner
product of `glynnMatrix n` with `τ.permMatrix ℝ - σ.permMatrix ℝ` is nonzero. -/
theorem matrixDot_glynnMatrix_ne_zero_of_isCycle {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : (σ⁻¹ * τ).IsCycle) :
    matrixDot (glynnMatrix n) (τ.permMatrix ℝ - σ.permMatrix ℝ) ≠ 0 := by
  let c : BirkhoffCycle n := BirkhoffCycle.ofPerms h
  have hmat : τ.permMatrix ℝ - σ.permMatrix ℝ = c.mat.map Int.cast := by
    ext i j; simp [c, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [hmat, c.matrixDot_glynnMatrix_eq_cycleSum]
  exact Int.cast_ne_zero.mpr (cycleSum_ne_zero c)

end CycleSumSign

end Papers.arxiv_1509_07597
