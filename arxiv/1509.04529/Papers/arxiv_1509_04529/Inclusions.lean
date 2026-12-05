module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hıfsı Altınok and Damla Yağdıran, "Lacunary statistical convergence of order β in difference
sequences of fuzzy numbers", arXiv:1509.04529 (v1), https://arxiv.org/abs/1509.04529. Original
paper copyright (c) 2015 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1509_04529.Definitions

/-!
# Order-Hierarchy and Strong-to-Statistical Strict Inclusions for Fuzzy Difference Sequences

This module formalizes Theorems 2.5, 2.7, and 2.12 from Section 2 of Hıfsı Altınok and Damla
Yağdıran, *Lacunary statistical convergence of order $\beta$ in difference sequences of fuzzy
numbers* (`arXiv:1509.04529v1`, dated `2015-09-15`) at full generality across arbitrary lacunary
index sequences $\theta$ and difference orders $m \in \mathbb{N}$:

1. **Theorem 2.5** (`IsLacunaryStatDiffConvergentTo.mono_order`,
   `lacunaryStatDiffSpace_subset_of_le`, `lacunaryStatDiffSpace_ssubset`): for `0 < β < γ ≤ 1`,
   $S_\theta^\beta(F, \Delta^m) \subset S_\theta^\gamma(F, \Delta^m)$ and the inclusion is strict.
2. **Theorem 2.7** (`IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`,
   `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace`,
   `strongLacunaryDiffSpace_ssubset_lacunaryStatDiffSpace`): for `0 < β ≤ γ ≤ 1` and `0 < p`,
   $N_\theta^\beta(p, F, \Delta^m) \subset S_\theta^\gamma(F, \Delta^m)$ and the inclusion is
   strict (both when `β < γ` and when `β = γ`).
3. **Theorem 2.12** (`IsStrongLacunaryDiffSummableTo.mono_order`,
   `strongLacunaryDiffSpace_subset_of_le`, `strongLacunaryDiffSpace_ssubset`): for `0 < β < γ ≤ 1`
   and `0 < p`, $N_\theta^\beta(p, F, \Delta^m) \subset N_\theta^\gamma(p, F, \Delta^m)$ and the
   inclusion is strict.

## Main declarations

* `IsLacunaryStatDiffConvergentTo.mono_order`, `lacunaryStatDiffSpace_subset_of_le`,
  `lacunaryStatDiffSpace_ssubset`: `Theorem 2.5`.
* `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`,
  `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace`,
  `strongLacunaryDiffSpace_ssubset_lacunaryStatDiffSpace`: `Theorem 2.7`.
* `IsStrongLacunaryDiffSummableTo.mono_order`, `strongLacunaryDiffSpace_subset_of_le`,
  `strongLacunaryDiffSpace_ssubset`: `Theorem 2.12`.

## Source correspondence

All anchors refer to `hfs-dam-tez1.tex` (`arXiv:1509.04529v1`) inside
`namespace Papers.arxiv_1509_04529`:
* `Theorem 2.5`: `IsLacunaryStatDiffConvergentTo.mono_order`,
  `lacunaryStatDiffSpace_subset_of_le`, `lacunaryStatDiffSpace_ssubset`.
* `Theorem 2.7`: `IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo`,
  `strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace`,
  `strongLacunaryDiffSpace_ssubset_lacunaryStatDiffSpace`.
* `Theorem 2.12`: `IsStrongLacunaryDiffSummableTo.mono_order`,
  `strongLacunaryDiffSpace_subset_of_le`, `strongLacunaryDiffSpace_ssubset`.
-/

@[expose] public section

namespace Papers.arxiv_1509_04529

open PaperLib
open _root_.Filter PaperLib.Filter FuzzyNumber
open scoped Topology

/-! ### Iterated anti-differences and crisp lifting -/

private def antiDiff : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, y => y
  | m + 1, y => antiDiff m (fun k ↦ - ∑ i ∈ Finset.range k, y i)

private lemma seqDiff_neg_sum_range (y : ℕ → ℝ) (k : ℕ) :
    Function.seqDiff (fun j ↦ - ∑ i ∈ Finset.range j, y i) k = y k := by
  simp only [Function.seqDiff_apply, Finset.sum_range_succ]
  ring

private lemma iterSeqDiff_antiDiff (m : ℕ) (y : ℕ → ℝ) :
    Function.iterSeqDiff m (antiDiff m y) = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterSeqDiff_succ, antiDiff, ih]
    ext k
    exact seqDiff_neg_sum_range y k

private lemma iterSeqDiff_crisp (m : ℕ) (z : ℕ → ℝ) (k : ℕ) :
    Function.iterSeqDiff m (fun j ↦ crisp (z j)) k = crisp (Function.iterSeqDiff m z k) := by
  induction m generalizing z k with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterSeqDiff_succ, Function.seqDiff_apply, ih, ← crisp_sub]

private noncomputable def liftRealDiffSeq (m : ℕ) (y : ℕ → ℝ) : ℕ → FuzzyNumber :=
  fun k ↦ crisp (antiDiff m y k)

private lemma iterSeqDiff_liftRealDiffSeq (m : ℕ) (y : ℕ → ℝ) :
    Function.iterSeqDiff m (liftRealDiffSeq m y) = fun k ↦ crisp (y k) := by
  funext k
  exact (iterSeqDiff_crisp m (antiDiff m y) k).trans (by rw [iterSeqDiff_antiDiff])

private lemma isLacunaryStatDiffConvergentTo_liftRealDiffSeq_crisp {θ : LacunaryIndexSeq}
    {β : ℝ} {m : ℕ} {y : ℕ → ℝ} {a : ℝ} :
    IsLacunaryStatDiffConvergentTo θ β m (liftRealDiffSeq m y) (crisp a) ↔
      Filter.IsLacunaryStatConvergentTo θ β y a := by
  rw [isLacunaryStatDiffConvergentTo_iff, Filter.isLacunaryStatConvergentTo_iff,
    Filter.isLacunaryStatConvergentTo_iff]
  simp only [iterSeqDiff_liftRealDiffSeq, dist_crisp, Real.dist_eq]

private lemma isStrongLacunaryDiffSummableTo_liftRealDiffSeq_crisp {θ : LacunaryIndexSeq}
    {p β : ℝ} {m : ℕ} {y : ℕ → ℝ} {a : ℝ} :
    IsStrongLacunaryDiffSummableTo θ p β m (liftRealDiffSeq m y) (crisp a) ↔
      Filter.IsStrongLacunarySummableTo θ p β y a := by
  rw [isStrongLacunaryDiffSummableTo_iff, Filter.isStrongLacunarySummableTo_iff,
    Filter.isStrongLacunarySummableTo_iff]
  simp only [iterSeqDiff_liftRealDiffSeq, dist_crisp, Real.dist_eq]

/-! ### Theorem 2.5: $S_\theta^\beta(F, \Delta^m) \subset S_\theta^\gamma(F, \Delta^m)$ -/

/-- Theorem 2.5 (limit-preserving form): for `0 < β ≤ γ`, `S_θ^β(F, Δ^m)`-convergence to `X₀`
implies `S_θ^γ(F, Δ^m)`-convergence to `X₀`. -/
theorem IsLacunaryStatDiffConvergentTo.mono_order {θ : LacunaryIndexSeq} {β γ : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ : 0 < β) (hβγ : β ≤ γ)
    (hX : IsLacunaryStatDiffConvergentTo θ β m X X₀) :
    IsLacunaryStatDiffConvergentTo θ γ m X X₀ :=
  Filter.IsLacunaryStatConvergentTo.mono_order hβ hβγ hX

/-- Theorem 2.5 (non-strict inclusion): for `0 < β ≤ γ`,
`S_θ^β(F, Δ^m) ⊆ S_θ^γ(F, Δ^m)`. -/
theorem lacunaryStatDiffSpace_subset_of_le (θ : LacunaryIndexSeq) {β γ : ℝ} (hβ : 0 < β)
    (hβγ : β ≤ γ) (m : ℕ) :
    lacunaryStatDiffSpace θ β m ⊆ lacunaryStatDiffSpace θ γ m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.mono_order hβ hβγ⟩

/-- Theorem 2.5 (strict inclusion): for `0 < β < γ ≤ 1`,
`S_θ^β(F, Δ^m) ⊂ S_θ^γ(F, Δ^m)`. -/
theorem lacunaryStatDiffSpace_ssubset (θ : LacunaryIndexSeq) {β γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hγ : γ ≤ 1) (m : ℕ) :
    lacunaryStatDiffSpace θ β m ⊂ lacunaryStatDiffSpace θ γ m := by
  refine ⟨lacunaryStatDiffSpace_subset_of_le θ hβ hβγ.le m, fun hsub ↦ ?_⟩
  obtain ⟨y, hy_γ, hy_not_β⟩ :=
    Filter.exists_isLacunaryStatConvergentTo_not_order (a := (0 : ℝ)) (b := (1 : ℝ))
      zero_ne_one θ hβ hβγ hγ
  have hmem_γ : liftRealDiffSeq m y ∈ lacunaryStatDiffSpace θ γ m :=
    ⟨crisp 0, isLacunaryStatDiffConvergentTo_liftRealDiffSeq_crisp.mpr hy_γ⟩
  obtain ⟨X₀, hX₀_β⟩ := hsub hmem_γ
  have hX₀_γ : IsLacunaryStatDiffConvergentTo θ γ m (liftRealDiffSeq m y) X₀ :=
    hX₀_β.mono_order hβ hβγ.le
  have hX₀_eq : X₀ = crisp 0 :=
    hX₀_γ.unique (hβ.trans hβγ) hγ
      (isLacunaryStatDiffConvergentTo_liftRealDiffSeq_crisp.mpr hy_γ)
  rw [hX₀_eq] at hX₀_β
  exact hy_not_β 0 (isLacunaryStatDiffConvergentTo_liftRealDiffSeq_crisp.mp hX₀_β)

/-! ### Theorem 2.7: $N_\theta^\beta(p, F, \Delta^m) \subset S_\theta^\gamma(F, \Delta^m)$ -/

/-- Theorem 2.7 (limit-preserving form): for `0 < β ≤ γ` and `0 < p`,
`N_θ^β(p, F, Δ^m)`-summability to `X₀` implies `S_θ^γ(F, Δ^m)`-convergence to `X₀`. -/
theorem IsStrongLacunaryDiffSummableTo.isLacunaryStatDiffConvergentTo {θ : LacunaryIndexSeq}
    {p β γ : ℝ} {m : ℕ} {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ : 0 < β) (hβγ : β ≤ γ)
    (hp : 0 < p) (hX : IsStrongLacunaryDiffSummableTo θ p β m X X₀) :
    IsLacunaryStatDiffConvergentTo θ γ m X X₀ :=
  Filter.IsStrongLacunarySummableTo.isLacunaryStatConvergentTo hβ hβγ hp hX

/-- Theorem 2.7 (non-strict inclusion): for `0 < β ≤ γ` and `0 < p`,
`N_θ^β(p, F, Δ^m) ⊆ S_θ^γ(F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace (θ : LacunaryIndexSeq) {p β γ : ℝ}
    (hβ : 0 < β) (hβγ : β ≤ γ) (hp : 0 < p) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m ⊆ lacunaryStatDiffSpace θ γ m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.isLacunaryStatDiffConvergentTo hβ hβγ hp⟩

/-- Theorem 2.7 (strict inclusion): for `0 < β ≤ γ ≤ 1` and `0 < p`,
`N_θ^β(p, F, Δ^m) ⊂ S_θ^γ(F, Δ^m)` (covering both `β < γ` and `β = γ`). -/
theorem strongLacunaryDiffSpace_ssubset_lacunaryStatDiffSpace (θ : LacunaryIndexSeq) {p β γ : ℝ}
    (hβ : 0 < β) (hβγ : β ≤ γ) (hγ : γ ≤ 1) (hp : 0 < p) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m ⊂ lacunaryStatDiffSpace θ γ m := by
  refine ⟨strongLacunaryDiffSpace_subset_lacunaryStatDiffSpace θ hβ hβγ hp m, fun hsub ↦ ?_⟩
  have hunb : ∀ R : ℝ, ∃ y : ℝ, R ≤ dist y (0 : ℝ) := fun R ↦
    ⟨max R 0, by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right R 0)]
      exact le_max_left R 0⟩
  obtain ⟨y, hy_γ, hy_not_β⟩ :=
    Filter.exists_isLacunaryStatConvergentTo_not_isStrongLacunarySummableTo_of_unbounded
      hunb θ hβ hβγ hγ hp
  have hmem_γ : liftRealDiffSeq m y ∈ lacunaryStatDiffSpace θ γ m :=
    ⟨crisp 0, isLacunaryStatDiffConvergentTo_liftRealDiffSeq_crisp.mpr hy_γ⟩
  obtain ⟨X₀, hX₀_β⟩ := hsub hmem_γ
  have hX₀_γ : IsLacunaryStatDiffConvergentTo θ γ m (liftRealDiffSeq m y) X₀ :=
    hX₀_β.isLacunaryStatDiffConvergentTo hβ hβγ hp
  have hX₀_eq : X₀ = crisp 0 :=
    hX₀_γ.unique (hβ.trans_le hβγ) hγ
      (isLacunaryStatDiffConvergentTo_liftRealDiffSeq_crisp.mpr hy_γ)
  rw [hX₀_eq] at hX₀_β
  exact hy_not_β 0 (isStrongLacunaryDiffSummableTo_liftRealDiffSeq_crisp.mp hX₀_β)

/-! ### Theorem 2.12: $N_\theta^\beta(p, F, \Delta^m) \subset N_\theta^\gamma(p, F, \Delta^m)$ -/

/-- Theorem 2.12 (limit-preserving form): for `0 < β ≤ γ`, `N_θ^β(p, F, Δ^m)`-summability to
`X₀` implies `N_θ^γ(p, F, Δ^m)`-summability to `X₀`. -/
theorem IsStrongLacunaryDiffSummableTo.mono_order {θ : LacunaryIndexSeq} {p β γ : ℝ} {m : ℕ}
    {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber} (hβ : 0 < β) (hβγ : β ≤ γ)
    (hX : IsStrongLacunaryDiffSummableTo θ p β m X X₀) :
    IsStrongLacunaryDiffSummableTo θ p γ m X X₀ :=
  Filter.IsStrongLacunarySummableTo.mono_order hβ hβγ hX

/-- Theorem 2.12 (non-strict inclusion): for `0 < β ≤ γ`,
`N_θ^β(p, F, Δ^m) ⊆ N_θ^γ(p, F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_subset_of_le (θ : LacunaryIndexSeq) (p : ℝ) {β γ : ℝ}
    (hβ : 0 < β) (hβγ : β ≤ γ) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m ⊆ strongLacunaryDiffSpace θ p γ m :=
  fun _ ⟨X₀, hX⟩ ↦ ⟨X₀, hX.mono_order hβ hβγ⟩

/-- Theorem 2.12 (strict inclusion): for `0 < β < γ ≤ 1` and `0 < p`,
`N_θ^β(p, F, Δ^m) ⊂ N_θ^γ(p, F, Δ^m)`. -/
theorem strongLacunaryDiffSpace_ssubset (θ : LacunaryIndexSeq) {p β γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hγ : γ ≤ 1) (hp : 0 < p) (m : ℕ) :
    strongLacunaryDiffSpace θ p β m ⊂ strongLacunaryDiffSpace θ p γ m := by
  refine ⟨strongLacunaryDiffSpace_subset_of_le θ p hβ hβγ.le m, fun hsub ↦ ?_⟩
  obtain ⟨y, hy_γ, hy_not_β⟩ :=
    Filter.exists_isStrongLacunarySummableTo_not_order (a := (0 : ℝ)) (b := (1 : ℝ))
      zero_ne_one θ hβ hβγ hγ hp
  have hmem_γ : liftRealDiffSeq m y ∈ strongLacunaryDiffSpace θ p γ m :=
    ⟨crisp 0, isStrongLacunaryDiffSummableTo_liftRealDiffSeq_crisp.mpr hy_γ⟩
  obtain ⟨X₀, hX₀_β⟩ := hsub hmem_γ
  have hX₀_stat : IsLacunaryStatDiffConvergentTo θ γ m (liftRealDiffSeq m y) X₀ :=
    hX₀_β.isLacunaryStatDiffConvergentTo hβ hβγ.le hp
  have hX₀_eq : X₀ = crisp 0 :=
    hX₀_stat.unique (hβ.trans hβγ) hγ
      ((isStrongLacunaryDiffSummableTo_liftRealDiffSeq_crisp.mpr
        hy_γ).isLacunaryStatDiffConvergentTo (hβ.trans hβγ) le_rfl hp)
  rw [hX₀_eq] at hX₀_β
  exact hy_not_β 0 (isStrongLacunaryDiffSummableTo_liftRealDiffSeq_crisp.mp hX₀_β)

end Papers.arxiv_1509_04529
