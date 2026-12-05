module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shubhodip Mondal,
"Surjectivity of maps induced on matrices by polynomials and entire functions",
arXiv:1503.04209 (v2), https://arxiv.org/abs/1503.04209. Original paper copyright (c) 2015
Shubhodip Mondal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.EntireCalculus
public import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Maps Induced on Complex Matrices by Entire Functions

Formalization of the entire-function part of Shubhodip Mondal, *Surjectivity of maps induced on
matrices by polynomials and entire functions* (`arXiv:1503.04209v2`, `main.tex` lines 183–210),
proved unconditionally under standard Lean axioms.

Given an entire function $f : \mathbb{C} \to \mathbb{C}$, power-series evaluation
`Matrix.entireEval f` defines a map $M_n(\mathbb{C}) \to M_n(\mathbb{C})$. Writing
`Papers.arxiv_1503_04209.entireEigenvalueTarget n f` for the set $D_n(f)$ of $n \times n$ complex
matrices whose eigenvalues all lie in $f(\mathbb{C})$, the image of `Matrix.entireEval f` is
always contained in $D_n(f)$, and for $n \ge 2$ it fails to equal $D_n(f)$ if and only if
$f(\mathbb{C})$ contains a critical (totally ramified) value $t$ satisfying
$f^{-1}(\{t\}) \subseteq \{z \mid f'(z) = 0\}$.

This module establishes the conjugation and flattened block-diagonal bridges for
`Matrix.entireEval`, the entire-function extensions of Lemmas 1–5, the necessary and sufficient
criterion for $\mathrm{Im}(M_n(f)) = D_n(f)$ (`n ≥ 2`), the Picard dichotomy for $D_n(f)$, and the
three applications to the matrix exponential, matrix sine and cosine, and Pólya–Szegö's Picard
theorem for matrices, together with concrete `Fin 3` witnesses.

## Main declarations

* **Target set and similarity/block bridges**:
  `Papers.arxiv_1503_04209.entireEigenvalueTarget`,
  `Papers.arxiv_1503_04209.entireEigenvalueTarget_def`,
  `Papers.arxiv_1503_04209.mem_entireEigenvalueTarget`,
  `Papers.arxiv_1503_04209.IsSimilar.mem_entireEigenvalueTarget_iff`,
  `Papers.arxiv_1503_04209.IsSimilar.entireEval`,
  `Papers.arxiv_1503_04209.IsSimilar.mem_range_entireEval_iff`,
  `Papers.arxiv_1503_04209.entireEval_sigmaBlockDiag`,
  `Papers.arxiv_1503_04209.range_entireEval_subset_entireEigenvalueTarget`.
* **Entire-function Jordan block lemmas**:
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_isUpperTriangular`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_apply_of_gt`,
  `Papers.arxiv_1503_04209.hasSum_entireEval_upperJordanBlock_apply_le`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_apply_le`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_diag`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_superdiag`,
  `Papers.arxiv_1503_04209.two_le_jordanBlocks_entireEval_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.isSimilar_entireEval_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.exists_upperJordanBlock_isSimilar_entireEval`,
  `Papers.arxiv_1503_04209.mem_range_entireEval_of_eigenvalues_not_isTotallyRamifiedValue`,
  `Papers.arxiv_1503_04209.upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue`.
* **Image versus eigenvalue-target criterion**:
  `Papers.arxiv_1503_04209.range_entireEval_ne_entireEigenvalueTarget_iff`,
  `Papers.arxiv_1503_04209.range_entireEval_eq_entireEigenvalueTarget_iff`.
* **Picard dichotomy for $D_n(f)$**:
  `Papers.arxiv_1503_04209.exists_nonzero_entire_not_target_dichotomy`,
  `Papers.arxiv_1503_04209.entireEigenvalueTarget_eq_univ_or_exists_compl_eigenvalue`.
* **Matrix exponential, sine, cosine, and Picard's theorem for matrices**:
  `Papers.arxiv_1503_04209.entireEigenvalueTarget_exp`,
  `Papers.arxiv_1503_04209.range_entireEval_exp_eq_isUnit`,
  `Papers.arxiv_1503_04209.range_exp_eq_isUnit`,
  `Papers.arxiv_1503_04209.exists_exp_eq_generalLinearGroup`,
  `Papers.arxiv_1503_04209.upperJordanBlock_one_notMem_range_entireEval_sin`,
  `Papers.arxiv_1503_04209.upperJordanBlock_neg_one_notMem_range_entireEval_sin`,
  `Papers.arxiv_1503_04209.upperJordanBlock_one_notMem_range_entireEval_cos`,
  `Papers.arxiv_1503_04209.upperJordanBlock_neg_one_notMem_range_entireEval_cos`,
  `Papers.arxiv_1503_04209.surjective_sin_and_not_surjective_entireEval_sin`,
  `Papers.arxiv_1503_04209.surjective_cos_and_not_surjective_entireEval_cos`,
  `Papers.arxiv_1503_04209.infinite_totallyRamifiedValues_const_entire`,
  `Papers.arxiv_1503_04209.picard_theorem_for_matrices`,
  `Papers.arxiv_1503_04209.picard_matrix_sin_fin_three_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1503.04209v2`), lines 183–210:
* Lines 185–190 (power-series evaluation $M_n(f)$, critical values, $D_n(f)$, conjugation and
  block-diagonal compatibility, and entire extensions of Lemmas 1–5):
  `Papers.arxiv_1503_04209.entireEigenvalueTarget`,
  `Papers.arxiv_1503_04209.IsSimilar.mem_entireEigenvalueTarget_iff`,
  `Papers.arxiv_1503_04209.IsSimilar.entireEval`,
  `Papers.arxiv_1503_04209.IsSimilar.mem_range_entireEval_iff`,
  `Papers.arxiv_1503_04209.entireEval_sigmaBlockDiag`,
  `Papers.arxiv_1503_04209.range_entireEval_subset_entireEigenvalueTarget`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_apply_of_gt`,
  `Papers.arxiv_1503_04209.hasSum_entireEval_upperJordanBlock_apply_le`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_apply_le`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_diag`,
  `Papers.arxiv_1503_04209.entireEval_upperJordanBlock_superdiag`,
  `Papers.arxiv_1503_04209.two_le_jordanBlocks_entireEval_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.isSimilar_entireEval_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.exists_upperJordanBlock_isSimilar_entireEval`,
  `Papers.arxiv_1503_04209.mem_range_entireEval_of_eigenvalues_not_isTotallyRamifiedValue`,
  `Papers.arxiv_1503_04209.upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue`.
* Lines 191–193 (Theorem 2):
  `Papers.arxiv_1503_04209.range_entireEval_ne_entireEigenvalueTarget_iff`,
  `Papers.arxiv_1503_04209.range_entireEval_eq_entireEigenvalueTarget_iff`.
* Line 196 (Note following Theorem 2):
  `Papers.arxiv_1503_04209.exists_nonzero_entire_not_target_dichotomy`,
  `Papers.arxiv_1503_04209.entireEigenvalueTarget_eq_univ_or_exists_compl_eigenvalue`.
* Lines 203–204 (Example 1, surjectivity of $\exp : M_n(\mathbb{C}) \to \mathrm{GL}_n(\mathbb{C})$):
  `Papers.arxiv_1503_04209.entireEigenvalueTarget_exp`,
  `Papers.arxiv_1503_04209.range_entireEval_exp_eq_isUnit`,
  `Papers.arxiv_1503_04209.range_exp_eq_isUnit`,
  `Papers.arxiv_1503_04209.exists_exp_eq_generalLinearGroup`.
* Line 206 (Example 2, non-surjectivity of matrix $\sin$ and $\cos$ for $n \ge 2$):
  `Papers.arxiv_1503_04209.upperJordanBlock_one_notMem_range_entireEval_sin`,
  `Papers.arxiv_1503_04209.upperJordanBlock_neg_one_notMem_range_entireEval_sin`,
  `Papers.arxiv_1503_04209.upperJordanBlock_one_notMem_range_entireEval_cos`,
  `Papers.arxiv_1503_04209.upperJordanBlock_neg_one_notMem_range_entireEval_cos`,
  `Papers.arxiv_1503_04209.surjective_sin_and_not_surjective_entireEval_sin`,
  `Papers.arxiv_1503_04209.surjective_cos_and_not_surjective_entireEval_cos`.
* Lines 207–209 (Example 3, Picard's theorem for matrices):
  `Papers.arxiv_1503_04209.infinite_totallyRamifiedValues_const_entire`,
  `Papers.arxiv_1503_04209.picard_theorem_for_matrices`,
  `Papers.arxiv_1503_04209.picard_matrix_sin_fin_three_witness`.
-/

public section

namespace Papers.arxiv_1503_04209

open Matrix

/-! ### 1. Eigenvalue Target Set and Conjugation / Block-Diagonal Bridges -/

/-- The eigenvalue target set `D_n(f)` of `n × n` complex matrices whose eigenvalues on `Fin n → ℂ`
all belong to `Set.range f`. -/
def entireEigenvalueTarget (n : ℕ) (f : ℂ → ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∀ lam : ℂ, Module.End.HasEigenvalue A.mulVecLin lam → lam ∈ Set.range f}

/-- Definitional expansion of `entireEigenvalueTarget`. -/
theorem entireEigenvalueTarget_def (n : ℕ) (f : ℂ → ℂ) :
    entireEigenvalueTarget n f =
      {A | ∀ lam : ℂ, Module.End.HasEigenvalue A.mulVecLin lam → lam ∈ Set.range f} := by
  unfold entireEigenvalueTarget
  rfl

@[simp, grind =]
theorem mem_entireEigenvalueTarget {n : ℕ} {f : ℂ → ℂ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ entireEigenvalueTarget n f ↔
      ∀ lam : ℂ, Module.End.HasEigenvalue A.mulVecLin lam → lam ∈ Set.range f := by
  unfold entireEigenvalueTarget
  rfl

/-- `entireEigenvalueTarget n f` is invariant under matrix similarity. -/
theorem IsSimilar.mem_entireEigenvalueTarget_iff {n : ℕ} {f : ℂ → ℂ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : Matrix.IsSimilar A B) :
    A ∈ entireEigenvalueTarget n f ↔ B ∈ entireEigenvalueTarget n f := by
  simp only [mem_entireEigenvalueTarget]
  exact forall_congr' fun lam ↦ imp_congr_left (h.hasEigenvalue_iff lam)

section SimilarityAndBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Power-series evaluation of an entire function preserves matrix similarity. -/
theorem IsSimilar.entireEval {f : ℂ → ℂ} {A B : Matrix ι ι ℂ} (h : Matrix.IsSimilar A B)
    (hf : Differentiable ℂ f) :
    Matrix.IsSimilar (Matrix.entireEval f A) (Matrix.entireEval f B) := by
  obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
  exact Matrix.isSimilar_iff.mpr ⟨P, (Matrix.entireEval_units_conj hf P A).symm⟩

/-- Similar matrices simultaneously lie in or outside the image of `Matrix.entireEval f` for any
entire function `f : ℂ → ℂ`. -/
theorem IsSimilar.mem_range_entireEval_iff {f : ℂ → ℂ} {A B : Matrix ι ι ℂ}
    (h : Matrix.IsSimilar A B) (hf : Differentiable ℂ f) :
    A ∈ Set.range (Matrix.entireEval f) ↔ B ∈ Set.range (Matrix.entireEval f) := by
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
    exact ⟨P.val * X * P.inv, Matrix.entireEval_units_conj hf P X⟩
  · rintro ⟨Y, rfl⟩
    obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h.symm
    exact ⟨P.val * Y * P.inv, Matrix.entireEval_units_conj hf P Y⟩

end SimilarityAndBlocks

/-- `Matrix.entireEval` distributes blockwise across flattened block-diagonal matrices
`Matrix.sigmaBlockDiag` for every entire function `f : ℂ → ℂ`. -/
theorem entireEval_sigmaBlockDiag {p n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (X : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    entireEval f (sigmaBlockDiag r hsum X) =
      sigmaBlockDiag r hsum (fun i ↦ entireEval f (X i)) := by
  rw [sigmaBlockDiag_def, entireEval_reindex hf, entireEval_blockDiagonal' hf,
    ← sigmaBlockDiag_def]

/-- For every entire function `f : ℂ → ℂ` and dimension `n : ℕ`, the image of `Matrix.entireEval f`
is contained in `entireEigenvalueTarget n f`. -/
theorem range_entireEval_subset_entireEigenvalueTarget {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    Set.range (entireEval f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) ⊆
      entireEigenvalueTarget n f := by
  rintro _ ⟨A, rfl⟩
  rw [mem_entireEigenvalueTarget]
  intro μ hμ
  obtain ⟨lam, _, rfl⟩ := (hasEigenvalue_entireEval_iff hf A μ).mp hμ
  exact ⟨lam, rfl⟩

/-! ### 2. Entire Extensions of the Jordan-Block Lemmas -/

/-- Evaluating an entire function at an upper Jordan block produces an upper-triangular matrix. -/
theorem entireEval_upperJordanBlock_isUpperTriangular {r : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) :
    (entireEval f (upperJordanBlock r lam)).IsUpperTriangular :=
  (upperJordanBlock_isUpperTriangular r lam).entireEval hf

/-- Entries strictly below the main diagonal of `Matrix.entireEval f (upperJordanBlock r lam)`
vanish for every entire function `f : ℂ → ℂ`. -/
theorem entireEval_upperJordanBlock_apply_of_gt {r : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (lam : ℂ) {i j : Fin r} (hij : (j : ℕ) < (i : ℕ)) :
    entireEval f (upperJordanBlock r lam) i j = 0 := by
  rw [upperJordanBlock_eq_algebraMap_add]
  exact entireEval_add_superdiagonalShift_apply_of_gt hf lam hij

/-- On and above the main diagonal (`i ≤ j`), the binomial Maclaurin series
`∑ Complex.entireCoeff f m * (m.choose (j - i)) * lam ^ (m - (j - i))` converges to the `(i, j)`
entry of `Matrix.entireEval f (upperJordanBlock r lam)`. -/
theorem hasSum_entireEval_upperJordanBlock_apply_le {r : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (lam : ℂ) {i j : Fin r} (hij : (i : ℕ) ≤ (j : ℕ)) :
    HasSum
      (fun m : ℕ ↦
        Complex.entireCoeff f m * (m.choose ((j : ℕ) - i) : ℂ) * lam ^ (m - ((j : ℕ) - i)))
      (entireEval f (upperJordanBlock r lam) i j) := by
  rw [upperJordanBlock_eq_algebraMap_add]
  exact hasSum_entireEval_add_superdiagonalShift_apply_le hf lam hij

/-- On and above the main diagonal (`i ≤ j`), the `(i, j)` entry of
`Matrix.entireEval f (upperJordanBlock r lam)` equals `iteratedDeriv (j - i) f lam / (j - i)!`. -/
theorem entireEval_upperJordanBlock_apply_le {r : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (lam : ℂ) {i j : Fin r} (hij : (i : ℕ) ≤ (j : ℕ)) :
    entireEval f (upperJordanBlock r lam) i j =
      iteratedDeriv ((j : ℕ) - i) f lam / (((j : ℕ) - i).factorial : ℂ) := by
  rw [upperJordanBlock_eq_algebraMap_add]
  exact entireEval_add_superdiagonalShift_apply_le hf lam hij

/-- Diagonal entries of `Matrix.entireEval f (upperJordanBlock r lam)` equal `f lam`. -/
@[simp]
theorem entireEval_upperJordanBlock_diag {r : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (lam : ℂ)
    (i : Fin r) :
    entireEval f (upperJordanBlock r lam) i i = f lam := by
  rw [upperJordanBlock_eq_algebraMap_add]
  exact entireEval_add_superdiagonalShift_apply_diag hf lam i

/-- First-superdiagonal entries (`j = i + 1`) of `Matrix.entireEval f (upperJordanBlock r lam)`
equal `deriv f lam`. -/
theorem entireEval_upperJordanBlock_superdiag {r : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (lam : ℂ) {i j : Fin r} (hij : (j : ℕ) = (i : ℕ) + 1) :
    entireEval f (upperJordanBlock r lam) i j = deriv f lam := by
  rw [upperJordanBlock_eq_algebraMap_add]
  exact entireEval_add_superdiagonalShift_apply_superdiag hf lam hij

private lemma hasEigenvalue_upperJordanBlock_iff {n : ℕ} (hn : 0 < n) (t lam : ℂ) :
    Module.End.HasEigenvalue (upperJordanBlock n t).mulVecLin lam ↔ lam = t := by
  have h1 : upperJordanBlock n t =
      jordanNormalMatrix (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ t)
        (Fin.sum_univ_one (fun _ : Fin 1 ↦ n)) := by
    rw [jordanNormalMatrix_fin_one]
  rw [h1, hasEigenvalue_jordanNormalMatrix_iff _ _ _ (fun _ ↦ hn)]
  simp [eq_comm]

private lemma one_le_finrank_ker_sub_of_hasEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (t : ℂ) (ht : Module.End.HasEigenvalue M.mulVecLin t) :
    1 ≤ Module.finrank ℂ
      (LinearMap.ker ((M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t).mulVecLin)) := by
  have hne : LinearMap.ker ((M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t).mulVecLin) ≠ ⊥ := by
    have hsub : M.mulVecLin - t • 1 =
        (M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t).mulVecLin := by
      ext v i
      simp [Algebra.algebraMap_eq_smul_one]
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, hsub] at ht
    exact ht
  have hpos : 0 < Module.finrank ℂ
      (LinearMap.ker ((M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t).mulVecLin)) :=
    Nat.pos_of_ne_zero (fun h0 ↦ hne ((Submodule.finrank_eq_zero (R := ℂ)).mp h0))
  omega

/-- For `2 ≤ n` and any entire function `f : ℂ → ℂ`, any Jordan normal form
`Matrix.jordanNormalMatrix r μ hsum` (with positive block sizes `0 < r i`) similar to
`Matrix.entireEval f (upperJordanBlock n lam)` has at least two Jordan blocks (`2 ≤ q`) if and only
if `deriv f lam = 0`. -/
theorem two_le_jordanBlocks_entireEval_upperJordanBlock_iff {n q : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) {r : Fin q → ℕ} {μ : Fin q → ℂ}
    (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i)
    (hsim : IsSimilar (entireEval f (upperJordanBlock n lam)) (jordanNormalMatrix r μ hsum)) :
    2 ≤ q ↔ deriv f lam = 0 := by
  let M := entireEval f (upperJordanBlock n lam)
  have htri : M.IsUpperTriangular := entireEval_upperJordanBlock_isUpperTriangular hf lam
  have hdiag : ∀ i, M i i = f lam := entireEval_upperJordanBlock_diag hf lam
  have hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = deriv f lam :=
    fun _ _ hij ↦ entireEval_upperJordanBlock_superdiag hf lam hij
  have hμ_eq : ∀ i : Fin q, μ i = f lam := fun i ↦ by
    have heigJ : Module.End.HasEigenvalue (jordanNormalMatrix r μ hsum).mulVecLin (μ i) :=
      (hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ i)).mpr ⟨i, rfl⟩
    have heigM : Module.End.HasEigenvalue M.mulVecLin (μ i) :=
      (hsim.hasEigenvalue_iff (μ i)).mpr heigJ
    obtain ⟨ν, hν, hμi⟩ := (hasEigenvalue_entireEval_iff hf (upperJordanBlock n lam) (μ i)).mp heigM
    rw [(hasEigenvalue_upperJordanBlock_iff (by omega) lam ν).mp hν] at hμi
    exact hμi.symm
  have hker_eq_q :
      Module.finrank ℂ
        (LinearMap.ker ((M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (f lam)).mulVecLin)) = q := by
    have heq := hsim.finrank_ker_sub_pow_eq (f lam) 1
    rw [pow_one, pow_one, finrank_ker_jordanNormalMatrix_sub r μ hsum hr (f lam)] at heq
    have hcard : (Finset.univ.filter (fun i : Fin q ↦ μ i = f lam)).card = q := by
      have hfil : Finset.univ.filter (fun i : Fin q ↦ μ i = f lam) = Finset.univ := by
        ext i
        simp [hμ_eq i]
      rw [hfil, Finset.card_fin]
    exact heq.trans hcard
  constructor
  · intro hq2
    by_contra hne
    have h1 := finrank_ker_sub_eq_one_of_superdiag_ne_zero (by omega) M htri (f lam) (deriv f lam)
      hdiag hsuper hne
    omega
  · intro h0
    have h2 := two_le_finrank_ker_sub_of_superdiag_eq_zero hn M htri (f lam) (deriv f lam)
      hdiag hsuper h0
    omega

/-- For `2 ≤ n` and any entire function `f : ℂ → ℂ`, `Matrix.entireEval f (upperJordanBlock n lam)`
is similar to the single Jordan block `Matrix.upperJordanBlock n (f lam)` if and only if
`deriv f lam ≠ 0`. -/
theorem isSimilar_entireEval_upperJordanBlock_iff {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) :
    IsSimilar (entireEval f (upperJordanBlock n lam)) (upperJordanBlock n (f lam)) ↔
      deriv f lam ≠ 0 := by
  let M := entireEval f (upperJordanBlock n lam)
  have htri : M.IsUpperTriangular := entireEval_upperJordanBlock_isUpperTriangular hf lam
  have hdiag : ∀ i, M i i = f lam := entireEval_upperJordanBlock_diag hf lam
  have hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = deriv f lam :=
    fun _ _ hij ↦ entireEval_upperJordanBlock_superdiag hf lam hij
  constructor
  · intro hsim h0
    exact not_isSimilar_upperJordanBlock_of_superdiag_eq_zero hn M htri (f lam) (deriv f lam)
      hdiag hsuper h0 (f lam) hsim
  · intro hne
    exact isSimilar_upperJordanBlock_of_superdiag_ne_zero M htri (f lam) (deriv f lam)
      hdiag hsuper hne

/-- For `1 ≤ r`, any entire function `f : ℂ → ℂ`, and any `lam : ℂ` that is not a totally ramified
value of `f`, there exists `u : ℂ` such that `Matrix.entireEval f (upperJordanBlock r u)` is
similar to `Matrix.upperJordanBlock r lam`. -/
theorem exists_upperJordanBlock_isSimilar_entireEval {r : ℕ} (hr : 1 ≤ r) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) (hlam : ¬ Complex.IsTotallyRamifiedValue f lam) :
    ∃ u : ℂ, IsSimilar (entireEval f (upperJordanBlock r u)) (upperJordanBlock r lam) := by
  rw [Complex.isTotallyRamifiedValue_iff] at hlam
  push Not at hlam
  obtain ⟨u, hfu, hdu⟩ := hlam
  refine ⟨u, ?_⟩
  rw [← hfu]
  obtain rfl | hr2 : 1 = r ∨ 2 ≤ r := by omega
  · rw [upperJordanBlock_one, entireEval_diagonal hf, ← upperJordanBlock_one]
  · exact (isSimilar_entireEval_upperJordanBlock_iff hr2 hf u).mpr hdu

/-- Every square complex matrix `B` none of whose eigenvalues is a totally ramified value of an
entire function `f : ℂ → ℂ` belongs to `Set.range (Matrix.entireEval f)`. -/
theorem mem_range_entireEval_of_eigenvalues_not_isTotallyRamifiedValue {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ lam : ℂ, Module.End.HasEigenvalue B.mulVecLin lam →
      ¬ Complex.IsTotallyRamifiedValue f lam) :
    B ∈ Set.range (entireEval f) := by
  obtain ⟨p, r, μ, hsum, hr, hsimB⟩ := exists_isSimilar_jordanNormalMatrix B
  have hblk : ∀ i : Fin p,
      ∃ u : ℂ, IsSimilar (entireEval f (upperJordanBlock (r i) u))
        (upperJordanBlock (r i) (μ i)) := fun i ↦ by
    have heigJ : Module.End.HasEigenvalue (jordanNormalMatrix r μ hsum).mulVecLin (μ i) :=
      (hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ i)).mpr ⟨i, rfl⟩
    have heigB : Module.End.HasEigenvalue B.mulVecLin (μ i) :=
      (hsimB.hasEigenvalue_iff (μ i)).mpr heigJ
    exact exists_upperJordanBlock_isSimilar_entireEval (hr i) hf (μ i) (hB (μ i) heigB)
  choose u hu using hblk
  let X := jordanNormalMatrix r u hsum
  have hsimX : IsSimilar (entireEval f X) (jordanNormalMatrix r μ hsum) := by
    rw [show X = sigmaBlockDiag r hsum (fun i ↦ upperJordanBlock (r i) (u i)) from
      jordanNormalMatrix_def r u hsum, entireEval_sigmaBlockDiag hf, jordanNormalMatrix_def]
    exact isSimilar_sigmaBlockDiag r hsum hu
  exact (IsSimilar.mem_range_entireEval_iff (hsimX.trans hsimB.symm) hf).mp ⟨X, rfl⟩

/-- For `2 ≤ n` and any totally ramified value `t` of an entire function `f : ℂ → ℂ`, the single
Jordan block `Matrix.upperJordanBlock n t` does not lie in `Set.range (Matrix.entireEval f)`. -/
theorem upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue {n : ℕ} (hn : 2 ≤ n)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t : ℂ} (ht : Complex.IsTotallyRamifiedValue f t) :
    upperJordanBlock n t ∉ Set.range (entireEval f) := by
  rintro ⟨X', hX'⟩
  obtain ⟨p, r, u, hsum, hr, hsimX⟩ := exists_isSimilar_jordanNormalMatrix X'
  let X := jordanNormalMatrix r u hsum
  have hsimY : IsSimilar (entireEval f X) (upperJordanBlock n t) := by
    rw [← hX']
    exact IsSimilar.entireEval hsimX.symm hf
  have hfu : ∀ i : Fin p, f (u i) = t := fun i ↦ by
    have heigX : Module.End.HasEigenvalue X.mulVecLin (u i) :=
      (hasEigenvalue_jordanNormalMatrix_iff r u hsum hr (u i)).mpr ⟨i, rfl⟩
    have heigfX : Module.End.HasEigenvalue (entireEval f X).mulVecLin (f (u i)) :=
      (hasEigenvalue_entireEval_iff hf X (f (u i))).mpr ⟨u i, heigX, rfl⟩
    have heigY : Module.End.HasEigenvalue (upperJordanBlock n t).mulVecLin (f (u i)) :=
      (hsimY.hasEigenvalue_iff (f (u i))).mp heigfX
    exact (hasEigenvalue_upperJordanBlock_iff (by omega) t (f (u i))).mp heigY
  have hp_ne_zero : p ≠ 0 := by
    rintro rfl
    simp at hsum
    omega
  have hp_le_one : p ≤ 1 := by
    let M : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ :=
      fun i ↦ entireEval f (upperJordanBlock (r i) (u i))
    have hker_one :
        Module.finrank ℂ
          (LinearMap.ker
            ((entireEval f X - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t).mulVecLin)) = 1 := by
      have heq := hsimY.finrank_ker_sub_pow_eq t 1
      rw [finrank_ker_upperJordanBlock_sub_pow, pow_one] at heq
      simp only [↓reduceIte] at heq
      omega
    have hker_sum :
        Module.finrank ℂ
          (LinearMap.ker
            ((entireEval f X - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t).mulVecLin)) =
          ∑ i : Fin p, Module.finrank ℂ
            (LinearMap.ker
              ((M i - algebraMap ℂ (Matrix (Fin (r i)) (Fin (r i)) ℂ) t).mulVecLin)) := by
      have hmat :
          entireEval f X - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t =
            sigmaBlockDiag r hsum
              (fun i ↦ M i - algebraMap ℂ (Matrix (Fin (r i)) (Fin (r i)) ℂ) t) := by
        rw [show X = sigmaBlockDiag r hsum (fun i ↦ upperJordanBlock (r i) (u i)) from
          jordanNormalMatrix_def r u hsum, entireEval_sigmaBlockDiag hf,
          ← sigmaBlockDiag_algebraMap r hsum t, ← sigmaBlockDiag_sub]
        rfl
      rw [hmat, finrank_ker_sigmaBlockDiag]
    have hterm_ge_one : ∀ i : Fin p,
        1 ≤ Module.finrank ℂ
          (LinearMap.ker
            ((M i - algebraMap ℂ (Matrix (Fin (r i)) (Fin (r i)) ℂ) t).mulVecLin)) := fun i ↦ by
      have heig_ui : Module.End.HasEigenvalue (upperJordanBlock (r i) (u i)).mulVecLin (u i) :=
        (hasEigenvalue_upperJordanBlock_iff (hr i) (u i) (u i)).mpr rfl
      have heig_Mi : Module.End.HasEigenvalue (M i).mulVecLin t :=
        (hasEigenvalue_entireEval_iff hf (upperJordanBlock (r i) (u i)) t).mpr
          ⟨u i, heig_ui, hfu i⟩
      exact one_le_finrank_ker_sub_of_hasEigenvalue (M i) t heig_Mi
    have hsum_ge : p ≤ ∑ i : Fin p, Module.finrank ℂ
        (LinearMap.ker
          ((M i - algebraMap ℂ (Matrix (Fin (r i)) (Fin (r i)) ℂ) t).mulVecLin)) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_ge_one i
    omega
  have hp_eq : p = 1 := by omega
  subst hp_eq
  have hX_single : X = upperJordanBlock n (u 0) := jordanNormalMatrix_fin_one r u hsum
  rw [hX_single, ← hfu 0] at hsimY
  have hdu0 : deriv f (u 0) = 0 := Complex.isTotallyRamifiedValue_iff.mp ht (u 0) (hfu 0)
  exact (isSimilar_entireEval_upperJordanBlock_iff hn hf (u 0)).mp hsimY hdu0

/-! ### 3. Characterization of Image Equality with the Eigenvalue Target Set -/

/-- For `2 ≤ n` and any entire function `f : ℂ → ℂ`, the image of `Matrix.entireEval f` on `n × n`
complex matrices differs from `entireEigenvalueTarget n f` if and only if `Set.range f`
contains a totally ramified value of `f`. -/
theorem range_entireEval_ne_entireEigenvalueTarget_iff {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    Set.range (entireEval f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) ≠
        entireEigenvalueTarget n f ↔
      ∃ t ∈ Set.range f, Complex.IsTotallyRamifiedValue f t := by
  constructor
  · intro hne
    have hssub :
        Set.range (entireEval f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) ⊂
          entireEigenvalueTarget n f :=
      (range_entireEval_subset_entireEigenvalueTarget hf).ssubset_of_ne hne
    obtain ⟨B, hB_target, hB_not_range⟩ := Set.exists_of_ssubset hssub
    have hram : ∃ t : ℂ, Module.End.HasEigenvalue B.mulVecLin t ∧
        Complex.IsTotallyRamifiedValue f t := by
      by_contra hno
      push Not at hno
      exact hB_not_range (mem_range_entireEval_of_eigenvalues_not_isTotallyRamifiedValue hf hno)
    obtain ⟨t, ht_eig, ht_ram⟩ := hram
    exact ⟨t, mem_entireEigenvalueTarget.mp hB_target t ht_eig, ht_ram⟩
  · rintro ⟨t, ht_range, ht_ram⟩ heq
    have hmem : upperJordanBlock n t ∈ entireEigenvalueTarget n f := by
      rw [mem_entireEigenvalueTarget]
      intro lam hlam
      rw [(hasEigenvalue_upperJordanBlock_iff (by omega) t lam).mp hlam]
      exact ht_range
    rw [← heq] at hmem
    exact upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue hn hf ht_ram hmem

/-- Positive form: for `2 ≤ n` and any entire function `f : ℂ → ℂ`, the image of
`Matrix.entireEval f` equals `entireEigenvalueTarget n f` if and only if no value in
`Set.range f` is totally ramified for `f`. -/
theorem range_entireEval_eq_entireEigenvalueTarget_iff {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    Set.range (entireEval f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
        entireEigenvalueTarget n f ↔
      ∀ t ∈ Set.range f, ¬ Complex.IsTotallyRamifiedValue f t := by
  rw [← not_iff_not, ← ne_eq, range_entireEval_ne_entireEigenvalueTarget_iff hn hf]
  push Not
  rfl

/-! ### 4. Picard's Little Theorem Dichotomy for the Eigenvalue Target Set -/

/-- Counterexample showing that the Picard dichotomy for `entireEigenvalueTarget n f`
requires `f` to be non-constant rather than merely non-zero: for `1 ≤ n` and the non-zero constant
entire function `f := fun _ ↦ 1`, `(Set.range f)ᶜ` is not a subsingleton and
`entireEigenvalueTarget n f` is neither `Set.univ` nor `{A | ¬ HasEigenvalue A p_f}` for any
single `p_f : ℂ`. -/
theorem exists_nonzero_entire_not_target_dichotomy {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (fun _ : ℂ ↦ (1 : ℂ)) ∧
      ((fun _ : ℂ ↦ (1 : ℂ)) ≠ 0) ∧
      ¬ (Set.range (fun _ : ℂ ↦ (1 : ℂ)))ᶜ.Subsingleton ∧
      entireEigenvalueTarget n (fun _ : ℂ ↦ (1 : ℂ)) ≠ Set.univ ∧
      ¬ ∃ p_f : ℂ,
        entireEigenvalueTarget n (fun _ : ℂ ↦ (1 : ℂ)) =
          {A : Matrix (Fin n) (Fin n) ℂ | ¬ Module.End.HasEigenvalue A.mulVecLin p_f} := by
  have heig_scalar : ∀ (c μ : ℂ),
      Module.End.HasEigenvalue
        (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c).mulVecLin μ ↔ μ = c := fun c μ ↦ by
    constructor
    · intro hμ
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      obtain ⟨hmem, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hmem
      have hsub : (c - μ) • v = 0 := by rw [sub_smul, hmem, sub_self]
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)).symm
    · rintro rfl
      let v : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
      have hv_ne : v ≠ 0 :=
        fun h0 ↦ one_ne_zero (α := ℂ) (by simpa [v] using congrFun h0 ⟨0, hn⟩)
      refine Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨?_, hv_ne⟩)
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨differentiable_const (1 : ℂ), ?_, ?_, ?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 (0 : ℂ))
  · intro hsub
    have h0 : (0 : ℂ) ∈ (Set.range (fun _ : ℂ ↦ (1 : ℂ)))ᶜ := by simp
    have h2 : (2 : ℂ) ∈ (Set.range (fun _ : ℂ ↦ (1 : ℂ)))ᶜ := by norm_num
    exact absurd (hsub h0 h2) (by norm_num)
  · intro huniv
    have hmem : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) 0 ∈
        entireEigenvalueTarget n (fun _ : ℂ ↦ (1 : ℂ)) := by
      rw [huniv]
      exact Set.mem_univ _
    have h0_range := mem_entireEigenvalueTarget.mp hmem 0 ((heig_scalar 0 0).mpr rfl)
    simp at h0_range
  · rintro ⟨p_f, hp_f⟩
    let c : ℂ := if p_f = 0 then 2 else 0
    have hc1 : c ≠ 1 := by
      dsimp only [c]
      split_ifs <;> norm_num
    have hcp : p_f ≠ c := by
      dsimp only [c]
      split_ifs with hp0
      · rw [hp0]
        norm_num
      · exact hp0
    let A : Matrix (Fin n) (Fin n) ℂ := algebraMap ℂ _ c
    have hA_avoid : A ∈
        {M : Matrix (Fin n) (Fin n) ℂ | ¬ Module.End.HasEigenvalue M.mulVecLin p_f} := by
      simp only [Set.mem_ofPred_eq, A, heig_scalar c p_f]
      exact hcp
    rw [← hp_f] at hA_avoid
    have hc_range := mem_entireEigenvalueTarget.mp hA_avoid c ((heig_scalar c c).mpr rfl)
    obtain ⟨_, h1c⟩ := hc_range
    exact hc1 h1c.symm

/-- **Picard dichotomy for `entireEigenvalueTarget`**: for every non-constant entire function
`f : ℂ → ℂ` and every `n : ℕ`, `entireEigenvalueTarget n f` is either `Set.univ` or the set
of matrices avoiding a single complex eigenvalue `p_f`. -/
theorem entireEigenvalueTarget_eq_univ_or_exists_compl_eigenvalue (n : ℕ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w) :
    entireEigenvalueTarget n f = Set.univ ∨
      ∃ p_f : ℂ,
        entireEigenvalueTarget n f =
          {A : Matrix (Fin n) (Fin n) ℂ | ¬ Module.End.HasEigenvalue A.mulVecLin p_f} := by
  rcases Complex.range_eq_univ_or_exists_eq_compl_singleton hf hnc with huniv | ⟨p_f, hp_f⟩
  · left
    ext A
    simp [huniv]
  · right
    refine ⟨p_f, ?_⟩
    ext A
    simp only [mem_entireEigenvalueTarget, hp_f, Set.mem_compl_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h hp ↦ h p_f hp rfl, fun hnp lam hlam heq ↦ hnp (heq ▸ hlam)⟩

/-! ### 5. Example 1: Surjectivity of the Matrix Exponential onto Invertible Matrices -/

private lemma hasEigenvalue_zero_iff_not_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.End.HasEigenvalue A.mulVecLin 0 ↔ ¬ IsUnit A := by
  have heig : Module.End.HasEigenvalue A.mulVecLin 0 ↔ ∃ v ≠ (0 : Fin n → ℂ), A *ᵥ v = 0 := by
    constructor
    · intro h0
      obtain ⟨v, hv⟩ := h0.exists_hasEigenvector
      obtain ⟨hmem, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, zero_smul] at hmem
      exact ⟨v, hv_ne, hmem⟩
    · rintro ⟨v, hv_ne, hv0⟩
      refine Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨?_, hv_ne⟩)
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, zero_smul]
      exact hv0
  rw [heig, Matrix.exists_mulVec_eq_zero_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]

/-- For `Complex.exp`, the eigenvalue target set `entireEigenvalueTarget n Complex.exp` is
the set of invertible `n × n` complex matrices `{A | IsUnit A}`. -/
theorem entireEigenvalueTarget_exp (n : ℕ) :
    entireEigenvalueTarget n Complex.exp = {A : Matrix (Fin n) (Fin n) ℂ | IsUnit A} := by
  ext A
  simp only [mem_entireEigenvalueTarget, Complex.range_exp, Set.mem_compl_singleton_iff,
    Set.mem_ofPred_eq]
  rw [← not_not (a := IsUnit A), ← hasEigenvalue_zero_iff_not_isUnit]
  exact ⟨fun h h0 ↦ h 0 h0 rfl, fun hn0 lam hlam heq ↦ hn0 (heq ▸ hlam)⟩

/-- Power-series evaluation `Matrix.entireEval Complex.exp` maps `Matrix (Fin n) (Fin n) ℂ`
surjectively onto `{A | IsUnit A}` for every `n : ℕ`. -/
theorem range_entireEval_exp_eq_isUnit (n : ℕ) :
    Set.range (entireEval Complex.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      {A : Matrix (Fin n) (Fin n) ℂ | IsUnit A} := by
  apply Set.Subset.antisymm
  · rw [← entireEigenvalueTarget_exp n]
    exact range_entireEval_subset_entireEigenvalueTarget Complex.differentiable_exp
  · intro A hA
    have htarget : A ∈ entireEigenvalueTarget n Complex.exp := by
      rwa [entireEigenvalueTarget_exp n]
    refine mem_range_entireEval_of_eigenvalues_not_isTotallyRamifiedValue
      Complex.differentiable_exp fun lam hlam hram ↦ ?_
    have hmem_ram : lam ∈ Complex.totallyRamifiedValues Complex.exp := by
      rw [Complex.totallyRamifiedValues_def]
      exact hram
    rw [Complex.totallyRamifiedValues_exp, Set.mem_singleton_iff] at hmem_ram
    have hmem_exp := mem_entireEigenvalueTarget.mp htarget lam hlam
    rw [hmem_ram, Complex.range_exp] at hmem_exp
    exact hmem_exp rfl

/-- The normed-algebra matrix exponential `NormedSpace.exp` has range equal to the set of invertible
`n × n` complex matrices `{A | IsUnit A}` for every `n : ℕ`. -/
theorem range_exp_eq_isUnit (n : ℕ) :
    Set.range (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      {A : Matrix (Fin n) (Fin n) ℂ | IsUnit A} := by
  have hfun :
      (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
        entireEval Complex.exp :=
    funext fun A ↦ (entireEval_exp A).symm
  rw [hfun, range_entireEval_exp_eq_isUnit n]

/-- Every element `G` of `Matrix.GeneralLinearGroup (Fin n) ℂ` is the matrix exponential
`NormedSpace.exp A` of some `A : Matrix (Fin n) (Fin n) ℂ`. -/
theorem exists_exp_eq_generalLinearGroup (n : ℕ) (G : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp A = G.val := by
  have hmem : G.val ∈ {A : Matrix (Fin n) (Fin n) ℂ | IsUnit A} := G.isUnit
  rwa [← range_exp_eq_isUnit n] at hmem

/-! ### 6. Example 2: Non-Surjectivity of Matrix Sine and Cosine -/

/-- For `2 ≤ n`, `Matrix.upperJordanBlock n 1` is not in the image of
`Matrix.entireEval Complex.sin`. -/
theorem upperJordanBlock_one_notMem_range_entireEval_sin {n : ℕ} (hn : 2 ≤ n) :
    upperJordanBlock n (1 : ℂ) ∉ Set.range (entireEval Complex.sin) := by
  refine upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue hn
    Complex.differentiable_sin ?_
  have hmem : (1 : ℂ) ∈ Complex.totallyRamifiedValues Complex.sin := by simp
  rwa [Complex.totallyRamifiedValues_def] at hmem

/-- For `2 ≤ n`, `Matrix.upperJordanBlock n (-1)` is not in the image of
`Matrix.entireEval Complex.sin`. -/
theorem upperJordanBlock_neg_one_notMem_range_entireEval_sin {n : ℕ} (hn : 2 ≤ n) :
    upperJordanBlock n (-1 : ℂ) ∉ Set.range (entireEval Complex.sin) := by
  refine upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue hn
    Complex.differentiable_sin ?_
  have hmem : (-1 : ℂ) ∈ Complex.totallyRamifiedValues Complex.sin := by simp
  rwa [Complex.totallyRamifiedValues_def] at hmem

/-- For `2 ≤ n`, `Matrix.upperJordanBlock n 1` is not in the image of
`Matrix.entireEval Complex.cos`. -/
theorem upperJordanBlock_one_notMem_range_entireEval_cos {n : ℕ} (hn : 2 ≤ n) :
    upperJordanBlock n (1 : ℂ) ∉ Set.range (entireEval Complex.cos) := by
  refine upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue hn
    Complex.differentiable_cos ?_
  have hmem : (1 : ℂ) ∈ Complex.totallyRamifiedValues Complex.cos := by simp
  rwa [Complex.totallyRamifiedValues_def] at hmem

/-- For `2 ≤ n`, `Matrix.upperJordanBlock n (-1)` is not in the image of
`Matrix.entireEval Complex.cos`. -/
theorem upperJordanBlock_neg_one_notMem_range_entireEval_cos {n : ℕ} (hn : 2 ≤ n) :
    upperJordanBlock n (-1 : ℂ) ∉ Set.range (entireEval Complex.cos) := by
  refine upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue hn
    Complex.differentiable_cos ?_
  have hmem : (-1 : ℂ) ∈ Complex.totallyRamifiedValues Complex.cos := by simp
  rwa [Complex.totallyRamifiedValues_def] at hmem

/-- Although `Complex.sin : ℂ → ℂ` is surjective, the induced matrix map
`Matrix.entireEval Complex.sin` on `Matrix (Fin n) (Fin n) ℂ` is not surjective for `2 ≤ n`. -/
theorem surjective_sin_and_not_surjective_entireEval_sin {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective Complex.sin ∧
      ¬ Function.Surjective
        (entireEval Complex.sin : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Complex.surjective_sin,
    fun hsurj ↦ upperJordanBlock_one_notMem_range_entireEval_sin hn (hsurj (upperJordanBlock n 1))⟩

/-- Although `Complex.cos : ℂ → ℂ` is surjective, the induced matrix map
`Matrix.entireEval Complex.cos` on `Matrix (Fin n) (Fin n) ℂ` is not surjective for `2 ≤ n`. -/
theorem surjective_cos_and_not_surjective_entireEval_cos {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective Complex.cos ∧
      ¬ Function.Surjective
        (entireEval Complex.cos : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Complex.surjective_cos,
    fun hsurj ↦ upperJordanBlock_one_notMem_range_entireEval_cos hn (hsurj (upperJordanBlock n 1))⟩

/-! ### 7. Example 3: Picard's Theorem for Matrices and Concrete Witness -/

/-- Sharpness witness for the non-constancy hypothesis in Picard's theorem for matrices: every
constant function `fun _ : ℂ ↦ c` is entire, yet its set of totally ramified values is infinite. -/
theorem infinite_totallyRamifiedValues_const_entire (c : ℂ) :
    Differentiable ℂ (fun _ : ℂ ↦ c) ∧
      (Complex.totallyRamifiedValues (fun _ : ℂ ↦ c)).Infinite :=
  ⟨differentiable_const c, Complex.infinite_totallyRamifiedValues_const c⟩

/-- **Picard's theorem for matrices (Pólya–Szegö)**: for `2 ≤ n` and every non-constant entire
function `f : ℂ → ℂ`, the set `Complex.totallyRamifiedValues f` of totally ramified (critical)
values is finite of cardinality at most `2`; every `n × n` complex matrix whose eigenvalues avoid
`Complex.totallyRamifiedValues f` lies in `Set.range (Matrix.entireEval f)`, whereas for every
`t ∈ Complex.totallyRamifiedValues f` there exists an `n × n` complex matrix whose unique
eigenvalue is `t` that does not belong to `Set.range (Matrix.entireEval f)`. -/
theorem picard_theorem_for_matrices {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w) :
    (Complex.totallyRamifiedValues f).Finite ∧
      (Complex.totallyRamifiedValues f).ncard ≤ 2 ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ,
        (∀ lam : ℂ, Module.End.HasEigenvalue A.mulVecLin lam →
          lam ∉ Complex.totallyRamifiedValues f) →
        A ∈ Set.range (entireEval f)) ∧
      (∀ t ∈ Complex.totallyRamifiedValues f,
        ∃ Y : Matrix (Fin n) (Fin n) ℂ,
          Module.End.HasEigenvalue Y.mulVecLin t ∧
            (∀ lam : ℂ, Module.End.HasEigenvalue Y.mulVecLin lam → lam = t) ∧
            Y ∉ Set.range (entireEval f)) := by
  refine ⟨Complex.finite_totallyRamifiedValues_of_differentiable hf hnc,
    Complex.ncard_totallyRamifiedValues_le_two_of_differentiable hf hnc, ?_, ?_⟩
  · intro A hA
    refine mem_range_entireEval_of_eigenvalues_not_isTotallyRamifiedValue hf fun lam hlam hram ↦ ?_
    apply hA lam hlam
    rwa [Complex.totallyRamifiedValues_def]
  · intro t ht
    rw [Complex.totallyRamifiedValues_def] at ht
    refine ⟨upperJordanBlock n t,
      (hasEigenvalue_upperJordanBlock_iff (by omega) t t).mpr rfl,
      fun lam hlam ↦ (hasEigenvalue_upperJordanBlock_iff (by omega) t lam).mp hlam,
      upperJordanBlock_notMem_range_entireEval_of_isTotallyRamifiedValue hn hf ht⟩

/-- Concrete `Fin 3` witness for `Complex.sin` instantiating `picard_theorem_for_matrices`:
`Complex.sin` is entire and non-constant with exactly `2` totally ramified values (`±1`), the
diagonal matrix `Matrix.diagonal ![0, 2, 3]` lies in `Set.range (Matrix.entireEval Complex.sin)`,
and `Matrix.upperJordanBlock 3 1` does not. -/
theorem picard_matrix_sin_fin_three_witness :
    Differentiable ℂ Complex.sin ∧
      (∃ z w : ℂ, Complex.sin z ≠ Complex.sin w) ∧
      (Complex.totallyRamifiedValues Complex.sin).ncard = 2 ∧
      Matrix.diagonal ![0, 2, (3 : ℂ)] ∈
        Set.range
          (entireEval Complex.sin : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) ∧
      upperJordanBlock 3 (1 : ℂ) ∉
        Set.range
          (entireEval Complex.sin : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) := by
  have hnc : ∃ z w : ℂ, Complex.sin z ≠ Complex.sin w := ⟨0, Real.pi / 2, by simp⟩
  refine ⟨Complex.differentiable_sin, hnc, Complex.ncard_totallyRamifiedValues_sin, ?_,
    upperJordanBlock_one_notMem_range_entireEval_sin (by decide : 2 ≤ 3)⟩
  refine (picard_theorem_for_matrices (by decide : 2 ≤ 3) Complex.differentiable_sin hnc).2.2.1
    (Matrix.diagonal ![0, 2, (3 : ℂ)]) fun lam hlam ↦ ?_
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  obtain ⟨hmem, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hmem
  have hi_eq := congrFun hmem i
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
  have hlam_eq : lam = (![0, 2, (3 : ℂ)] : Fin 3 → ℂ) i := by
    have hsub : ((![0, 2, (3 : ℂ)] : Fin 3 → ℂ) i - lam) * v i = 0 := by
      linear_combination hi_eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hi)).symm
  rw [hlam_eq, Complex.totallyRamifiedValues_sin]
  fin_cases i <;> norm_num

end Papers.arxiv_1503_04209
