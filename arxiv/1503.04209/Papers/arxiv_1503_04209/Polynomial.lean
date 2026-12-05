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

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Surjectivity of Matrix Maps Induced by Polynomials

This module formalizes the polynomial theory of Shubhodip Mondal, *Surjectivity of maps induced on
matrices by polynomials and entire functions* (`arXiv:1503.04209v2`), proved in Lean with standard
axioms:

1. **Induced matrix maps and critical values**: for any polynomial `f : R[X]` over a commutative
   semiring `R`, `matrixMap n f : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R` evaluates
   `f` at `n × n` matrices via `Polynomial.aeval`, commuting with unit conjugation and flattened
   block-diagonal assembly `Matrix.sigmaBlockDiag`. The derivative zero set `derivZeroSet f` and
   the critical-value predicate `IsCriticalValue f t` (`f⁻¹({t}) ⊆ Z(f')`) capture the scalar
   obstruction to surjectivity.
2. **Polynomial action on upper Jordan blocks**: exact entrywise formulas for
   `matrixMap r p (Matrix.upperJordanBlock r lam)` below and above the main diagonal, the
   characteristic-free superdiagonal derivative formula `(Polynomial.derivative p).eval lam`, the
   characteristic-zero iterated-derivative Taylor formula, and the Jordan-block splitting criteria
   characterizing when `p(U)` splits into at least two Jordan blocks (`p'(lam) = 0`) versus
   remaining similar to a single Jordan block (`p'(lam) ≠ 0`).
3. **Characterization of surjectivity for `n ≥ 2`**: Jordan-block lifting away from critical
   values, image membership for matrices whose eigenvalues avoid critical values, exclusion of
   Jordan blocks at critical values for `n ≥ 2`, the main necessary and sufficient critical-value
   criterion for non-surjectivity (and surjectivity) over algebraically closed fields, and
   dimension independence across all `n ≥ 2`.
4. **Degree `1`, quadratic, and higher-degree (`d > 2`) classifications and concrete witnesses**:
   universal surjectivity in degree `1`, the characteristic-dependent quadratic dichotomy
   (`ringChar k = 2 ∧ b ≠ 0`), existence of degree-`d` polynomials inducing surjective matrix maps
   for every `d > 2` in arbitrary characteristic (`X ^ d + X`, `X ^ d + X ^ (d - 1)`, and
   `X ^ d - C (d : k) * X`), and concrete witnesses over `ℂ` and `AlgebraicClosure (ZMod 2)`.

## Main declarations

* `Papers.arxiv_1503_04209.matrixMap`, `Papers.arxiv_1503_04209.matrixMap_def`,
  `Papers.arxiv_1503_04209.matrixMap_apply`, `Papers.arxiv_1503_04209.matrixMap_eq_sum_range`,
  `Papers.arxiv_1503_04209.matrixMap_units_conj`,
  `Papers.arxiv_1503_04209.matrixMap_sigmaBlockDiag`,
  `Papers.arxiv_1503_04209.matrixMap_jordanNormalMatrix`,
  `Papers.arxiv_1503_04209.IsSimilar.matrixMap`.
* `Papers.arxiv_1503_04209.derivZeroSet`, `Papers.arxiv_1503_04209.derivZeroSet_def`,
  `Papers.arxiv_1503_04209.mem_derivZeroSet`, `Papers.arxiv_1503_04209.IsCriticalValue`,
  `Papers.arxiv_1503_04209.isCriticalValue_def`, `Papers.arxiv_1503_04209.isCriticalValue_iff`,
  `Papers.arxiv_1503_04209.not_isCriticalValue_iff`.
* `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_isUpperTriangular`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_apply_of_gt`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_apply_of_le`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_diag`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_superdiag`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_charZero_apply`.
* `Papers.arxiv_1503_04209.two_le_jordanBlocks_matrixMap_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.exists_jordanNormalMatrix_two_le_matrixMap_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.isSimilar_matrixMap_upperJordanBlock_iff`.
* `Papers.arxiv_1503_04209.exists_upperJordanBlock_isSimilar_matrixMap`,
  `Papers.arxiv_1503_04209.mem_range_matrixMap_of_eigenvalues_not_isCriticalValue`,
  `Papers.arxiv_1503_04209.upperJordanBlock_notMem_range_matrixMap_of_isCriticalValue`.
* `Papers.arxiv_1503_04209.not_surjective_matrixMap_iff_exists_isCriticalValue`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_iff_forall_not_isCriticalValue`,
  `Papers.arxiv_1503_04209.forall_surjective_matrixMap_or_forall_not_surjective`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_iff_of_two_le`.
* `Papers.arxiv_1503_04209.derivZeroSet_eq_empty_of_natDegree_eq_one`,
  `Papers.arxiv_1503_04209.not_isCriticalValue_of_natDegree_eq_one`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_of_natDegree_eq_one`,
  `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_not_surjective_of_ringChar_ne_two`,
  `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_not_surjective_of_ringChar_eq_two`,
  `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_surjective_of_ringChar_eq_two`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_quadratic_iff`.
* `Papers.arxiv_1503_04209.natDegree_and_surjective_matrixMap_pow_add_X`,
  `Papers.arxiv_1503_04209.natDegree_and_surjective_matrixMap_pow_add_pow_sub_one`,
  `Papers.arxiv_1503_04209.natDegree_and_surjective_matrixMap_pow_sub_mul_X`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_pow_add_X_of_ringChar_dvd`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_pow_add_pow_sub_one_of_ringChar_dvd`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_pow_sub_mul_X_of_coprime_ringChar`,
  `Papers.arxiv_1503_04209.exists_natDegree_eq_and_surjective_matrixMap`.
* `Papers.arxiv_1503_04209.surjective_matrixMap_pow_three_sub_three_mul_X_complex`,
  `Papers.arxiv_1503_04209.not_surjective_matrixMap_sq_complex`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_sq_add_X_algClosure_zmod_two`,
  `Papers.arxiv_1503_04209.not_surjective_matrixMap_sq_add_one_algClosure_zmod_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1503.04209v2`, lines 37–180):
* Lines 40–44 (definitions of `M_n(f)`, `Z(f')`, and critical values):
  `Papers.arxiv_1503_04209.matrixMap`,
  `Papers.arxiv_1503_04209.derivZeroSet`, `Papers.arxiv_1503_04209.IsCriticalValue`.
* Lines 46–47 (Theorem 1):
  `Papers.arxiv_1503_04209.not_surjective_matrixMap_iff_exists_isCriticalValue`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_iff_forall_not_isCriticalValue`.
* Line 48 (Note on independence of `n ≥ 2`):
  `Papers.arxiv_1503_04209.forall_surjective_matrixMap_or_forall_not_surjective`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_iff_of_two_le`.
* Lines 52–53 (Example 1, degree `1`):
  `Papers.arxiv_1503_04209.surjective_matrixMap_of_natDegree_eq_one`,
  `Papers.arxiv_1503_04209.derivZeroSet_eq_empty_of_natDegree_eq_one`,
  `Papers.arxiv_1503_04209.not_isCriticalValue_of_natDegree_eq_one`.
* Lines 54–55 (Example 2, quadratics in `char k ≠ 2` and `char k = 2`):
  `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_not_surjective_of_ringChar_ne_two`,
  `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_not_surjective_of_ringChar_eq_two`,
  `Papers.arxiv_1503_04209.quadratic_derivZeroSet_and_surjective_of_ringChar_eq_two`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_quadratic_iff`.
* Line 56 (Example 3, existence of surjective polynomials of every degree `d > 2`):
  `Papers.arxiv_1503_04209.natDegree_and_surjective_matrixMap_pow_add_X`,
  `Papers.arxiv_1503_04209.natDegree_and_surjective_matrixMap_pow_add_pow_sub_one`,
  `Papers.arxiv_1503_04209.natDegree_and_surjective_matrixMap_pow_sub_mul_X`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_pow_add_X_of_ringChar_dvd`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_pow_add_pow_sub_one_of_ringChar_dvd`,
  `Papers.arxiv_1503_04209.surjective_matrixMap_pow_sub_mul_X_of_coprime_ringChar`,
  `Papers.arxiv_1503_04209.exists_natDegree_eq_and_surjective_matrixMap`.
* Lines 98–120 (Lemma 1 and Note on superdiagonal and characteristic-zero entries):
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_apply_of_gt`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_apply_of_le`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_diag`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_superdiag`,
  `Papers.arxiv_1503_04209.matrixMap_upperJordanBlock_charZero_apply`.
* Lines 123–126 (Lemma 2):
  `Papers.arxiv_1503_04209.two_le_jordanBlocks_matrixMap_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.exists_jordanNormalMatrix_two_le_matrixMap_upperJordanBlock_iff`,
  `Papers.arxiv_1503_04209.isSimilar_matrixMap_upperJordanBlock_iff`.
* Lines 158–160 (Lemma 3): `Papers.arxiv_1503_04209.exists_upperJordanBlock_isSimilar_matrixMap`.
* Line 168 (Lemma 4):
  `Papers.arxiv_1503_04209.mem_range_matrixMap_of_eigenvalues_not_isCriticalValue`.
* Lines 145–154 and line 178 (Lemma 5):
  `Papers.arxiv_1503_04209.upperJordanBlock_notMem_range_matrixMap_of_isCriticalValue`.

-/

public section

open scoped Polynomial
open Polynomial (C X)

namespace Papers.arxiv_1503_04209

/-! ### 1. Induced matrix maps, derivative zero sets, and critical values -/

section Definitions

variable {R : Type*} [CommSemiring R]

/-- The map `M_n(f) : M_n(R) → M_n(R)` induced by a polynomial `f : R[X]` on `n × n` matrices,
defined by `A ↦ Polynomial.aeval A f`. -/
noncomputable def matrixMap (n : ℕ) (f : R[X]) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Polynomial.aeval A f

/-- Function-level definitional expansion of `Papers.arxiv_1503_04209.matrixMap`. -/
theorem matrixMap_def (n : ℕ) (f : R[X]) :
    matrixMap n f = fun A ↦ Polynomial.aeval A f := by
  unfold matrixMap
  rfl

/-- Pointwise evaluation of `Papers.arxiv_1503_04209.matrixMap` as `Polynomial.aeval`. -/
@[simp, grind =]
theorem matrixMap_apply (n : ℕ) (f : R[X]) (A : Matrix (Fin n) (Fin n) R) :
    matrixMap n f A = Polynomial.aeval A f := by
  unfold matrixMap
  rfl

/-- Explicit power-sum expansion `∑ i ∈ range (f.natDegree + 1), f.coeff i • A ^ i` for
`matrixMap n f A`. -/
theorem matrixMap_eq_sum_range (n : ℕ) (f : R[X]) (A : Matrix (Fin n) (Fin n) R) :
    matrixMap n f A = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • A ^ i :=
  Polynomial.aeval_eq_sum_range A

private def matrixUnitsConjAlgHom {n : ℕ} (P : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R →ₐ[R] Matrix (Fin n) (Fin n) R where
  toFun M := P.val * M * P.inv
  map_one' := by simp
  map_mul' M N := by
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc P.inv P.val (N * P.inv), P.inv_val, one_mul]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, P.val_inv]

/-- `Papers.arxiv_1503_04209.matrixMap` commutes with conjugation by any invertible matrix `P`. -/
theorem matrixMap_units_conj (n : ℕ) (f : R[X]) (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (A : Matrix (Fin n) (Fin n) R) :
    matrixMap n f (P.val * A * P.inv) = P.val * matrixMap n f A * P.inv :=
  Polynomial.aeval_algHom_apply (matrixUnitsConjAlgHom P) A f

/-- `Papers.arxiv_1503_04209.matrixMap` distributes across flattened block-diagonal matrices
`Matrix.sigmaBlockDiag`. -/
theorem matrixMap_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (f : R[X]) :
    matrixMap n f (Matrix.sigmaBlockDiag r hsum B) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ matrixMap (r i) f (B i)) := by
  simpa only [matrixMap_apply] using Matrix.aeval_sigmaBlockDiag r hsum B f

/-- `Papers.arxiv_1503_04209.matrixMap` distributes blockwise across `Matrix.jordanNormalMatrix`. -/
theorem matrixMap_jordanNormalMatrix {p n : ℕ} (r : Fin p → ℕ) (μ : Fin p → R)
    (hsum : ∑ i, r i = n) (f : R[X]) :
    matrixMap n f (Matrix.jordanNormalMatrix r μ hsum) =
      Matrix.sigmaBlockDiag r hsum
        (fun i ↦ matrixMap (r i) f (Matrix.upperJordanBlock (r i) (μ i))) := by
  simpa only [matrixMap_apply] using Matrix.aeval_jordanNormalMatrix r μ hsum f

/-- The set `Z(f')` of zeros in `R` of the formal derivative `Polynomial.derivative f`. -/
def derivZeroSet (f : R[X]) : Set R :=
  {x : R | (Polynomial.derivative f).eval x = 0}

/-- Definitional expansion of `Papers.arxiv_1503_04209.derivZeroSet`. -/
theorem derivZeroSet_def (f : R[X]) :
    derivZeroSet f = {x : R | (Polynomial.derivative f).eval x = 0} := by
  unfold derivZeroSet
  rfl

/-- Membership in `Papers.arxiv_1503_04209.derivZeroSet`. -/
@[simp, grind =]
theorem mem_derivZeroSet {f : R[X]} {x : R} :
    x ∈ derivZeroSet f ↔ (Polynomial.derivative f).eval x = 0 := by
  unfold derivZeroSet
  exact Iff.rfl

/-- A scalar `t : R` is a *critical value* of `f : R[X]` if the preimage fiber
`(fun x ↦ f.eval x) ⁻¹' {t}` is contained in `derivZeroSet f` (in particular, any value `t`
outside the scalar range of `f` vacuously satisfies this inclusion). -/
def IsCriticalValue (f : R[X]) (t : R) : Prop :=
  (fun x : R ↦ f.eval x) ⁻¹' {t} ⊆ derivZeroSet f

/-- Definitional expansion of `Papers.arxiv_1503_04209.IsCriticalValue`. -/
theorem isCriticalValue_def (f : R[X]) (t : R) :
    IsCriticalValue f t = ((fun x : R ↦ f.eval x) ⁻¹' {t} ⊆ derivZeroSet f) := by
  unfold IsCriticalValue
  rfl

/-- Pointwise characterization of `Papers.arxiv_1503_04209.IsCriticalValue`:
every `x` with `f.eval x = t` satisfies `(Polynomial.derivative f).eval x = 0`. -/
@[simp, grind =]
theorem isCriticalValue_iff {f : R[X]} {t : R} :
    IsCriticalValue f t ↔ ∀ x : R, f.eval x = t → (Polynomial.derivative f).eval x = 0 := by
  rw [isCriticalValue_def, Set.subset_def]
  simp

/-- Negation of `Papers.arxiv_1503_04209.IsCriticalValue`: `t` is not a critical value of `f`
iff some `u : R` satisfies `f.eval u = t` and `(Polynomial.derivative f).eval u ≠ 0`. -/
theorem not_isCriticalValue_iff {f : R[X]} {t : R} :
    ¬ IsCriticalValue f t ↔ ∃ u : R, f.eval u = t ∧ (Polynomial.derivative f).eval u ≠ 0 := by
  rw [isCriticalValue_iff]
  push Not
  rfl

end Definitions

/-- Matrix similarity is preserved by `Papers.arxiv_1503_04209.matrixMap`. -/
theorem IsSimilar.matrixMap {R : Type*} [CommSemiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (h : Matrix.IsSimilar A B) (f : R[X]) :
    Matrix.IsSimilar (matrixMap n f A) (matrixMap n f B) := by
  simpa only [matrixMap_apply] using h.aeval f

/-! ### 2. Polynomial evaluation on upper Jordan blocks -/

section UpperJordanBlock

section CommSemiring

variable {k : Type*} [CommSemiring k]

/-- Evaluating `matrixMap r p` on an upper Jordan block produces an upper-triangular matrix. -/
theorem matrixMap_upperJordanBlock_isUpperTriangular (r : ℕ) (lam : k) (p : k[X]) :
    (matrixMap r p (Matrix.upperJordanBlock r lam)).IsUpperTriangular := by
  simpa only [matrixMap_apply] using Matrix.aeval_upperJordanBlock_isUpperTriangular r lam p

/-- Entries strictly below the main diagonal of `matrixMap r p (Matrix.upperJordanBlock r lam)`
vanish. -/
theorem matrixMap_upperJordanBlock_apply_of_gt (r : ℕ) (lam : k) (p : k[X]) {i j : Fin r}
    (hij : (j : ℕ) < (i : ℕ)) :
    matrixMap r p (Matrix.upperJordanBlock r lam) i j = 0 := by
  simpa only [matrixMap_apply] using Matrix.aeval_upperJordanBlock_apply_of_gt r lam p hij

/-- Exact binomial sum formula for entries on or above the main diagonal of
`matrixMap r p (Matrix.upperJordanBlock r lam)` for any degree bound `p.natDegree ≤ N`. -/
theorem matrixMap_upperJordanBlock_apply_of_le (r : ℕ) (lam : k) (p : k[X]) {N : ℕ}
    {i j : Fin r} (hij : (i : ℕ) ≤ (j : ℕ)) (hdeg : p.natDegree ≤ N) :
    matrixMap r p (Matrix.upperJordanBlock r lam) i j =
      ∑ m ∈ Finset.range (N + 1),
        p.coeff m * (m.choose ((j : ℕ) - i) : k) * lam ^ (m - ((j : ℕ) - i)) := by
  simpa only [matrixMap_apply] using Matrix.aeval_upperJordanBlock_apply_le r lam p hij hdeg

/-- Diagonal entries of `matrixMap r p (Matrix.upperJordanBlock r lam)` equal `p.eval lam`. -/
theorem matrixMap_upperJordanBlock_diag (r : ℕ) (lam : k) (p : k[X]) (i : Fin r) :
    matrixMap r p (Matrix.upperJordanBlock r lam) i i = p.eval lam := by
  simpa only [matrixMap_apply] using Matrix.aeval_upperJordanBlock_diag r lam p i

/-- First superdiagonal entries of `matrixMap r p (Matrix.upperJordanBlock r lam)` equal
`(Polynomial.derivative p).eval lam` irrespective of the characteristic of `k`. -/
theorem matrixMap_upperJordanBlock_superdiag (r : ℕ) (lam : k) (p : k[X]) {i j : Fin r}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    matrixMap r p (Matrix.upperJordanBlock r lam) i j = (Polynomial.derivative p).eval lam := by
  simpa only [matrixMap_apply] using Matrix.aeval_upperJordanBlock_superdiag r lam p hij

end CommSemiring

section CharZeroField

variable {k : Type*} [Field k] [CharZero k]

/-- Over a field of characteristic zero, entries on or above the main diagonal of
`matrixMap r p (Matrix.upperJordanBlock r lam)` are given by iterated ordinary derivatives
`(Polynomial.derivative^[j - i] p).eval lam / (j - i)!`. -/
theorem matrixMap_upperJordanBlock_charZero_apply (r : ℕ) (lam : k) (p : k[X]) {i j : Fin r}
    (hij : (i : ℕ) ≤ (j : ℕ)) :
    matrixMap r p (Matrix.upperJordanBlock r lam) i j =
      (Polynomial.derivative^[((j : ℕ) - i)] p).eval lam / (((j : ℕ) - i).factorial : k) := by
  simpa only [matrixMap_apply] using Matrix.aeval_upperJordanBlock_charZero_apply r lam p hij

end CharZeroField

end UpperJordanBlock

/-! ### 3. Jordan-block splitting criteria -/

section JordanSplitting

section Field

variable {k : Type*} [Field k]

/-- For `2 ≤ n` over any field `k`, `matrixMap n p (Matrix.upperJordanBlock n lam)` is similar to
the single Jordan block `Matrix.upperJordanBlock n (p.eval lam)` if and only if
`(Polynomial.derivative p).eval lam ≠ 0`. -/
theorem isSimilar_matrixMap_upperJordanBlock_iff {n : ℕ} (hn : 2 ≤ n) (lam : k) (p : k[X]) :
    Matrix.IsSimilar (matrixMap n p (Matrix.upperJordanBlock n lam))
        (Matrix.upperJordanBlock n (p.eval lam)) ↔
      (Polynomial.derivative p).eval lam ≠ 0 := by
  simpa only [matrixMap_apply] using Matrix.isSimilar_aeval_upperJordanBlock_iff hn lam p

/-- For `2 ≤ n` over any field `k` and any Jordan normal form `Matrix.jordanNormalMatrix r μ hsum`
with positive block sizes similar to `matrixMap n p (Matrix.upperJordanBlock n lam)`, the number
`q` of Jordan blocks satisfies `2 ≤ q` if and only if `(Polynomial.derivative p).eval lam = 0`. -/
theorem two_le_jordanBlocks_matrixMap_upperJordanBlock_iff {n q : ℕ} (hn : 2 ≤ n) (lam : k)
    (p : k[X]) {r : Fin q → ℕ} {μ : Fin q → k} (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i)
    (hsim : Matrix.IsSimilar (matrixMap n p (Matrix.upperJordanBlock n lam))
      (Matrix.jordanNormalMatrix r μ hsum)) :
    2 ≤ q ↔ (Polynomial.derivative p).eval lam = 0 := by
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      omega
    · exact hpos
  constructor
  · intro hq2
    by_contra hne
    have hsim1 := (isSimilar_matrixMap_upperJordanBlock_iff hn lam p).mpr hne
    have hsimJ : Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
        (Matrix.upperJordanBlock n (p.eval lam)) :=
      hsim.symm.trans hsim1
    exact Matrix.not_isSimilar_jordanNormalMatrix_upperJordanBlock_of_two_le hq2
      (by omega) r μ hsum hr (p.eval lam) hsimJ
  · intro hderiv
    rcases eq_or_lt_of_le hq_pos with hq1 | hq2
    · exfalso
      subst hq1
      rw [Matrix.jordanNormalMatrix_fin_one] at hsim
      have htri := Matrix.aeval_upperJordanBlock_isUpperTriangular n lam p
      have hdiag := Matrix.aeval_upperJordanBlock_diag n lam p
      have hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
          Polynomial.aeval (Matrix.upperJordanBlock n lam) p i j =
            (Polynomial.derivative p).eval lam :=
        fun _ _ hij ↦ Matrix.aeval_upperJordanBlock_superdiag n lam p hij
      rw [matrixMap_apply] at hsim
      exact Matrix.not_isSimilar_upperJordanBlock_of_superdiag_eq_zero hn _ htri
        (p.eval lam) ((Polynomial.derivative p).eval lam) hdiag hsuper hderiv (μ 0) hsim
    · exact hq2

end Field

section AlgClosedSplitting

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field `k`, for `2 ≤ n`, the matrix
`matrixMap n p (Matrix.upperJordanBlock n lam)` admits a Jordan normal form with at least two
blocks if and only if `(Polynomial.derivative p).eval lam = 0`. -/
theorem exists_jordanNormalMatrix_two_le_matrixMap_upperJordanBlock_iff {n : ℕ} (hn : 2 ≤ n)
    (lam : k) (p : k[X]) :
    (∃ (q : ℕ) (r : Fin q → ℕ) (μ : Fin q → k) (hsum : ∑ i, r i = n),
      (∀ i, 0 < r i) ∧
        Matrix.IsSimilar (matrixMap n p (Matrix.upperJordanBlock n lam))
          (Matrix.jordanNormalMatrix r μ hsum) ∧
        2 ≤ q) ↔
      (Polynomial.derivative p).eval lam = 0 := by
  constructor
  · rintro ⟨q, r, μ, hsum, hr, hsim, hq⟩
    exact (two_le_jordanBlocks_matrixMap_upperJordanBlock_iff hn lam p hsum hr hsim).mp hq
  · intro hderiv
    obtain ⟨q, r, μ, hsum, hr, hsim⟩ :=
      Matrix.exists_isSimilar_jordanNormalMatrix (matrixMap n p (Matrix.upperJordanBlock n lam))
    exact ⟨q, r, μ, hsum, hr, hsim,
      (two_le_jordanBlocks_matrixMap_upperJordanBlock_iff hn lam p hsum hr hsim).mpr hderiv⟩

end AlgClosedSplitting

end JordanSplitting

/-! ### 4. Preimage lemmas and the critical-value surjectivity theorem -/

section SurjectivityCriterion

section Field

variable {k : Type*} [Field k]

/-- For `1 ≤ r` and any scalar `lam : k` that is not a critical value of `f`, there exists an
eigenvalue `u : k` such that `matrixMap r f (Matrix.upperJordanBlock r u)` is similar to
`Matrix.upperJordanBlock r lam`. -/
theorem exists_upperJordanBlock_isSimilar_matrixMap {r : ℕ} (hr : 1 ≤ r) (f : k[X]) {lam : k}
    (hlam : ¬ IsCriticalValue f lam) :
    ∃ u : k, Matrix.IsSimilar (matrixMap r f (Matrix.upperJordanBlock r u))
      (Matrix.upperJordanBlock r lam) := by
  obtain ⟨u, hu_ev, hu_deriv⟩ := not_isCriticalValue_iff.mp hlam
  refine ⟨u, ?_⟩
  rcases eq_or_lt_of_le hr with hr1 | hr2
  · subst hr1
    have heq : matrixMap 1 f (Matrix.upperJordanBlock 1 u) = Matrix.upperJordanBlock 1 lam := by
      ext i j
      fin_cases i
      fin_cases j
      rw [matrixMap_upperJordanBlock_diag, hu_ev, Matrix.upperJordanBlock_apply_diag]
    rw [heq]
  · rw [← hu_ev]
    exact (isSimilar_matrixMap_upperJordanBlock_iff hr2 u f).mpr hu_deriv

end Field

section IsAlgClosed

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field `k`, any `n × n` matrix `B` whose eigenvalues are not
critical values of `f` belongs to `Set.range (matrixMap n f)`. -/
theorem mem_range_matrixMap_of_eigenvalues_not_isCriticalValue {n : ℕ} (f : k[X])
    {B : Matrix (Fin n) (Fin n) k}
    (hB : ∀ lam : k, Module.End.HasEigenvalue B.mulVecLin lam → ¬ IsCriticalValue f lam) :
    B ∈ Set.range (matrixMap n f) := by
  obtain ⟨q, r, μ, hsum, hr, hsimB⟩ := Matrix.exists_isSimilar_jordanNormalMatrix B
  have hμ_not_crit (i : Fin q) : ¬ IsCriticalValue f (μ i) := by
    have heigJ : Module.End.HasEigenvalue (Matrix.jordanNormalMatrix r μ hsum).mulVecLin (μ i) :=
      (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ i)).mpr ⟨i, rfl⟩
    exact hB (μ i) ((hsimB.hasEigenvalue_iff (μ i)).mpr heigJ)
  have hex (i : Fin q) :
      ∃ u : k, Matrix.IsSimilar (matrixMap (r i) f (Matrix.upperJordanBlock (r i) u))
        (Matrix.upperJordanBlock (r i) (μ i)) :=
    exists_upperJordanBlock_isSimilar_matrixMap (Nat.succ_le_of_lt (hr i)) f (hμ_not_crit i)
  let u : Fin q → k := fun i ↦ (hex i).choose
  have hu (i : Fin q) :
      Matrix.IsSimilar (matrixMap (r i) f (Matrix.upperJordanBlock (r i) (u i)))
        (Matrix.upperJordanBlock (r i) (μ i)) :=
    (hex i).choose_spec
  let X : Matrix (Fin n) (Fin n) k := Matrix.jordanNormalMatrix r u hsum
  have hsim_fX_J : Matrix.IsSimilar (matrixMap n f X) (Matrix.jordanNormalMatrix r μ hsum) := by
    rw [show X = Matrix.jordanNormalMatrix r u hsum from rfl, matrixMap_jordanNormalMatrix,
      Matrix.jordanNormalMatrix_def]
    exact Matrix.isSimilar_sigmaBlockDiag r hsum hu
  have hsim_fX_B : Matrix.IsSimilar (matrixMap n f X) B := hsim_fX_J.trans hsimB.symm
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim_fX_B
  refine ⟨P.val * X * P.inv, ?_⟩
  rw [matrixMap_units_conj, hP]

private lemma isUpperTriangular_pow_diag {R : Type*} [Semiring R] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) R} (hM : M.IsUpperTriangular) (k : ℕ) (i : Fin m) :
    (M ^ k) i i = (M i i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih, pow_succ]
    · intro l _ hli
      rcases lt_trichotomy l i with hlt | rfl | hgt
      · rw [(hM.pow k) hlt, zero_mul]
      · exact absurd rfl hli
      · rw [hM hgt, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))

private lemma one_le_finrank_ker_of_isUpperTriangular_diag_eq_zero {K : Type*} [Field K] {m : ℕ}
    (hm : 0 < m) {M : Matrix (Fin m) (Fin m) K} (hM : M.IsUpperTriangular)
    (hdiag : ∀ i, M i i = 0) :
    1 ≤ Module.finrank K (LinearMap.ker M.mulVecLin) := by
  let e₀ : Fin m → K := Pi.single ⟨0, hm⟩ 1
  have he₀_mem : e₀ ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [hi, hdiag]
    · exact hM (Fin.lt_def.mpr hipos)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, hm⟩
    simp [e₀] at h1
  have hle : (K ∙ e₀) ≤ LinearMap.ker M.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₀_mem)
  have hdim := Submodule.finrank_mono hle
  rwa [finrank_span_singleton he₀_ne] at hdim

/-- Over an algebraically closed field `k`, for `2 ≤ n`, if `t : k` is a critical value of `f`,
then `Matrix.upperJordanBlock n t` does not lie in `Set.range (matrixMap n f)`. -/
theorem upperJordanBlock_notMem_range_matrixMap_of_isCriticalValue {n : ℕ} (hn : 2 ≤ n) (f : k[X])
    {t : k} (ht : IsCriticalValue f t) :
    Matrix.upperJordanBlock n t ∉ Set.range (matrixMap n f) := by
  rintro ⟨X', hX'⟩
  obtain ⟨q, r, u, hsum, hr, hsimX⟩ := Matrix.exists_isSimilar_jordanNormalMatrix X'
  let J := Matrix.jordanNormalMatrix r u hsum
  have hsim_fJ : Matrix.IsSimilar (matrixMap n f J) (Matrix.upperJordanBlock n t) := by
    rw [← hX']
    exact IsSimilar.matrixMap hsimX.symm f
  obtain ⟨hpow0, hker1⟩ := (Matrix.isSimilar_upperJordanBlock_iff (by omega) (matrixMap n f J) t).mp
    hsim_fJ
  let B : ∀ i : Fin q, Matrix (Fin (r i)) (Fin (r i)) k :=
    fun i ↦ matrixMap (r i) f (Matrix.upperJordanBlock (r i) (u i))
  have hfJ : matrixMap n f J = Matrix.sigmaBlockDiag r hsum B :=
    matrixMap_jordanNormalMatrix r u hsum f
  have hsub_pow :
      (matrixMap n f J - algebraMap k (Matrix (Fin n) (Fin n) k) t) ^ n =
        Matrix.sigmaBlockDiag r hsum
          (fun i ↦ (B i - algebraMap k (Matrix (Fin (r i)) (Fin (r i)) k) t) ^ n) := by
    rw [hfJ, ← Matrix.sigmaBlockDiag_algebraMap r hsum t, ← Matrix.sigmaBlockDiag_sub,
      ← Matrix.sigmaBlockDiag_pow]
    rfl
  have hu_ev (i : Fin q) : f.eval (u i) = t := by
    let z : Fin (r i) := ⟨0, hr i⟩
    have hent := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦
      M (Fin.cast hsum (finSigmaFinEquiv ⟨i, z⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i, z⟩))) hpow0
    rw [hsub_pow, Matrix.sigmaBlockDiag_apply_same, Matrix.zero_apply] at hent
    have htri_sub :
        (B i - algebraMap k (Matrix (Fin (r i)) (Fin (r i)) k) t).IsUpperTriangular := by
      rw [Matrix.algebraMap_eq_diagonal]
      exact (matrixMap_upperJordanBlock_isUpperTriangular (r i) (u i) f).sub
        (Matrix.blockTriangular_diagonal _)
    rw [isUpperTriangular_pow_diag htri_sub n z, Matrix.sub_apply] at hent
    dsimp only [B] at hent
    rw [matrixMap_upperJordanBlock_diag, Matrix.algebraMap_matrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hent
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp hent)
  have hker_ge (i : Fin q) :
      1 ≤ Module.finrank k (LinearMap.ker
        ((B i - algebraMap k (Matrix (Fin (r i)) (Fin (r i)) k) t).mulVecLin)) := by
    have htri_sub :
        (B i - algebraMap k (Matrix (Fin (r i)) (Fin (r i)) k) t).IsUpperTriangular := by
      rw [Matrix.algebraMap_eq_diagonal]
      exact (matrixMap_upperJordanBlock_isUpperTriangular (r i) (u i) f).sub
        (Matrix.blockTriangular_diagonal _)
    have hdiag0 : ∀ j : Fin (r i),
        (B i - algebraMap k (Matrix (Fin (r i)) (Fin (r i)) k) t) j j = 0 := by
      intro j
      simp [B, hu_ev i, Matrix.algebraMap_matrix_apply]
    exact one_le_finrank_ker_of_isUpperTriangular_diag_eq_zero (hr i) htri_sub hdiag0
  have hq_le : q ≤ 1 := by
    have hsum_ker :
        Module.finrank k (LinearMap.ker
          ((matrixMap n f J - algebraMap k (Matrix (Fin n) (Fin n) k) t).mulVecLin)) =
        ∑ i : Fin q, Module.finrank k (LinearMap.ker
          ((B i - algebraMap k (Matrix (Fin (r i)) (Fin (r i)) k) t).mulVecLin)) := by
      rw [hfJ, ← Matrix.sigmaBlockDiag_algebraMap r hsum t, ← Matrix.sigmaBlockDiag_sub,
        Matrix.finrank_ker_sigmaBlockDiag]
      rfl
    have hge : q ≤ ∑ i : Fin q, Module.finrank k (LinearMap.ker
        ((B i - algebraMap k (Matrix (Fin (r i)) (Fin (r i)) k) t).mulVecLin)) := by
      calc
        q = ∑ _i : Fin q, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hker_ge i
    omega
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      omega
    · exact hpos
  have hq1 : q = 1 := le_antisymm hq_le hq_pos
  subst hq1
  have hJ1 : J = Matrix.upperJordanBlock n (u 0) := Matrix.jordanNormalMatrix_fin_one r u hsum
  rw [hJ1, ← hu_ev 0] at hsim_fJ
  have hderiv_ne : (Polynomial.derivative f).eval (u 0) ≠ 0 :=
    (isSimilar_matrixMap_upperJordanBlock_iff hn (u 0) f).mp hsim_fJ
  exact hderiv_ne (isCriticalValue_iff.mp ht (u 0) (hu_ev 0))

/-- Over an algebraically closed field `k`, for any `n ≥ 2` and `f : k[X]`, the induced matrix map
`matrixMap n f` is non-surjective if and only if `f` has a critical value in `k`. -/
theorem not_surjective_matrixMap_iff_exists_isCriticalValue {n : ℕ} (hn : 2 ≤ n) (f : k[X]) :
    ¬ Function.Surjective (matrixMap n f) ↔ ∃ t : k, IsCriticalValue f t := by
  constructor
  · intro hnsurj
    by_contra hno
    push Not at hno
    apply hnsurj
    intro B
    exact mem_range_matrixMap_of_eigenvalues_not_isCriticalValue f fun lam _ ↦ hno lam
  · rintro ⟨t, ht⟩ hsurj
    exact upperJordanBlock_notMem_range_matrixMap_of_isCriticalValue hn f ht
      (hsurj (Matrix.upperJordanBlock n t))

/-- Over an algebraically closed field `k`, for any `n ≥ 2` and `f : k[X]`, `matrixMap n f` is
surjective if and only if `f` has no critical values in `k`. -/
theorem surjective_matrixMap_iff_forall_not_isCriticalValue {n : ℕ} (hn : 2 ≤ n) (f : k[X]) :
    Function.Surjective (matrixMap n f) ↔ ∀ t : k, ¬ IsCriticalValue f t := by
  rw [← not_iff_not, not_surjective_matrixMap_iff_exists_isCriticalValue hn f]
  push Not
  rfl

/-- Dimension independence of matrix-map surjectivity: over an algebraically closed field `k`,
either `matrixMap n f` is surjective for every `n ≥ 2` or `matrixMap n f` is non-surjective for
every `n ≥ 2`. -/
theorem forall_surjective_matrixMap_or_forall_not_surjective (f : k[X]) :
    (∀ n : ℕ, 2 ≤ n → Function.Surjective (matrixMap n f)) ∨
      (∀ n : ℕ, 2 ≤ n → ¬ Function.Surjective (matrixMap n f)) := by
  by_cases h : ∃ t : k, IsCriticalValue f t
  · exact Or.inr fun n hn ↦ (not_surjective_matrixMap_iff_exists_isCriticalValue hn f).mpr h
  · refine Or.inl fun n hn ↦ (surjective_matrixMap_iff_forall_not_isCriticalValue hn f).mpr ?_
    push Not at h
    exact h

/-- Over an algebraically closed field `k`, for any `m ≥ 2` and `n ≥ 2`, `matrixMap m f` is
surjective if and only if `matrixMap n f` is surjective. -/
theorem surjective_matrixMap_iff_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (f : k[X]) :
    Function.Surjective (matrixMap m f) ↔ Function.Surjective (matrixMap n f) := by
  rw [surjective_matrixMap_iff_forall_not_isCriticalValue hm f,
    surjective_matrixMap_iff_forall_not_isCriticalValue hn f]

end IsAlgClosed

end SurjectivityCriterion

/-! ### 5. Classifications for degree `1`, quadratics, and degrees `d > 2` -/

section ExamplesAndClassifications

section DegreeOne

variable {k : Type*} [Field k]

/-- Every polynomial `f : k[X]` of degree `1` over a field `k` has empty derivative zero set
`derivZeroSet f = ∅`. -/
theorem derivZeroSet_eq_empty_of_natDegree_eq_one {f : k[X]} (hf : f.natDegree = 1) :
    derivZeroSet f = ∅ := by
  have hf_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf)
  have ha : f.coeff 1 ≠ 0 := by
    rw [← hf, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  ext x
  rw [mem_derivZeroSet, Set.mem_empty_iff_false, iff_false]
  rw [hf_eq]
  simp [ha]

/-- Every polynomial `f : k[X]` of degree `1` over a field `k` has no critical values. -/
theorem not_isCriticalValue_of_natDegree_eq_one {f : k[X]} (hf : f.natDegree = 1) (t : k) :
    ¬ IsCriticalValue f t := by
  let a : k := f.coeff 1
  let b : k := f.coeff 0
  have hf_eq : f = C a * X + C b := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf)
  have ha : a ≠ 0 := by
    dsimp only [a]
    rw [← hf, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  rw [not_isCriticalValue_iff]
  refine ⟨(t - b) / a, ?_, ?_⟩
  · rw [hf_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  · rw [hf_eq]
    simp [ha]

/-- Every polynomial `f : k[X]` of degree `1` over any field `k` induces a surjective map
`matrixMap n f` on `n × n` matrices for every `n : ℕ`. -/
theorem surjective_matrixMap_of_natDegree_eq_one {f : k[X]} (hf : f.natDegree = 1) (n : ℕ) :
    Function.Surjective (matrixMap n f) := by
  let a : k := f.coeff 1
  let b : k := f.coeff 0
  have hf_eq : f = C a * X + C b := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf)
  have ha : a ≠ 0 := by
    dsimp only [a]
    rw [← hf, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  intro B
  refine ⟨a⁻¹ • (B - algebraMap k (Matrix (Fin n) (Fin n) k) b), ?_⟩
  rw [matrixMap_apply, hf_eq]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [Algebra.algebraMap_eq_smul_one a, smul_mul_assoc, one_mul, smul_smul,
    mul_inv_cancel₀ ha, one_smul, sub_add_cancel]

end DegreeOne

section Helpers

variable {k : Type*} [Field k]

private lemma two_eq_zero_iff_ringChar_eq_two : (2 : k) = 0 ↔ ringChar k = 2 := by
  constructor
  · intro h2
    have hcast : ((2 : ℕ) : k) = 0 := by exact_mod_cast h2
    have hdvd : ringChar k ∣ 2 := ringChar.dvd hcast
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exfalso
      have h0 : ((ringChar k : ℕ) : k) = 0 := ringChar.Nat.cast_ringChar
      rw [h1, Nat.cast_one] at h0
      exact one_ne_zero h0
    · exact h2'
  · intro hchar
    have h0 : ((ringChar k : ℕ) : k) = 0 := ringChar.Nat.cast_ringChar
    rw [hchar] at h0
    exact_mod_cast h0

private lemma natCast_eq_zero_iff_ringChar_dvd (m : ℕ) :
    (m : k) = 0 ↔ ringChar k ∣ m :=
  CharP.cast_eq_zero_iff k (ringChar k) m

private lemma eval_derivative_quadratic (a b c x : k) :
    (Polynomial.derivative (C a * X ^ 2 + C b * X + C c)).eval x = 2 * a * x + b := by
  simp only [map_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_mul, zero_mul,
    zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma exists_eval_eq_of_natDegree_pos [IsAlgClosed k] {f : k[X]} (hf : 0 < f.natDegree)
    (t : k) : ∃ u : k, f.eval u = t := by
  have hdeg_sub : (f - C t).natDegree = f.natDegree := by
    apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    rw [Polynomial.natDegree_C]
    exact hf
  have hdeg_ne : (f - C t).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hdeg_sub; simp at hdeg_sub; omega),
      hdeg_sub]
    exact_mod_cast hf.ne'
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (f - C t) hdeg_ne
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hu
  exact ⟨u, hu⟩

private lemma surjective_matrixMap_of_natDegree_pos_of_derivZeroSet_eq_empty [IsAlgClosed k]
    {n : ℕ} (hn : 2 ≤ n) {f : k[X]} (hf : 0 < f.natDegree) (hz : derivZeroSet f = ∅) :
    Function.Surjective (matrixMap n f) := by
  refine (surjective_matrixMap_iff_forall_not_isCriticalValue hn f).mpr fun t ↦ ?_
  rw [not_isCriticalValue_iff]
  obtain ⟨u, hu⟩ := exists_eval_eq_of_natDegree_pos hf t
  refine ⟨u, hu, ?_⟩
  intro hderiv
  have hmem : u ∈ derivZeroSet f := hderiv
  rw [hz] at hmem
  exact hmem

end Helpers

section Quadratics

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- For a quadratic polynomial `C a * X ^ 2 + C b * X + C c` (`a ≠ 0`) over an algebraically
closed field `k` with `ringChar k ≠ 2`, the derivative zero set is `{-b / (2 * a)}`, the scalar
fiber over `eval (-b / (2 * a))` is `{-b / (2 * a)}`, and the induced `n × n` matrix map is not
surjective for `2 ≤ n`. -/
theorem quadratic_derivZeroSet_and_not_surjective_of_ringChar_ne_two {n : ℕ} (hn : 2 ≤ n)
    {a : k} (b c : k) (ha : a ≠ 0) (hchar : ringChar k ≠ 2) :
    derivZeroSet (C a * X ^ 2 + C b * X + C c) = {-b / (2 * a)} ∧
      (fun x : k ↦ (C a * X ^ 2 + C b * X + C c).eval x) ⁻¹'
        {(C a * X ^ 2 + C b * X + C c).eval (-b / (2 * a))} = {-b / (2 * a)} ∧
      ¬ Function.Surjective (matrixMap n (C a * X ^ 2 + C b * X + C c)) := by
  let f : k[X] := C a * X ^ 2 + C b * X + C c
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (two_eq_zero_iff_ringChar_eq_two.mp h0)
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have hz : derivZeroSet f = {-b / (2 * a)} := by
    ext x
    rw [mem_derivZeroSet, Set.mem_singleton_iff, eval_derivative_quadratic]
    constructor
    · intro hx
      have hx' : x * (2 * a) = -b := by linear_combination hx
      exact (eq_div_iff h2a).mpr hx'
    · rintro rfl
      field_simp [h2a]
      ring
  have hfib : (fun x : k ↦ f.eval x) ⁻¹' {f.eval (-b / (2 * a))} = {-b / (2 * a)} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    constructor
    · intro hx
      have hsq : a * (x - (-b / (2 * a))) ^ 2 = 0 := by
        have hdiff :
            a * (x - (-b / (2 * a))) ^ 2 =
              (a * x ^ 2 + b * x + c) -
                (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) := by
          field_simp [h2a]
          ring
        rw [hdiff, hx, sub_self]
      have hsub0 : x - (-b / (2 * a)) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left ha)
      exact sub_eq_zero.mp hsub0
    · rintro rfl
      rfl
  refine ⟨hz, hfib, ?_⟩
  refine (not_surjective_matrixMap_iff_exists_isCriticalValue hn f).mpr
    ⟨f.eval (-b / (2 * a)), ?_⟩
  rw [isCriticalValue_def, hfib, hz]

/-- For a polynomial `C a * X ^ 2 + C b * X + C c` over an algebraically closed field `k` with
`ringChar k = 2` and `b = 0`, the derivative zero set is `Set.univ` and the induced `n × n` matrix
map is not surjective for `2 ≤ n`. -/
theorem quadratic_derivZeroSet_and_not_surjective_of_ringChar_eq_two {n : ℕ} (hn : 2 ≤ n)
    (a : k) {b : k} (c : k) (hchar : ringChar k = 2) (hb : b = 0) :
    derivZeroSet (C a * X ^ 2 + C b * X + C c) = Set.univ ∧
      ¬ Function.Surjective (matrixMap n (C a * X ^ 2 + C b * X + C c)) := by
  let f : k[X] := C a * X ^ 2 + C b * X + C c
  have h2 : (2 : k) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr hchar
  have hz : derivZeroSet f = Set.univ := by
    ext x
    rw [mem_derivZeroSet, eval_derivative_quadratic, h2, hb]
    simp
  refine ⟨hz, (not_surjective_matrixMap_iff_exists_isCriticalValue hn f).mpr ⟨c, ?_⟩⟩
  rw [isCriticalValue_def, hz]
  exact Set.subset_univ _

/-- For a quadratic polynomial `C a * X ^ 2 + C b * X + C c` (`a ≠ 0`) over an algebraically
closed field `k` with `ringChar k = 2` and `b ≠ 0`, the derivative zero set is `∅` and the induced
`n × n` matrix map is surjective for `2 ≤ n`. -/
theorem quadratic_derivZeroSet_and_surjective_of_ringChar_eq_two {n : ℕ} (hn : 2 ≤ n)
    {a b : k} (c : k) (ha : a ≠ 0) (hchar : ringChar k = 2) (hb : b ≠ 0) :
    derivZeroSet (C a * X ^ 2 + C b * X + C c) = ∅ ∧
      Function.Surjective (matrixMap n (C a * X ^ 2 + C b * X + C c)) := by
  let f : k[X] := C a * X ^ 2 + C b * X + C c
  have h2 : (2 : k) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr hchar
  have hz : derivZeroSet f = ∅ := by
    ext x
    rw [mem_derivZeroSet, eval_derivative_quadratic, h2]
    simp [hb]
  have hdeg : 0 < f.natDegree := by
    dsimp only [f]
    rw [Polynomial.natDegree_quadratic ha]
    decide
  exact ⟨hz, surjective_matrixMap_of_natDegree_pos_of_derivZeroSet_eq_empty hn hdeg hz⟩

/-- Complete characterization of surjectivity for quadratic polynomials
`C a * X ^ 2 + C b * X + C c` (`a ≠ 0`) on `n × n` matrices (`2 ≤ n`) over an algebraically closed
field `k`: the induced matrix map is surjective if and only if `ringChar k = 2` and `b ≠ 0`. -/
theorem surjective_matrixMap_quadratic_iff {n : ℕ} (hn : 2 ≤ n) {a b c : k} (ha : a ≠ 0) :
    Function.Surjective (matrixMap n (C a * X ^ 2 + C b * X + C c)) ↔
      ringChar k = 2 ∧ b ≠ 0 := by
  by_cases hchar : ringChar k = 2
  · by_cases hb : b = 0
    · have hns :=
        (quadratic_derivZeroSet_and_not_surjective_of_ringChar_eq_two hn a c hchar hb).2
      exact ⟨fun h ↦ absurd h hns, fun h ↦ absurd hb h.2⟩
    · have hs :=
        (quadratic_derivZeroSet_and_surjective_of_ringChar_eq_two hn c ha hchar hb).2
      exact ⟨fun _ ↦ ⟨hchar, hb⟩, fun _ ↦ hs⟩
  · have hns :=
      (quadratic_derivZeroSet_and_not_surjective_of_ringChar_ne_two hn b c ha hchar).2.2
    exact ⟨fun h ↦ absurd h hns, fun h ↦ absurd h.1 hchar⟩

end Quadratics

section HigherDegree

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- For `2 < d`, `2 ≤ n`, and `(d : k) = 0` over an algebraically closed field `k`, the polynomial
`X ^ d + X : k[X]` has degree `d`, empty derivative zero set, and induces a surjective map on
`n × n` matrices. -/
theorem natDegree_and_surjective_matrixMap_pow_add_X {d n : ℕ} (hd : 2 < d) (hn : 2 ≤ n)
    (hd0 : (d : k) = 0) :
    (X ^ d + X : k[X]).natDegree = d ∧
      derivZeroSet (X ^ d + X : k[X]) = ∅ ∧
      Function.Surjective (matrixMap n (X ^ d + X : k[X])) := by
  have hdeg : (X ^ d + X : k[X]).natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
  have hz : derivZeroSet (X ^ d + X : k[X]) = ∅ := by
    ext x
    rw [mem_derivZeroSet, Set.mem_empty_iff_false, iff_false]
    simp [Polynomial.derivative_X_pow, hd0]
  refine ⟨hdeg, hz,
    surjective_matrixMap_of_natDegree_pos_of_derivZeroSet_eq_empty hn (by omega) hz⟩

/-- Specialization of `natDegree_and_surjective_matrixMap_pow_add_X` when `ringChar k ∣ d`. -/
theorem surjective_matrixMap_pow_add_X_of_ringChar_dvd {d n : ℕ} (hd : 2 < d) (hn : 2 ≤ n)
    (hdvd : ringChar k ∣ d) :
    (X ^ d + X : k[X]).natDegree = d ∧
      derivZeroSet (X ^ d + X : k[X]) = ∅ ∧
      Function.Surjective (matrixMap n (X ^ d + X : k[X])) :=
  natDegree_and_surjective_matrixMap_pow_add_X hd hn
    ((natCast_eq_zero_iff_ringChar_dvd d).mpr hdvd)

/-- For `2 < d`, `2 ≤ n`, `(d : k) ≠ 0`, and `((d - 1 : ℕ) : k) = 0` over an algebraically closed
field `k`, the polynomial `X ^ d + X ^ (d - 1) : k[X]` has degree `d`, derivative zero set `{0}`,
and induces a surjective map on `n × n` matrices. -/
theorem natDegree_and_surjective_matrixMap_pow_add_pow_sub_one {d n : ℕ} (hd : 2 < d)
    (hn : 2 ≤ n) (hd0 : (d : k) ≠ 0) (hd1 : ((d - 1 : ℕ) : k) = 0) :
    (X ^ d + X ^ (d - 1) : k[X]).natDegree = d ∧
      derivZeroSet (X ^ d + X ^ (d - 1) : k[X]) = {0} ∧
      Function.Surjective (matrixMap n (X ^ d + X ^ (d - 1) : k[X])) := by
  let f : k[X] := X ^ d + X ^ (d - 1)
  have hdeg : f.natDegree = d := by
    dsimp only [f]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
      omega
  have hz : derivZeroSet f = {0} := by
    ext x
    rw [mem_derivZeroSet, Set.mem_singleton_iff]
    dsimp only [f]
    simp only [map_add, Polynomial.derivative_X_pow, hd1, map_zero, zero_mul, add_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_eq_zero, hd0, false_or]
    exact pow_eq_zero_iff (by omega)
  refine ⟨hdeg, hz, (surjective_matrixMap_iff_forall_not_isCriticalValue hn f).mpr fun t ↦ ?_⟩
  rw [not_isCriticalValue_iff]
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨-1, ?_, ?_⟩
    · dsimp only [f]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
      have hpow_neg1 : (-1 : k) ^ d = -((-1 : k) ^ (d - 1)) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow_neg1, neg_add_cancel]
    · intro hmem
      have h0 : (-1 : k) = 0 := by
        have hm : (-1 : k) ∈ derivZeroSet f := hmem
        rwa [hz, Set.mem_singleton_iff] at hm
      exact one_ne_zero (neg_eq_zero.mp h0)
  · obtain ⟨u, hu⟩ := exists_eval_eq_of_natDegree_pos (f := f) (by rw [hdeg]; omega) t
    refine ⟨u, hu, ?_⟩
    intro hmem
    have hu0 : u = 0 := by
      have hm : u ∈ derivZeroSet f := hmem
      rwa [hz, Set.mem_singleton_iff] at hm
    subst hu0
    have hf0 : f.eval 0 = 0 := by
      dsimp only [f]
      simp [zero_pow (show d ≠ 0 by omega), zero_pow (show d - 1 ≠ 0 by omega)]
    exact ht0 (hu.symm.trans hf0)

/-- Specialization of `natDegree_and_surjective_matrixMap_pow_add_pow_sub_one` when
`¬ ringChar k ∣ d` and `ringChar k ∣ d - 1`. -/
theorem surjective_matrixMap_pow_add_pow_sub_one_of_ringChar_dvd {d n : ℕ} (hd : 2 < d)
    (hn : 2 ≤ n) (hndvd : ¬ ringChar k ∣ d) (hdvd1 : ringChar k ∣ d - 1) :
    (X ^ d + X ^ (d - 1) : k[X]).natDegree = d ∧
      derivZeroSet (X ^ d + X ^ (d - 1) : k[X]) = {0} ∧
      Function.Surjective (matrixMap n (X ^ d + X ^ (d - 1) : k[X])) :=
  natDegree_and_surjective_matrixMap_pow_add_pow_sub_one hd hn
    (fun h0 ↦ hndvd ((natCast_eq_zero_iff_ringChar_dvd d).mp h0))
    ((natCast_eq_zero_iff_ringChar_dvd (d - 1)).mpr hdvd1)

private lemma eval_second_deriv_eq_zero_of_three_le_rootMultiplicity {R : Type*} [CommRing R]
    {h : R[X]} {z : R} (hdvd : (X - C z) ^ 3 ∣ h) :
    (Polynomial.derivative (Polynomial.derivative h)).eval z = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  let r : R[X] := q + q + q + (X - C z) * Polynomial.derivative q
  have h1 : Polynomial.derivative ((X - C z) ^ 3 * q) = (X - C z) ^ 2 * r := by
    have hpow : (X - C z : R[X]) ^ 3 = (X - C z) * ((X - C z) * (X - C z)) := by ring
    rw [hpow]
    simp only [r, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero]
    ring
  rw [h1]
  have h2 :
      Polynomial.derivative ((X - C z) ^ 2 * r) =
        (X - C z) * (r + r + (X - C z) * Polynomial.derivative r) := by
    have hpow2 : (X - C z : R[X]) ^ 2 = (X - C z) * (X - C z) := sq (X - C z)
    rw [hpow2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero]
    ring
  rw [h2]
  simp

/-- For `2 < d`, `2 ≤ n`, `(d : k) ≠ 0`, and `((d - 1 : ℕ) : k) ≠ 0` over an algebraically closed
field `k` (covering both characteristic zero and prime characteristic `p` coprime to `d * (d - 1)`),
the polynomial `X ^ d - C (d : k) * X : k[X]` has degree `d` and induces a surjective map on
`n × n` matrices. -/
theorem natDegree_and_surjective_matrixMap_pow_sub_mul_X {d n : ℕ} (hd : 2 < d) (hn : 2 ≤ n)
    (hd0 : (d : k) ≠ 0) (hd1 : ((d - 1 : ℕ) : k) ≠ 0) :
    (X ^ d - C (d : k) * X : k[X]).natDegree = d ∧
      Function.Surjective (matrixMap n (X ^ d - C (d : k) * X : k[X])) := by
  classical
  let f : k[X] := X ^ d - C (d : k) * X
  have hdeg : f.natDegree = d := by
    dsimp only [f]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · have hle : (C (d : k) * X : k[X]).natDegree ≤ 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        simp
      rw [Polynomial.natDegree_X_pow]
      omega
  refine ⟨hdeg, (surjective_matrixMap_iff_forall_not_isCriticalValue hn f).mpr fun t ht ↦ ?_⟩
  let h : k[X] := f - C t
  have hh_deg : h.natDegree = d := by
    dsimp only [h]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hdeg
    · rw [Polynomial.natDegree_C, hdeg]
      omega
  have hh_ne : h ≠ 0 := by
    intro hh0
    rw [hh0, Polynomial.natDegree_zero] at hh_deg
    omega
  have hderiv_f : Polynomial.derivative f = C (d : k) * X ^ (d - 1) - C (d : k) := by
    dsimp only [f]
    simp [Polynomial.derivative_X_pow]
  have hderiv_h : Polynomial.derivative h = Polynomial.derivative f := by
    dsimp only [h]
    simp
  have hroot_prop {z : k} (hz : z ∈ h.roots) :
      f.eval z = t ∧ z ^ (d - 1) = 1 ∧ z ≠ 0 ∧ h.rootMultiplicity z ≤ 2 := by
    have hisRoot : h.eval z = 0 := (Polynomial.mem_roots hh_ne).mp hz
    have hfz : f.eval z = t := by
      dsimp only [h] at hisRoot
      rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hisRoot
      exact hisRoot
    have hdfz : (Polynomial.derivative f).eval z = 0 := isCriticalValue_iff.mp ht z hfz
    have hzd1 : z ^ (d - 1) = 1 := by
      rw [hderiv_f, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hdfz
      have hsub : (d : k) * (z ^ (d - 1) - 1) = 0 := by linear_combination hdfz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hd0)
    have hzne : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hzd1
      exact zero_ne_one hzd1
    have hmult : h.rootMultiplicity z ≤ 2 := by
      by_contra hlt
      have h3 : 3 ≤ h.rootMultiplicity z := by omega
      have hdvd3 : (X - C z) ^ 3 ∣ h :=
        dvd_trans (pow_dvd_pow (X - C z) h3) (Polynomial.pow_rootMultiplicity_dvd h z)
      have hdd0 := eval_second_deriv_eq_zero_of_three_le_rootMultiplicity hdvd3
      rw [hderiv_h, hderiv_f] at hdd0
      simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_mul, zero_mul, zero_add, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at hdd0
      have hdd_ne : (d : k) * (((d - 1 : ℕ) : k) * z ^ (d - 1 - 1)) ≠ 0 :=
        mul_ne_zero hd0 (mul_ne_zero hd1 (pow_ne_zero _ hzne))
      exact hdd_ne hdd0
    exact ⟨hfz, hzd1, hzne, hmult⟩
  have hcard_roots : h.roots.card = d := by
    rw [← hh_deg]
    exact (IsAlgClosed.splits h).natDegree_eq_card_roots.symm
  have hsum_mult : ∑ z ∈ h.roots.toFinset, h.rootMultiplicity z = d := by
    rw [← hcard_roots]
    simp_rw [← Polynomial.count_roots]
    exact Multiset.toFinset_sum_count_eq h.roots
  have htwo_lt : 1 < h.roots.toFinset.card := by
    by_contra hle1
    have hle : d ≤ 2 * h.roots.toFinset.card := by
      rw [← hsum_mult]
      calc
        ∑ z ∈ h.roots.toFinset, h.rootMultiplicity z ≤ ∑ _z ∈ h.roots.toFinset, 2 :=
          Finset.sum_le_sum fun z hz ↦ (hroot_prop (Multiset.mem_toFinset.mp hz)).2.2.2
        _ = 2 * h.roots.toFinset.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨zr, zs, hzr, hzs, hne_rs⟩ := Finset.one_lt_card_iff.mp htwo_lt
  obtain ⟨hf_zr, hpow_zr, -, -⟩ := hroot_prop (Multiset.mem_toFinset.mp hzr)
  obtain ⟨hf_zs, hpow_zs, -, -⟩ := hroot_prop (Multiset.mem_toFinset.mp hzs)
  have hval_eq (z : k) (hz_pow : z ^ (d - 1) = 1) : f.eval z = (1 - (d : k)) * z := by
    dsimp only [f]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hd_eq : d = (d - 1) + 1 := by omega
    rw [hd_eq, pow_succ, hz_pow, one_mul]
    ring
  have hlin : (1 - (d : k)) * (zr - zs) = 0 := by
    have heq : (1 - (d : k)) * zr = (1 - (d : k)) * zs := by
      rw [← hval_eq zr hpow_zr, ← hval_eq zs hpow_zs, hf_zr, hf_zs]
    linear_combination heq
  have h1d_ne : 1 - (d : k) ≠ 0 := by
    intro h0
    have hd_one : (d : k) = 1 := (sub_eq_zero.mp h0).symm
    apply hd1
    rw [Nat.cast_sub (by omega : 1 ≤ d), hd_one, Nat.cast_one, sub_self]
  exact hne_rs (sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left h1d_ne))

/-- Specialization of `natDegree_and_surjective_matrixMap_pow_sub_mul_X` when `ringChar k` is prime
and coprime to `d * (d - 1)`. -/
theorem surjective_matrixMap_pow_sub_mul_X_of_coprime_ringChar {d n : ℕ} (hd : 2 < d)
    (hn : 2 ≤ n) (hp : (ringChar k).Prime) (hcop : Nat.Coprime (ringChar k) (d * (d - 1))) :
    (X ^ d - C (d : k) * X : k[X]).natDegree = d ∧
      Function.Surjective (matrixMap n (X ^ d - C (d : k) * X : k[X])) := by
  have hcop_d : Nat.Coprime (ringChar k) d := hcop.coprime_mul_right_right
  have hcop_d1 : Nat.Coprime (ringChar k) (d - 1) := hcop.coprime_mul_left_right
  have hd0 : (d : k) ≠ 0 := by
    intro h0
    have hdvd := (natCast_eq_zero_iff_ringChar_dvd d).mp h0
    exact hp.not_dvd_one (hcop_d.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hd1 : ((d - 1 : ℕ) : k) ≠ 0 := by
    intro h0
    have hdvd := (natCast_eq_zero_iff_ringChar_dvd (d - 1)).mp h0
    exact hp.not_dvd_one (hcop_d1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  exact natDegree_and_surjective_matrixMap_pow_sub_mul_X hd hn hd0 hd1

/-- Over any algebraically closed field `k`, for every `d > 2` and `n ≥ 2`, there exists a
polynomial `f : k[X]` of degree `d` such that `matrixMap n f` is surjective. -/
theorem exists_natDegree_eq_and_surjective_matrixMap {d n : ℕ} (hd : 2 < d) (hn : 2 ≤ n) :
    ∃ f : k[X], f.natDegree = d ∧ Function.Surjective (matrixMap n f) := by
  by_cases hd0 : (d : k) = 0
  · obtain ⟨hdeg, -, hsurj⟩ := natDegree_and_surjective_matrixMap_pow_add_X hd hn hd0
    exact ⟨X ^ d + X, hdeg, hsurj⟩
  · by_cases hd1 : ((d - 1 : ℕ) : k) = 0
    · obtain ⟨hdeg, -, hsurj⟩ :=
        natDegree_and_surjective_matrixMap_pow_add_pow_sub_one hd hn hd0 hd1
      exact ⟨X ^ d + X ^ (d - 1), hdeg, hsurj⟩
    · exact ⟨X ^ d - C (d : k) * X,
        natDegree_and_surjective_matrixMap_pow_sub_mul_X hd hn hd0 hd1⟩

end HigherDegree

end ExamplesAndClassifications

/-! ### 6. Concrete witnesses over `ℂ` and `AlgebraicClosure (ZMod 2)` -/

section ConcreteWitnesses

/-- Over `ℂ` (characteristic zero), `(X ^ 3 - 3 * X : ℂ[X])` induces a surjective map on `3 × 3`
complex matrices. -/
theorem surjective_matrixMap_pow_three_sub_three_mul_X_complex :
    Function.Surjective (matrixMap 3 (X ^ 3 - 3 * X : ℂ[X])) := by
  have hpoly : (X ^ 3 - 3 * X : ℂ[X]) = X ^ 3 - C ((3 : ℕ) : ℂ) * X := by
    rw [Nat.cast_ofNat, map_ofNat]
  rw [hpoly]
  exact (natDegree_and_surjective_matrixMap_pow_sub_mul_X (k := ℂ) (d := 3) (n := 3)
    (by decide) (by decide) (by norm_num) (by norm_num)).2

/-- Over `ℂ` (characteristic zero), `(X ^ 2 : ℂ[X])` does not induce a surjective map on `2 × 2`
complex matrices. -/
theorem not_surjective_matrixMap_sq_complex :
    ¬ Function.Surjective (matrixMap 2 (X ^ 2 : ℂ[X])) := by
  have hpoly : (X ^ 2 : ℂ[X]) = C 1 * X ^ 2 + C 0 * X + C 0 := by simp
  rw [hpoly, surjective_matrixMap_quadratic_iff (k := ℂ) (n := 2) (by decide) one_ne_zero]
  simp

/-- Over `AlgebraicClosure (ZMod 2)` (characteristic `2`),
`(X ^ 2 + X : (AlgebraicClosure (ZMod 2))[X])` induces a surjective map on `2 × 2` matrices. -/
theorem surjective_matrixMap_sq_add_X_algClosure_zmod_two :
    Function.Surjective (matrixMap 2 (X ^ 2 + X : (AlgebraicClosure (ZMod 2))[X])) := by
  have hpoly :
      (X ^ 2 + X : (AlgebraicClosure (ZMod 2))[X]) = C 1 * X ^ 2 + C 1 * X + C 0 := by
    simp
  have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
    have hz2 : (2 : ZMod 2) = 0 := by decide
    have hmap := map_ofNat (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) 2
    rw [hz2, map_zero] at hmap
    exact hmap.symm
  have hchar : ringChar (AlgebraicClosure (ZMod 2)) = 2 :=
    two_eq_zero_iff_ringChar_eq_two.mp h2
  rw [hpoly, surjective_matrixMap_quadratic_iff (n := 2) (by decide) one_ne_zero]
  exact ⟨hchar, one_ne_zero⟩

/-- Over `AlgebraicClosure (ZMod 2)` (characteristic `2`),
`(X ^ 2 + 1 : (AlgebraicClosure (ZMod 2))[X])` does not induce a surjective map on `2 × 2`
matrices. -/
theorem not_surjective_matrixMap_sq_add_one_algClosure_zmod_two :
    ¬ Function.Surjective (matrixMap 2 (X ^ 2 + 1 : (AlgebraicClosure (ZMod 2))[X])) := by
  have hpoly :
      (X ^ 2 + 1 : (AlgebraicClosure (ZMod 2))[X]) = C 1 * X ^ 2 + C 0 * X + C 1 := by
    simp
  rw [hpoly, surjective_matrixMap_quadratic_iff (n := 2) (by decide) one_ne_zero]
  simp

end ConcreteWitnesses

end Papers.arxiv_1503_04209
