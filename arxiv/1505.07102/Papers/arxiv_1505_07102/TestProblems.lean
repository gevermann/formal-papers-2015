module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Farooq and Abdellah Salhi,
   "A New Lanczos-type Algorithm for Systems of Linear Equations", arXiv:1505.07102 (v1),
   https://arxiv.org/abs/1505.07102 (Journal of Prime Research in Mathematics 10 (2015),
   106-121). Original paper copyright (c) 2015 Muhammad Farooq and Abdellah Salhi, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Benchmark Linear Systems: Convection-Diffusion and Hilbert Test Suites

This module formalizes the two benchmark families of linear systems $A x = b$ studied in
Sections 4.1 and 4.2 of Muhammad Farooq and Abdellah Salhi, *A New Lanczos-type Algorithm for
Systems of Linear Equations* (`arXiv:1505.07102v1`), establishing their symmetry criteria,
quadratic-form coercivity, positive definiteness, and unconditional nonsingularity:

1. **Prescribed unit solution and right-hand side**:
   `onesVec n` represents $x = (1, \dots, 1)^T \in \mathbb{R}^n$, and `testProblemRhs A`
   represents $b = A x$, with exact residual vanishing at `onesVec n` and solution uniqueness
   (`linearResidual_testProblemRhs_eq_zero_iff`) whenever `IsUnit A`.
2. **5-point convection-diffusion discretization matrices (Section 4.1)**:
   - `convDiffBlock p δ`: the $p \times p$ tridiagonal block $B(\delta)$ with diagonal $4$,
     superdiagonal $-1 + \delta$, and subdiagonal $-1 - \delta$. Its transpose negates $\delta$, it
     is symmetric for $p \ge 2$ if and only if $\delta = 0$, and its quadratic form satisfies the
     $\delta$-independent coercivity bound
     $2 \sum_i v_i^2 \le v^T B(\delta) v$ (`two_mul_sum_sq_le_dotProduct_convDiffBlock`),
     yielding positive definiteness at $\delta = 0$ and invertibility for all $p$ and $\delta$.
   - `convDiffGridMatrix m p δ`, `convDiffMatrix m p δ`, and the $p = 10$ specialization
     `paperConvDiffMatrix m δ`: the $m \times m$ block-tridiagonal system matrix $A(\delta)$ with
     diagonal blocks $B(\delta)$ and adjacent off-diagonal blocks $-I_p$. We characterize symmetry
     ($\delta = 0$ when $m \ge 1$ and $p \ge 2$), prove strict quadratic positivity
     $v^T A(\delta) v > 0$ for every nonzero $v$, and deduce `PosDef` at $\delta = 0$ and `IsUnit`
     for all $m, p \in \mathbb{N}$ and all $\delta \in \mathbb{R}$.
3. **Hilbert benchmark matrices (Section 4.2)**:
   Building on `Matrix.hilbertMatrix` from `PaperLib.LinearAlgebra.Determinant.Cauchy`, we
   establish symmetry, Hermitianness, the $L^2([0, 1])$ polynomial-integral representation giving
   strict positivity $v^T H_n v > 0$ (`dotProduct_hilbertMatrix_mulVec_pos`), positive
   definiteness (`posDef_hilbertMatrix`), and strict determinant positivity
   (`det_hilbertMatrix_pos`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_1505_07102`:

- `onesVec`, `onesVec_ne_zero`, `norm_onesVec_sq`, `norm_onesVec`
- `testProblemRhs`, `linearResidual_testProblemRhs_onesVec`,
  `linearResidual_testProblemRhs_eq_zero_iff`,
  `eq_onesVec_of_linearResidual_testProblemRhs_eq_zero`
- `convDiffBlock`, `transpose_convDiffBlock`, `isSymm_convDiffBlock_iff`,
  `two_mul_sum_sq_le_dotProduct_convDiffBlock`, `dotProduct_convDiffBlock_mulVec_pos`,
  `posDef_convDiffBlock_zero`, `isUnit_convDiffBlock`
- `convDiffGridMatrix`, `convDiffMatrix`, `paperConvDiffMatrix`, `convDiffMatrix_one_left`,
  `transpose_convDiffMatrix`, `isSymm_convDiffMatrix_iff`,
  `dotProduct_convDiffMatrix_mulVec_pos`, `posDef_convDiffMatrix_zero`, `isUnit_convDiffMatrix`,
  `isUnit_paperConvDiffMatrix`
- `hilbertMatrix_real_apply`, `isSymm_hilbertMatrix`, `isHermitian_hilbertMatrix`,
  `dotProduct_hilbertMatrix_mulVec_pos`, `posDef_hilbertMatrix`, `det_hilbertMatrix_pos`

## Source correspondence

- `08-Farooq.tex` (`arXiv:1505.07102v1`):
  - Section 4.1 ("Test problems I", lines 503–523; Tables 1–2):
    `onesVec`, `testProblemRhs`, `convDiffBlock`, `convDiffGridMatrix`, `convDiffMatrix`,
    `paperConvDiffMatrix`, `isSymm_convDiffMatrix_iff`, `posDef_convDiffMatrix_zero`,
    `isUnit_convDiffMatrix`, `isUnit_paperConvDiffMatrix`.
  - Section 4.2 ("Test problems II", line 582; Table 3):
    `Matrix.hilbertMatrix` (re-exported from `PaperLib.LinearAlgebra.Determinant.Cauchy` together
    with `Matrix.det_hilbertMatrix`, `Matrix.det_hilbertMatrix_ne_zero`, and
    `Matrix.isUnit_hilbertMatrix`), `hilbertMatrix_real_apply`, `isSymm_hilbertMatrix`,
    `isHermitian_hilbertMatrix`, `posDef_hilbertMatrix`, `det_hilbertMatrix_pos`.
-/

public section

open Matrix EuclideanSpace
open scoped BigOperators Polynomial

namespace Papers.arxiv_1505_07102

/-! ### Part A: Unit target solution vector and benchmark right-hand side -/

/-- The all-ones vector $x = (1, \dots, 1)^T$ in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (n : ℕ) :
    onesVec n = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl

/-- Underlying coordinate function of `onesVec`. -/
theorem ofLp_onesVec (n : ℕ) :
    (onesVec n).ofLp = fun _ ↦ (1 : ℝ) := by rfl

/-- Every coordinate of `onesVec n` equals $1$. -/
@[simp, grind =]
theorem ofLp_onesVec_apply (n : ℕ) (i : Fin n) :
    (onesVec n).ofLp i = 1 := by rfl

/-- In dimension zero, `onesVec 0` is the zero vector. -/
@[simp, grind =]
theorem onesVec_zero : onesVec 0 = 0 := by
  ext i
  exact Fin.elim0 i

/-- In positive dimension `[NeZero n]`, the all-ones Euclidean vector `onesVec n` is nonzero. -/
theorem onesVec_ne_zero (n : ℕ) [NeZero n] : onesVec n ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, NeZero.pos n⟩) h
  norm_num at h0

/-- The squared Euclidean norm of `onesVec n` equals $n$. -/
theorem norm_onesVec_sq (n : ℕ) : ‖onesVec n‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- The Euclidean norm of `onesVec n` equals $\sqrt{n}$. -/
theorem norm_onesVec (n : ℕ) : ‖onesVec n‖ = √(n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_onesVec_sq]

/-- The benchmark right-hand side $b = A x$ associated with a square matrix `A` and the prescribed
unit solution vector $x = (1, \dots, 1)^T$ (`onesVec n`). -/
noncomputable def testProblemRhs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin (onesVec n)

/-- Definitional expansion of `testProblemRhs`. -/
theorem testProblemRhs_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    testProblemRhs A = A.toEuclideanLin (onesVec n) := by rfl

/-- Underlying coordinate vector of `testProblemRhs`. -/
theorem ofLp_testProblemRhs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (testProblemRhs A).ofLp = A *ᵥ fun _ ↦ (1 : ℝ) := by rfl

/-- The $i$-th coordinate of `testProblemRhs A` is the $i$-th row sum $\sum_j A_{i j}$. -/
@[simp, grind =]
theorem ofLp_testProblemRhs_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (testProblemRhs A).ofLp i = ∑ j : Fin n, A i j := by
  simp [ofLp_testProblemRhs, mulVec, dotProduct]

/-- The linear residual of `testProblemRhs A` at the target solution `onesVec n` vanishes. -/
@[simp, grind =]
theorem linearResidual_testProblemRhs_onesVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.linearResidual (testProblemRhs A) (onesVec n) = 0 := by
  rw [testProblemRhs_def, linearResidual_self]

/-- For an invertible matrix `A`, the linear residual against `testProblemRhs A` vanishes at `x`
if and only if `x = onesVec n`. -/
theorem linearResidual_testProblemRhs_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (x : EuclideanSpace ℝ (Fin n)) :
    A.linearResidual (testProblemRhs A) x = 0 ↔ x = onesVec n := by
  rw [linearResidual_eq_zero_iff, testProblemRhs_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmv : A *ᵥ x.ofLp = A *ᵥ (onesVec n).ofLp := congrArg WithLp.ofLp h
  exact WithLp.ofLp_injective 2 (mulVec_injective_of_isUnit hA hmv)

/-- For an invertible matrix `A`, any vector `x` with zero residual against `testProblemRhs A`
equals `onesVec n`. -/
theorem eq_onesVec_of_linearResidual_testProblemRhs_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.linearResidual (testProblemRhs A) x = 0) :
    x = onesVec n :=
  (linearResidual_testProblemRhs_eq_zero_iff hA x).mp hx

/-! ### Private 1D tridiagonal chain sum-of-squares helper -/

private def adjChainSum (q : ℕ) (u : Fin q → ℝ) : ℝ :=
  ∑ i : Fin q, ∑ j : Fin q,
    if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then u i * u j else 0

private lemma two_mul_sum_sq_sub_adjChainSum_succ (k : ℕ) (u : Fin (k + 1) → ℝ) :
    2 * ∑ i : Fin (k + 1), (u i) ^ 2 - adjChainSum (k + 1) u =
      (u 0) ^ 2 + (u (Fin.last k)) ^ 2 +
        ∑ i : Fin k, (u i.castSucc - u i.succ) ^ 2 := by
  induction k with
  | zero =>
    have hadj0 : adjChainSum 1 u = 0 := by simp [adjChainSum]
    rw [hadj0, Fin.sum_univ_one]
    simp only [Fin.last_zero, Finset.univ_eq_empty, Finset.sum_empty]
    ring
  | succ k ih =>
    let u' : Fin (k + 1) → ℝ := fun i ↦ u i.castSucc
    have hsq : ∑ i : Fin (k + 2), (u i) ^ 2 =
        (∑ i : Fin (k + 1), (u' i) ^ 2) + (u (Fin.last (k + 1))) ^ 2 :=
      Fin.sum_univ_castSucc _
    have hadj : adjChainSum (k + 2) u =
        adjChainSum (k + 1) u' + 2 * (u (Fin.last k).castSucc * u (Fin.last (k + 1))) := by
      have hexp : adjChainSum (k + 2) u =
          ((∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
              if (i.castSucc : ℕ) + 1 = (j.castSucc : ℕ) ∨
                  (j.castSucc : ℕ) + 1 = (i.castSucc : ℕ)
              then u i.castSucc * u j.castSucc else 0) +
            ∑ i : Fin (k + 1),
              if (i.castSucc : ℕ) + 1 = (Fin.last (k + 1) : ℕ) ∨
                  (Fin.last (k + 1) : ℕ) + 1 = (i.castSucc : ℕ)
              then u i.castSucc * u (Fin.last (k + 1)) else 0) +
          ((∑ j : Fin (k + 1),
              if (Fin.last (k + 1) : ℕ) + 1 = (j.castSucc : ℕ) ∨
                  (j.castSucc : ℕ) + 1 = (Fin.last (k + 1) : ℕ)
              then u (Fin.last (k + 1)) * u j.castSucc else 0) +
            if (Fin.last (k + 1) : ℕ) + 1 = (Fin.last (k + 1) : ℕ) ∨
                (Fin.last (k + 1) : ℕ) + 1 = (Fin.last (k + 1) : ℕ)
            then u (Fin.last (k + 1)) * u (Fin.last (k + 1)) else 0) := by
        unfold adjChainSum
        rw [Fin.sum_univ_castSucc]
        congr 1
        · rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_castSucc _
        · exact Fin.sum_univ_castSucc _
      have hlast_right :
          (∑ i : Fin (k + 1),
            if (i.castSucc : ℕ) + 1 = (Fin.last (k + 1) : ℕ) ∨
                (Fin.last (k + 1) : ℕ) + 1 = (i.castSucc : ℕ)
            then u i.castSucc * u (Fin.last (k + 1)) else 0) =
            u (Fin.last k).castSucc * u (Fin.last (k + 1)) := by
        have hcond : ∀ i : Fin (k + 1),
            ((i.castSucc : ℕ) + 1 = (Fin.last (k + 1) : ℕ) ∨
              (Fin.last (k + 1) : ℕ) + 1 = (i.castSucc : ℕ)) ↔ i = Fin.last k := by
          intro i
          rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_last]
          omega
        simp_rw [hcond]
        simp
      have hlast_left :
          (∑ j : Fin (k + 1),
            if (Fin.last (k + 1) : ℕ) + 1 = (j.castSucc : ℕ) ∨
                (j.castSucc : ℕ) + 1 = (Fin.last (k + 1) : ℕ)
            then u (Fin.last (k + 1)) * u j.castSucc else 0) =
            u (Fin.last (k + 1)) * u (Fin.last k).castSucc := by
        have hcond : ∀ j : Fin (k + 1),
            ((Fin.last (k + 1) : ℕ) + 1 = (j.castSucc : ℕ) ∨
              (j.castSucc : ℕ) + 1 = (Fin.last (k + 1) : ℕ)) ↔ j = Fin.last k := by
          intro j
          rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_last]
          omega
        simp_rw [hcond]
        simp
      have hinner :
          (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            if (i.castSucc : ℕ) + 1 = (j.castSucc : ℕ) ∨
                (j.castSucc : ℕ) + 1 = (i.castSucc : ℕ)
            then u i.castSucc * u j.castSucc else 0) = adjChainSum (k + 1) u' := by
        unfold adjChainSum
        simp [u', Fin.val_castSucc]
      rw [hexp, hinner, hlast_right, hlast_left]
      have hdiag_last :
          (if (Fin.last (k + 1) : ℕ) + 1 = (Fin.last (k + 1) : ℕ) ∨
              (Fin.last (k + 1) : ℕ) + 1 = (Fin.last (k + 1) : ℕ)
            then u (Fin.last (k + 1)) * u (Fin.last (k + 1)) else 0) = 0 := by
        split_ifs with hf
        · omega
        · rfl
      rw [hdiag_last]
      ring
    have hdiff : ∑ i : Fin (k + 1), (u i.castSucc - u i.succ) ^ 2 =
        (∑ i : Fin k, (u' i.castSucc - u' i.succ) ^ 2) +
          (u (Fin.last k).castSucc - u (Fin.last (k + 1))) ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.succ_last]
      rfl
    have hu0 : u' 0 = u 0 := by simp [u']
    have hulast : u' (Fin.last k) = u (Fin.last k).castSucc := rfl
    have hih := ih u'
    rw [hsq, hadj, hdiff, hu0, hulast] at *
    linarith

private lemma adjChainSum_nonneg_diff (q : ℕ) (u : Fin q → ℝ) :
    0 ≤ 2 * ∑ i : Fin q, (u i) ^ 2 - adjChainSum q u := by
  cases q with
  | zero => simp [adjChainSum]
  | succ k =>
    rw [two_mul_sum_sq_sub_adjChainSum_succ]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma two_mul_sum_sq_sub_adjChainSum_pos {q : ℕ} {u : Fin q → ℝ} (hu : u ≠ 0) :
    0 < 2 * ∑ i : Fin q, (u i) ^ 2 - adjChainSum q u := by
  cases q with
  | zero => exact (hu (Subsingleton.elim _ _)).elim
  | succ k =>
    have hnn := adjChainSum_nonneg_diff (k + 1) u
    refine lt_of_le_of_ne hnn fun hzero ↦ hu ?_
    have hid := (two_mul_sum_sq_sub_adjChainSum_succ k u).symm.trans hzero.symm
    have hsum_nn : 0 ≤ ∑ i : Fin k, (u i.castSucc - u i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hu0_sq : (u 0) ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u (Fin.last k))]
    have hsum_zero : ∑ i : Fin k, (u i.castSucc - u i.succ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u 0), sq_nonneg (u (Fin.last k))]
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp hu0_sq
    have hstep : ∀ i : Fin k, u i.succ = u i.castSucc := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum_zero i
        (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hi]
    ext j
    change u j = 0
    refine Fin.induction hu0 (fun i hi ↦ ?_) j
    rw [hstep i, hi]

private lemma dotProduct_transpose_mulVec_self {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct v (Mᵀ *ᵥ v) = dotProduct v (M *ᵥ v) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma mulVec_injective_of_dotProduct_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (M *ᵥ v)) :
    Function.Injective M.mulVec := by
  intro x y hxy
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hp := hpos (x - y) hsub
  rw [mulVec_sub, hxy, sub_self, dotProduct_zero] at hp
  exact lt_irrefl 0 hp

/-! ### Part B: Section 4.1 — 5-point convection-diffusion discretization matrices -/

/-- The inner $p \times p$ tridiagonal convection-diffusion block $B(\delta)$ with diagonal $4$,
superdiagonal $-1 + \delta$, and subdiagonal $-1 - \delta$. -/
def convDiffBlock (p : ℕ) (δ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j : Fin p ↦
    if (i : ℕ) = (j : ℕ) then 4
    else if (i : ℕ) + 1 = (j : ℕ) then -1 + δ
    else if (j : ℕ) + 1 = (i : ℕ) then -1 - δ
    else 0

/-- Definitional expansion of `convDiffBlock`. -/
theorem convDiffBlock_def (p : ℕ) (δ : ℝ) :
    convDiffBlock p δ = Matrix.of fun i j : Fin p ↦
      if (i : ℕ) = (j : ℕ) then 4
      else if (i : ℕ) + 1 = (j : ℕ) then -1 + δ
      else if (j : ℕ) + 1 = (i : ℕ) then -1 - δ
      else 0 := by rfl

/-- Entrywise formula for `convDiffBlock p δ`. -/
@[simp, grind =]
theorem convDiffBlock_apply (p : ℕ) (δ : ℝ) (i j : Fin p) :
    convDiffBlock p δ i j =
      if (i : ℕ) = (j : ℕ) then 4
      else if (i : ℕ) + 1 = (j : ℕ) then -1 + δ
      else if (j : ℕ) + 1 = (i : ℕ) then -1 - δ
      else 0 := by rfl

/-- Every diagonal entry of `convDiffBlock p δ` equals $4$. -/
@[grind =]
theorem convDiffBlock_diag (p : ℕ) (δ : ℝ) (i : Fin p) :
    convDiffBlock p δ i i = 4 := by
  simp

/-- Every superdiagonal entry `(i : ℕ) + 1 = (j : ℕ)` of `convDiffBlock p δ` is $-1 + \delta$. -/
theorem convDiffBlock_superdiag {p : ℕ} (δ : ℝ) {i j : Fin p} (h : (i : ℕ) + 1 = (j : ℕ)) :
    convDiffBlock p δ i j = -1 + δ := by
  rw [convDiffBlock_apply]
  have hij : (i : ℕ) ≠ (j : ℕ) := by omega
  simp [hij, h]

/-- Every subdiagonal entry `(j : ℕ) + 1 = (i : ℕ)` of `convDiffBlock p δ` is $-1 - \delta$. -/
theorem convDiffBlock_subdiag {p : ℕ} (δ : ℝ) {i j : Fin p} (h : (j : ℕ) + 1 = (i : ℕ)) :
    convDiffBlock p δ i j = -1 - δ := by
  rw [convDiffBlock_apply]
  have hij : (i : ℕ) ≠ (j : ℕ) := by omega
  have hsup : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
  simp [hij, hsup, h]

/-- Entries outside the main, super-, and subdiagonals of `convDiffBlock p δ` vanish. -/
theorem convDiffBlock_off_tridiag {p : ℕ} (δ : ℝ) {i j : Fin p}
    (h₁ : (i : ℕ) ≠ (j : ℕ)) (h₂ : (i : ℕ) + 1 ≠ (j : ℕ)) (h₃ : (j : ℕ) + 1 ≠ (i : ℕ)) :
    convDiffBlock p δ i j = 0 := by
  simp [convDiffBlock_apply, h₁, h₂, h₃]

/-- Transposing `convDiffBlock p δ` negates the convection parameter $\delta$. -/
@[simp]
theorem transpose_convDiffBlock (p : ℕ) (δ : ℝ) :
    (convDiffBlock p δ)ᵀ = convDiffBlock p (-δ) := by
  ext i j
  simp only [transpose_apply, convDiffBlock_apply]
  split_ifs <;> first | rfl | omega | ring

/-- At $\delta = 0$, the inner block `convDiffBlock p 0` is symmetric. -/
@[simp]
theorem isSymm_convDiffBlock_zero (p : ℕ) : (convDiffBlock p 0).IsSymm := by
  rw [IsSymm, transpose_convDiffBlock, neg_zero]

/-- For block size $p \ge 2$, `convDiffBlock p δ` is symmetric if and only if $\delta = 0$. -/
theorem isSymm_convDiffBlock_iff {p : ℕ} (hp : 2 ≤ p) (δ : ℝ) :
    (convDiffBlock p δ).IsSymm ↔ δ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isSymm_convDiffBlock_zero p⟩
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have hentry : convDiffBlock p δ i0 i1 = convDiffBlock p δ i1 i0 := by
    simpa only [transpose_apply] using congrArg (fun M ↦ M i1 i0) h
  rw [convDiffBlock_superdiag δ (show (i0 : ℕ) + 1 = (i1 : ℕ) from rfl),
    convDiffBlock_subdiag δ (show (i0 : ℕ) + 1 = (i1 : ℕ) from rfl)] at hentry
  linarith

/-- The symmetric part `convDiffBlock p δ + (convDiffBlock p δ)ᵀ` equals `2 • convDiffBlock p 0`. -/
theorem convDiffBlock_add_transpose (p : ℕ) (δ : ℝ) :
    convDiffBlock p δ + (convDiffBlock p δ)ᵀ = (2 : ℝ) • convDiffBlock p 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
    convDiffBlock_apply, convDiffBlock_apply, convDiffBlock_apply, smul_eq_mul]
  split_ifs <;> first | omega | ring

/-- The quadratic form `v ⬝ᵥ (convDiffBlock p δ *ᵥ v)` is independent of $\delta$. -/
theorem dotProduct_convDiffBlock_mulVec_eq_zero_param (p : ℕ) (δ : ℝ) (v : Fin p → ℝ) :
    dotProduct v (convDiffBlock p δ *ᵥ v) = dotProduct v (convDiffBlock p 0 *ᵥ v) := by
  have hsum : dotProduct v ((convDiffBlock p δ + (convDiffBlock p δ)ᵀ) *ᵥ v) =
      2 * dotProduct v (convDiffBlock p δ *ᵥ v) := by
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec_self]
    ring
  rw [convDiffBlock_add_transpose, smul_mulVec, dotProduct_smul, smul_eq_mul] at hsum
  linarith

/-- Sum-of-squares coercivity bound for the inner convection-diffusion block: for every $p \in
\mathbb{N}$, $\delta \in \mathbb{R}$, and $v \in \mathbb{R}^p$,
$2 \sum_i v_i^2 \le v^T B(\delta) v$. -/
theorem two_mul_sum_sq_le_dotProduct_convDiffBlock (p : ℕ) (δ : ℝ) (v : Fin p → ℝ) :
    2 * ∑ i : Fin p, (v i) ^ 2 ≤ dotProduct v (convDiffBlock p δ *ᵥ v) := by
  rw [dotProduct_convDiffBlock_mulVec_eq_zero_param]
  have hexpand : dotProduct v (convDiffBlock p 0 *ᵥ v) =
      4 * (∑ i : Fin p, (v i) ^ 2) - adjChainSum p v := by
    have hdiag4 : (4 : ℝ) * ∑ i : Fin p, (v i) ^ 2 =
        ∑ i : Fin p, ∑ j : Fin p, if i = j then 4 * (v i) ^ 2 else 0 := by
      simp [Finset.mul_sum]
    rw [hdiag4]
    simp only [dotProduct, mulVec, Finset.mul_sum, adjChainSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [convDiffBlock_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Nat.add_eq_left, one_ne_zero, or_self, sub_zero]
      ring
    · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      simp only [hij, hval, ↓reduceIte]
      split_ifs <;> first | omega | ring
  rw [hexpand]
  linarith [adjChainSum_nonneg_diff p v]

/-- Strict quadratic positivity of `convDiffBlock p δ` on every nonzero $v \in \mathbb{R}^p$. -/
theorem dotProduct_convDiffBlock_mulVec_pos {p : ℕ} (δ : ℝ) {v : Fin p → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (convDiffBlock p δ *ᵥ v) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hsq_pos : 0 < ∑ i : Fin p, (v i) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  linarith [two_mul_sum_sq_le_dotProduct_convDiffBlock p δ v]

/-- At $\delta = 0$, the symmetric block `convDiffBlock p 0` is positive definite for all $p$. -/
theorem posDef_convDiffBlock_zero (p : ℕ) : (convDiffBlock p 0).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_convDiffBlock_zero p)) fun x hx ↦ ?_
  simpa using dotProduct_convDiffBlock_mulVec_pos 0 hx

/-- Every inner convection-diffusion block `convDiffBlock p δ` is nonsingular (`IsUnit`) for all
$p \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem isUnit_convDiffBlock (p : ℕ) (δ : ℝ) : IsUnit (convDiffBlock p δ) :=
  mulVec_injective_iff_isUnit.mp
    (mulVec_injective_of_dotProduct_pos fun _ hv ↦ dotProduct_convDiffBlock_mulVec_pos δ hv)

/-- The $m \times m$ block-tridiagonal 5-point convection-diffusion matrix indexed on the product
grid `Fin m × Fin p`, whose `(r, s)` block is `convDiffBlock p δ` for `(r : ℕ) = (s : ℕ)`,
`-(1 : Matrix (Fin p) (Fin p) ℝ)` when `(r : ℕ) + 1 = (s : ℕ)` or `(s : ℕ) + 1 = (r : ℕ)`, and
`0` otherwise. -/
def convDiffGridMatrix (m p : ℕ) (δ : ℝ) : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ :=
  Matrix.of fun rc sd : Fin m × Fin p ↦
    if (rc.1 : ℕ) = (sd.1 : ℕ) then convDiffBlock p δ rc.2 sd.2
    else if (rc.1 : ℕ) + 1 = (sd.1 : ℕ) ∨ (sd.1 : ℕ) + 1 = (rc.1 : ℕ) then
      (-(1 : Matrix (Fin p) (Fin p) ℝ)) rc.2 sd.2
    else 0

/-- Definitional expansion of `convDiffGridMatrix`. -/
theorem convDiffGridMatrix_def (m p : ℕ) (δ : ℝ) :
    convDiffGridMatrix m p δ = Matrix.of fun rc sd : Fin m × Fin p ↦
      if (rc.1 : ℕ) = (sd.1 : ℕ) then convDiffBlock p δ rc.2 sd.2
      else if (rc.1 : ℕ) + 1 = (sd.1 : ℕ) ∨ (sd.1 : ℕ) + 1 = (rc.1 : ℕ) then
        (-(1 : Matrix (Fin p) (Fin p) ℝ)) rc.2 sd.2
      else 0 := by rfl

/-- Entrywise formula for `convDiffGridMatrix m p δ`. -/
@[simp, grind =]
theorem convDiffGridMatrix_apply (m p : ℕ) (δ : ℝ) (rc sd : Fin m × Fin p) :
    convDiffGridMatrix m p δ rc sd =
      if (rc.1 : ℕ) = (sd.1 : ℕ) then convDiffBlock p δ rc.2 sd.2
      else if (rc.1 : ℕ) + 1 = (sd.1 : ℕ) ∨ (sd.1 : ℕ) + 1 = (rc.1 : ℕ) then
        (-(1 : Matrix (Fin p) (Fin p) ℝ)) rc.2 sd.2
      else 0 := by rfl

/-- Every diagonal $p \times p$ block `(r, r)` of `convDiffGridMatrix m p δ` equals
`convDiffBlock p δ`. -/
theorem convDiffGridMatrix_diag_block (m p : ℕ) (δ : ℝ) (r : Fin m) :
    Matrix.of (fun c d : Fin p ↦ convDiffGridMatrix m p δ (r, c) (r, d)) =
      convDiffBlock p δ := by
  ext c d
  simp

/-- Adjacent off-diagonal $p \times p$ blocks `(r, s)` with $|r - s| = 1$ of
`convDiffGridMatrix m p δ` equal `-I_p`. -/
theorem convDiffGridMatrix_adj_block {m : ℕ} (p : ℕ) (δ : ℝ) {r s : Fin m}
    (h : (r : ℕ) + 1 = (s : ℕ) ∨ (s : ℕ) + 1 = (r : ℕ)) :
    Matrix.of (fun c d : Fin p ↦ convDiffGridMatrix m p δ (r, c) (s, d)) =
      -(1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hrs : (r : ℕ) ≠ (s : ℕ) := by omega
  ext c d
  simp [hrs, h]

/-- Non-adjacent off-diagonal $p \times p$ blocks of `convDiffGridMatrix m p δ` vanish. -/
theorem convDiffGridMatrix_off_block {m : ℕ} (p : ℕ) (δ : ℝ) {r s : Fin m}
    (h₁ : (r : ℕ) ≠ (s : ℕ)) (h₂ : ¬ ((r : ℕ) + 1 = (s : ℕ) ∨ (s : ℕ) + 1 = (r : ℕ))) :
    Matrix.of (fun c d : Fin p ↦ convDiffGridMatrix m p δ (r, c) (s, d)) = 0 := by
  ext c d
  simp [h₁, h₂]

/-- Transposing `convDiffGridMatrix m p δ` negates the convection parameter $\delta$. -/
@[simp]
theorem transpose_convDiffGridMatrix (m p : ℕ) (δ : ℝ) :
    (convDiffGridMatrix m p δ)ᵀ = convDiffGridMatrix m p (-δ) := by
  ext ⟨r, c⟩ ⟨s, d⟩
  simp only [transpose_apply, convDiffGridMatrix_apply, ← transpose_convDiffBlock]
  split_ifs with h1 h2 h3 h4 <;> first
    | rfl
    | omega
    | simp [Matrix.one_apply, eq_comm]

/-- The flat `(m * p) × (m * p)` 5-point convection-diffusion discretization matrix obtained by
reindexing `convDiffGridMatrix m p δ` along `finProdFinEquiv`. -/
def convDiffMatrix (m p : ℕ) (δ : ℝ) : Matrix (Fin (m * p)) (Fin (m * p)) ℝ :=
  (convDiffGridMatrix m p δ).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional expansion of `convDiffMatrix`. -/
theorem convDiffMatrix_def (m p : ℕ) (δ : ℝ) :
    convDiffMatrix m p δ =
      (convDiffGridMatrix m p δ).reindex finProdFinEquiv finProdFinEquiv := by rfl

/-- Entrywise formula for `convDiffMatrix m p δ` via `finProdFinEquiv.symm`. -/
@[simp, grind =]
theorem convDiffMatrix_apply (m p : ℕ) (δ : ℝ) (i j : Fin (m * p)) :
    convDiffMatrix m p δ i j =
      convDiffGridMatrix m p δ (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by rfl

/-- Evaluating `convDiffMatrix m p δ` at `finProdFinEquiv` images recovers
`convDiffGridMatrix m p δ`. -/
@[grind =]
theorem convDiffMatrix_finProdFinEquiv (m p : ℕ) (δ : ℝ) (rc sd : Fin m × Fin p) :
    convDiffMatrix m p δ (finProdFinEquiv rc) (finProdFinEquiv sd) =
      convDiffGridMatrix m p δ rc sd := by
  simp [convDiffMatrix_apply]

/-- For a single block row $m = 1$, `convDiffMatrix 1 p δ` coincides with `convDiffBlock p δ`
along the canonical equivalence `finCongr (one_mul p)`. -/
@[simp]
theorem convDiffMatrix_one_left (p : ℕ) (δ : ℝ) :
    convDiffMatrix 1 p δ =
      (convDiffBlock p δ).submatrix (finCongr (one_mul p)) (finCongr (one_mul p)) := by
  ext i j
  have hip : (i : ℕ) < p := by simpa using i.isLt
  have hjp : (j : ℕ) < p := by simpa using j.isLt
  simp [convDiffMatrix_apply, convDiffGridMatrix_apply,
    Nat.mod_eq_of_lt hip, Nat.mod_eq_of_lt hjp]

/-- The benchmark 5-point convection-diffusion matrix with inner block dimension $p = 10$
tested in Section 4.1 (`n = 10, 20, ..., 100` for `m = 1, ..., 10`). -/
def paperConvDiffMatrix (m : ℕ) (δ : ℝ) : Matrix (Fin (m * 10)) (Fin (m * 10)) ℝ :=
  convDiffMatrix m 10 δ

/-- Definitional expansion of `paperConvDiffMatrix`. -/
theorem paperConvDiffMatrix_def (m : ℕ) (δ : ℝ) :
    paperConvDiffMatrix m δ = convDiffMatrix m 10 δ := by rfl

/-- Entrywise formula for `paperConvDiffMatrix m δ`. -/
@[simp, grind =]
theorem paperConvDiffMatrix_apply (m : ℕ) (δ : ℝ) (i j : Fin (m * 10)) :
    paperConvDiffMatrix m δ i j = convDiffMatrix m 10 δ i j := by rfl

/-- Transposing `convDiffMatrix m p δ` negates the convection parameter $\delta$. -/
@[simp]
theorem transpose_convDiffMatrix (m p : ℕ) (δ : ℝ) :
    (convDiffMatrix m p δ)ᵀ = convDiffMatrix m p (-δ) := by
  ext i j
  simp only [transpose_apply, convDiffMatrix_apply, ← transpose_convDiffGridMatrix]

/-- At $\delta = 0$, the 5-point convection-diffusion matrix `convDiffMatrix m p 0` is symmetric. -/
@[simp]
theorem isSymm_convDiffMatrix_zero (m p : ℕ) : (convDiffMatrix m p 0).IsSymm := by
  rw [IsSymm, transpose_convDiffMatrix, neg_zero]

/-- When $m \ge 1$ and $p \ge 2$, the 5-point convection-diffusion matrix `convDiffMatrix m p δ`
is symmetric if and only if $\delta = 0$. -/
theorem isSymm_convDiffMatrix_iff {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) (δ : ℝ) :
    (convDiffMatrix m p δ).IsSymm ↔ δ = 0 := by
  refine ⟨fun h ↦ (isSymm_convDiffBlock_iff hp δ).mp ?_,
    fun h ↦ h ▸ isSymm_convDiffMatrix_zero m p⟩
  ext c d
  let r0 : Fin m := ⟨0, by omega⟩
  have hentry := congrArg
    (fun M ↦ M (finProdFinEquiv (r0, c)) (finProdFinEquiv (r0, d))) h
  simpa only [transpose_apply, convDiffMatrix_finProdFinEquiv, convDiffGridMatrix_apply,
    ↓reduceIte] using hentry

/-- For $m \ge 1$, `paperConvDiffMatrix m δ` is symmetric if and only if $\delta = 0$. -/
theorem isSymm_paperConvDiffMatrix_iff {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    (paperConvDiffMatrix m δ).IsSymm ↔ δ = 0 :=
  isSymm_convDiffMatrix_iff hm (by decide) δ

/-- Strict quadratic positivity of `convDiffGridMatrix m p δ` on every nonzero grid vector. -/
theorem dotProduct_convDiffGridMatrix_mulVec_pos {m p : ℕ} (δ : ℝ)
    {w : Fin m × Fin p → ℝ} (hw : w ≠ 0) :
    0 < dotProduct w (convDiffGridMatrix m p δ *ᵥ w) := by
  have hexpand : dotProduct w (convDiffGridMatrix m p δ *ᵥ w) =
      (∑ r : Fin m, dotProduct (fun c ↦ w (r, c)) (convDiffBlock p δ *ᵥ fun c ↦ w (r, c))) -
        ∑ c : Fin p, adjChainSum m (fun r ↦ w (r, c)) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, adjChainSum]
    have hlhs :
        (∑ r : Fin m, ∑ c : Fin p, ∑ s : Fin m, ∑ d : Fin p,
          w (r, c) * (convDiffGridMatrix m p δ (r, c) (s, d) * w (s, d))) =
        ∑ r : Fin m, ∑ s : Fin m, ∑ c : Fin p, ∑ d : Fin p,
          w (r, c) * (convDiffGridMatrix m p δ (r, c) (s, d) * w (s, d)) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    rw [hlhs]
    have hdiag :
        (∑ r : Fin m, ∑ c : Fin p, ∑ d : Fin p,
          w (r, c) * (convDiffBlock p δ c d * w (r, d))) =
        ∑ r : Fin m, ∑ s : Fin m,
          if (r : ℕ) = (s : ℕ) then
            ∑ c : Fin p, ∑ d : Fin p, w (r, c) * (convDiffBlock p δ c d * w (s, d))
          else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [← Fin.ext_iff]
      simp
    have hadj :
        (∑ c : Fin p, ∑ r : Fin m, ∑ s : Fin m,
          if (r : ℕ) + 1 = (s : ℕ) ∨ (s : ℕ) + 1 = (r : ℕ) then w (r, c) * w (s, c) else 0) =
        ∑ r : Fin m, ∑ s : Fin m,
          if (r : ℕ) + 1 = (s : ℕ) ∨ (s : ℕ) + 1 = (r : ℕ) then
            ∑ c : Fin p, w (r, c) * w (s, c)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [hdiag, hadj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : (r : ℕ) = (s : ℕ)
    · simp [convDiffGridMatrix_apply, hrs]
    · by_cases hadj_rs : (r : ℕ) + 1 = (s : ℕ) ∨ (s : ℕ) + 1 = (r : ℕ)
      · simp [convDiffGridMatrix_apply, hrs, hadj_rs, Matrix.one_apply]
      · simp [convDiffGridMatrix_apply, hrs, hadj_rs]
  have hdiag_lb :
      (∑ c : Fin p, 2 * ∑ r : Fin m, (w (r, c)) ^ 2) ≤
        ∑ r : Fin m, dotProduct (fun c ↦ w (r, c)) (convDiffBlock p δ *ᵥ fun c ↦ w (r, c)) := by
    calc
      (∑ c : Fin p, 2 * ∑ r : Fin m, (w (r, c)) ^ 2)
          = ∑ r : Fin m, 2 * ∑ c : Fin p, (w (r, c)) ^ 2 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ ≤ ∑ r : Fin m, dotProduct (fun c ↦ w (r, c)) (convDiffBlock p δ *ᵥ fun c ↦ w (r, c)) :=
            Finset.sum_le_sum fun r _ ↦
              two_mul_sum_sq_le_dotProduct_convDiffBlock p δ (fun c ↦ w (r, c))
  obtain ⟨⟨r₀, c₀⟩, hrc₀⟩ := Function.ne_iff.mp hw
  have hcol_ne : (fun r ↦ w (r, c₀)) ≠ 0 := by
    intro h0
    exact hrc₀ (congrFun h0 r₀)
  have hchain_pos :
      0 < ∑ c : Fin p, (2 * ∑ r : Fin m, (w (r, c)) ^ 2 - adjChainSum m (fun r ↦ w (r, c))) :=
    Finset.sum_pos'
      (fun c _ ↦ adjChainSum_nonneg_diff m (fun r ↦ w (r, c)))
      ⟨c₀, Finset.mem_univ c₀, two_mul_sum_sq_sub_adjChainSum_pos hcol_ne⟩
  rw [Finset.sum_sub_distrib] at hchain_pos
  linarith

/-- Strict quadratic positivity of the flat 5-point convection-diffusion matrix
`convDiffMatrix m p δ` on every nonzero vector $v \in \mathbb{R}^{m p}$. -/
theorem dotProduct_convDiffMatrix_mulVec_pos {m p : ℕ} (δ : ℝ)
    {v : Fin (m * p) → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (convDiffMatrix m p δ *ᵥ v) := by
  let w : Fin m × Fin p → ℝ := v ∘ finProdFinEquiv
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    ext i
    change v i = 0
    have hi : w (finProdFinEquiv.symm i) = 0 := congrFun hw0 (finProdFinEquiv.symm i)
    simpa only [w, Function.comp_apply, finProdFinEquiv.apply_symm_apply] using hi
  have hquad : dotProduct v (convDiffMatrix m p δ *ᵥ v) =
      dotProduct w (convDiffGridMatrix m p δ *ᵥ w) := by
    simp only [dotProduct, mulVec, convDiffMatrix_apply, w, Function.comp_apply]
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun rc _ ↦ ?_
    rw [finProdFinEquiv.symm_apply_apply]
    congr 1
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun sd _ ↦ ?_
    rw [finProdFinEquiv.symm_apply_apply]
  rw [hquad]
  exact dotProduct_convDiffGridMatrix_mulVec_pos δ hw

/-- At $\delta = 0$, the 5-point convection-diffusion matrix `convDiffMatrix m p 0` is positive
definite for all $m, p \in \mathbb{N}$. -/
theorem posDef_convDiffMatrix_zero (m p : ℕ) : (convDiffMatrix m p 0).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_convDiffMatrix_zero m p)) fun x hx ↦ ?_
  simpa using dotProduct_convDiffMatrix_mulVec_pos 0 hx

/-- At $\delta = 0$, the paper's $p = 10$ convection-diffusion matrix `paperConvDiffMatrix m 0`
is positive definite for all $m \in \mathbb{N}$. -/
theorem posDef_paperConvDiffMatrix_zero (m : ℕ) : (paperConvDiffMatrix m 0).PosDef :=
  posDef_convDiffMatrix_zero m 10

/-- Unconditional nonsingularity: `convDiffMatrix m p δ` is invertible (`IsUnit`) for all
$m, p \in \mathbb{N}$ and all $\delta \in \mathbb{R}$. -/
theorem isUnit_convDiffMatrix (m p : ℕ) (δ : ℝ) : IsUnit (convDiffMatrix m p δ) :=
  mulVec_injective_iff_isUnit.mp
    (mulVec_injective_of_dotProduct_pos fun _ hv ↦ dotProduct_convDiffMatrix_mulVec_pos δ hv)

/-- Unconditional nonsingularity: every matrix `paperConvDiffMatrix m δ` in Section 4.1
(including both $\delta = 0$ in Table 1 and $\delta = 0.2$ in Table 2) is invertible (`IsUnit`). -/
theorem isUnit_paperConvDiffMatrix (m : ℕ) (δ : ℝ) : IsUnit (paperConvDiffMatrix m δ) :=
  isUnit_convDiffMatrix m 10 δ

/-! ### Part C: Section 4.2 — Hilbert benchmark matrices -/

/-- Real division entry formula for `Matrix.hilbertMatrix ℝ n`:
`(hilbertMatrix ℝ n) i j = 1 / ((i : ℕ) + (j : ℕ) + 1 : ℝ)`. -/
theorem hilbertMatrix_real_apply (n : ℕ) (i j : Fin n) :
    hilbertMatrix ℝ n i j = (1 : ℝ) / ((i : ℕ) + (j : ℕ) + 1 : ℝ) := by
  rw [hilbertMatrix_apply, one_div]

/-- Over any field `K`, the Hilbert matrix `hilbertMatrix K n` is symmetric. -/
@[simp]
theorem isSymm_hilbertMatrix {K : Type*} [Field K] (n : ℕ) :
    (hilbertMatrix K n).IsSymm :=
  hilbertMatrix_transpose n

/-- Over any `RCLike` scalar field `𝕜`, the Hilbert matrix `hilbertMatrix 𝕜 n` is Hermitian. -/
@[simp]
theorem isHermitian_hilbertMatrix {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    (hilbertMatrix 𝕜 n).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hilbertMatrix_apply, add_comm]

private lemma dotProduct_hilbertMatrix_mulVec_eq_integral (n : ℕ) (v : Fin n → ℝ) :
    dotProduct v (hilbertMatrix ℝ n *ᵥ v) =
      ∫ t in (0 : ℝ)..1,
        ((∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).eval t) ^ 2 := by
  let P : ℝ[X] := ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  change dotProduct v (hilbertMatrix ℝ n *ᵥ v) = ∫ t in (0 : ℝ)..1, (P.eval t) ^ 2
  have heval : ∀ t : ℝ,
      (P.eval t) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, v i * v j * t ^ ((i : ℕ) + (j : ℕ)) := by
    intro t
    have hPt : P.eval t = ∑ i : Fin n, v i * t ^ (i : ℕ) := by
      change Polynomial.evalRingHom t P = _
      simp [P, map_sum]
    rw [hPt, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  simp_rw [heval]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [dotProduct, mulVec, Finset.mul_sum, hilbertMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow,
        one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_div]
      push_cast
      ring
    · intro j _
      exact (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1
  · intro i _
    exact (by fun_prop :
      Continuous fun t : ℝ ↦ ∑ j : Fin n, v i * v j * t ^ ((i : ℕ) + (j : ℕ))).intervalIntegrable
      0 1

/-- Strict quadratic positivity of the real Hilbert matrix `hilbertMatrix ℝ n` on every nonzero
vector $v \in \mathbb{R}^n$. -/
theorem dotProduct_hilbertMatrix_mulVec_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (hilbertMatrix ℝ n *ᵥ v) := by
  rw [dotProduct_hilbertMatrix_mulVec_eq_integral]
  let P : ℝ[X] := ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff (i₀ : ℕ) = v i₀ := by
      change (Polynomial.lcoeff ℝ (i₀ : ℕ)) P = v i₀
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
        mul_one, mul_zero, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hi₀ hcoeff.symm
  have hexists : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < (P.eval c) ^ 2 := by
    by_contra! hall
    apply hP_ne
    let m := P.natDegree + 1
    let pts : Fin m → ℝ := fun k ↦ ((k : ℕ) : ℝ) / (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hinj : Function.Injective pts := by
      intro a b hab
      dsimp [pts] at hab
      have hval : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := (div_left_inj₀ hm_pos.ne').mp hab
      exact Fin.ext (Nat.cast_injective hval)
    have hzero_pts : ∀ k : Fin m, P.eval (pts k) = 0 := by
      intro k
      have hk_mem : pts k ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
          (div_le_one hm_pos).mpr ?_⟩
        exact_mod_cast Nat.le_of_lt k.isLt
      have hsq_le := hall (pts k) hk_mem
      have hsq_zero : (P.eval (pts k)) ^ 2 = 0 :=
        le_antisymm hsq_le (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq_zero
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj hzero_pts
      (by simp [m])
  refine intervalIntegral.integral_pos zero_lt_one ?_ (fun x _ ↦ sq_nonneg _) hexists
  exact (P.continuous.pow 2).continuousOn

/-- Every real Hilbert matrix `hilbertMatrix ℝ n` ($n \in \mathbb{N}$) is symmetric positive
definite (`PosDef`). -/
theorem posDef_hilbertMatrix (n : ℕ) : (hilbertMatrix ℝ n).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_hilbertMatrix n) fun x hx ↦ ?_
  simpa using dotProduct_hilbertMatrix_mulVec_pos hx

/-- Every real Hilbert matrix `hilbertMatrix ℝ n` has strictly positive determinant. -/
theorem det_hilbertMatrix_pos (n : ℕ) : 0 < (hilbertMatrix ℝ n).det :=
  (posDef_hilbertMatrix n).det_pos

end Papers.arxiv_1505_07102
