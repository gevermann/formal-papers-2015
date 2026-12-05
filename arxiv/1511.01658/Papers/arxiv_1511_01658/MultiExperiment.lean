/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fiedler, Fabian J. Theis, Jan
   Hasenauer, "A simulation-based approach for solving optimisation problems with ODE-type
   steady state constraints", arXiv:1511.01658v1, https://arxiv.org/abs/1511.01658. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_1511_01658.Formulation

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Multi-Experiment Steady-State Concatenation and Block-Diagonal Decomposition

This module formalizes Section 3.3 ("Analysis of multiple steady-state constraints") of Anna
Fiedler, Fabian J. Theis, and Jan Hasenauer (`arXiv:1511.01658v1`, `SimualtionbasedOptiODE.tex`):

1. **Multi-experiment concatenation**: concatenated dynamics `concatField` and additive objective
   `concatObj` over an experiment index type `MIdx`, together with componentwise steady-state
   equivalence `isSteadyState_concatField_iff`.
2. **Block-diagonal Jacobian, Moore--Penrose pseudoinverse, and sensitivity decomposition**:
   `jacX_concatField`, `jacTheta_concatField`, `isUnit_blockDiagonal_iff`,
   `isMoorePenroseInverse_blockDiagonal`, `pinv_blockDiagonal`, `pseudoSensitivity_concatField`,
   `gradX_concatObj`, `gradTheta_concatObj`, and `pseudoTotalGrad_concatObj`.
3. **Spectral Hurwitz stability equivalence**: characteristic polynomial factorization
   `charpoly_blockDiagonal` and `isHurwitzStable_blockDiagonal_iff`.

## Main declarations

- `Papers.arxiv_1511_01658.concatField`,
  `Papers.arxiv_1511_01658.isSteadyState_concatField_iff`,
  `Papers.arxiv_1511_01658.concatObj`, `Papers.arxiv_1511_01658.jacX_concatField`,
  `Papers.arxiv_1511_01658.jacTheta_concatField`,
  `Papers.arxiv_1511_01658.isUnit_blockDiagonal_iff`,
  `Papers.arxiv_1511_01658.isMoorePenroseInverse_blockDiagonal`,
  `Papers.arxiv_1511_01658.pinv_blockDiagonal`,
  `Papers.arxiv_1511_01658.pseudoSensitivity_concatField`,
  `Papers.arxiv_1511_01658.gradX_concatObj`, `Papers.arxiv_1511_01658.gradTheta_concatObj`,
  `Papers.arxiv_1511_01658.pseudoTotalGrad_concatObj`,
  `Papers.arxiv_1511_01658.charpoly_blockDiagonal`,
  `Papers.arxiv_1511_01658.isHurwitzStable_blockDiagonal_iff`.

## Source correspondence

Anchored to `SimualtionbasedOptiODE.tex` (`arXiv:1511.01658v1`), Section 3.3 (lines 276–280).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1511_01658

open Matrix
open scoped Matrix

/-! ### Multi-Experiment Concatenation and Block-Diagonal Algebra -/

section MultiExperimentConcatenation

variable {UIdx XIdx MIdx R : Type*}

/-- Concatenated ODE vector field `f̄(θ, x) = (f_k(θ, x_k))_{k : MIdx}` on the multi-experiment
state space `XIdx × MIdx → ℝ`. -/
def concatField (f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ) : XIdx × MIdx → ℝ :=
  fun ik ↦ f ik.2 θ (fun i ↦ x (i, ik.2)) ik.1

theorem concatField_def (f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ) :
    concatField f θ x = fun ik ↦ f ik.2 θ (fun i ↦ x (i, ik.2)) ik.1 := rfl

@[simp, grind =]
theorem concatField_apply (f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ) (i : XIdx) (k : MIdx) :
    concatField f θ x (i, k) = f k θ (fun i' ↦ x (i', k)) i := rfl

/-- Concatenated steady-state condition holds iff every experiment component is at steady state. -/
theorem isSteadyState_concatField_iff (f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ))
    (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ) :
    IsSteadyState (concatField f) θ x ↔ ∀ k : MIdx, IsSteadyState (f k) θ (fun i ↦ x (i, k)) := by
  simp only [isSteadyState_iff, funext_iff, Prod.forall, concatField_apply, Pi.zero_apply]
  exact ⟨fun h k i ↦ h i k, fun h i k ↦ h k i⟩

/-- Additive multi-experiment objective `J̄(θ, x) = ∑ k, J_k(θ, x_k)`. -/
def concatObj [Fintype MIdx] (J : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ) : ℝ :=
  ∑ k : MIdx, J k θ (fun i ↦ x (i, k))

theorem concatObj_def [Fintype MIdx] (J : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ) :
    concatObj J θ x = ∑ k : MIdx, J k θ (fun i ↦ x (i, k)) := rfl

@[simp, grind =]
theorem concatObj_apply [Fintype MIdx] (J : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → ℝ)
    (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ) :
    concatObj J θ x = ∑ k : MIdx, J k θ (fun i ↦ x (i, k)) := rfl

private def blockProj (k : MIdx) : (XIdx × MIdx → ℝ) →L[ℝ] (XIdx → ℝ) where
  toFun x i := x (i, k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (i, k)

private lemma blockProj_single [DecidableEq XIdx] [DecidableEq MIdx] (k k' : MIdx) (j : XIdx) :
    blockProj (XIdx := XIdx) k (Pi.single (j, k') (1 : ℝ)) =
      if k = k' then Pi.single j (1 : ℝ) else 0 := by
  ext i
  by_cases hkk' : k = k'
  · subst hkk'
    by_cases hij : i = j <;> simp [blockProj, hij]
  · simp [blockProj, hkk']

/-- **Block-diagonal state Jacobian of `concatField`**: `jacX (concatField f) θ x` equals
`Matrix.blockDiagonal (fun k ↦ jacX (f k) θ (fun i ↦ x (i, k)))`. -/
theorem jacX_concatField [Finite XIdx] [Finite MIdx] [DecidableEq XIdx] [DecidableEq MIdx]
    {f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {θ : UIdx → ℝ} {x : XIdx × MIdx → ℝ}
    (hf : ∀ k : MIdx, DifferentiableAt ℝ (fun x' ↦ f k θ x') (fun i ↦ x (i, k))) :
    jacX (concatField f) θ x =
      Matrix.blockDiagonal fun k ↦ jacX (f k) θ (fun i ↦ x (i, k)) := by
  cases nonempty_fintype XIdx
  cases nonempty_fintype MIdx
  ext ⟨i, k⟩ ⟨j, k'⟩
  have hcomp : HasFDerivAt (fun x' : XIdx × MIdx → ℝ ↦ f k θ (blockProj k x') i)
      (((fderiv ℝ (fun x' ↦ f k θ x' i) (blockProj k x))).comp (blockProj k)) x := by
    have hi : DifferentiableAt ℝ (fun x' ↦ f k θ x' i) (blockProj k x) :=
      (differentiableAt_pi.mp (hf k)) i
    exact hi.hasFDerivAt.comp x (blockProj k).hasFDerivAt
  rw [jacX_apply, Matrix.blockDiagonal_apply']
  change fderiv ℝ (fun x' : XIdx × MIdx → ℝ ↦ f k θ (blockProj k x') i) x
      (Pi.single (j, k') 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, blockProj_single]
  split_ifs with hkk'
  · subst hkk'
    rw [jacX_apply]
    rfl
  · simp

/-- Entrywise parameter Jacobian of `concatField`: row `(i, k)` matches `jacTheta (f k)`. -/
theorem jacTheta_concatField [DecidableEq UIdx]
    (f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)) (θ : UIdx → ℝ) (x : XIdx × MIdx → ℝ)
    (i : XIdx) (k : MIdx) (j : UIdx) :
    jacTheta (concatField f) θ x (i, k) j = jacTheta (f k) θ (fun i' ↦ x (i', k)) i j := rfl

/-- A block-diagonal matrix is invertible iff every diagonal block is invertible. -/
theorem isUnit_blockDiagonal_iff [Fintype XIdx] [Fintype MIdx] [DecidableEq XIdx] [DecidableEq MIdx]
    [CommRing R] (M : MIdx → Matrix XIdx XIdx R) :
    IsUnit (Matrix.blockDiagonal M) ↔ ∀ k : MIdx, IsUnit (M k) := by
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_blockDiagonal, IsUnit.prod_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- A block-diagonal matrix `blockDiagonal G` is a Moore--Penrose inverse of `blockDiagonal A`
whenever each block `G k` is a Moore--Penrose inverse of `A k`. -/
theorem isMoorePenroseInverse_blockDiagonal {n : Type*} [Fintype XIdx] [Fintype n]
    [Fintype MIdx] [DecidableEq MIdx]
    [Semiring R] [StarRing R] {A : MIdx → Matrix XIdx n R} {G : MIdx → Matrix n XIdx R}
    (hAG : ∀ k : MIdx, IsMoorePenroseInverse (A k) (G k)) :
    IsMoorePenroseInverse (Matrix.blockDiagonal A) (Matrix.blockDiagonal G) := by
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1; funext k; exact (hAG k).1
  · rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1; funext k; exact (hAG k).2.1
  · rw [← Matrix.blockDiagonal_mul, Matrix.isHermitian_blockDiagonal_iff]
    exact fun k ↦ (hAG k).2.2.1
  · rw [← Matrix.blockDiagonal_mul, Matrix.isHermitian_blockDiagonal_iff]
    exact fun k ↦ (hAG k).2.2.2

/-- **Unconditional block-diagonal Moore--Penrose pseudoinverse**:
`(Matrix.blockDiagonal A).pinv = Matrix.blockDiagonal (fun k ↦ (A k).pinv)`. -/
@[scoped simp]
theorem pinv_blockDiagonal {n : Type*} [Fintype XIdx] [Fintype n] [Fintype MIdx]
    [DecidableEq MIdx] [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (A : MIdx → Matrix XIdx n R) :
    (Matrix.blockDiagonal A).pinv = Matrix.blockDiagonal fun k ↦ (A k).pinv :=
  pinv_eq_iff_isMoorePenroseInverse.mpr <|
    isMoorePenroseInverse_blockDiagonal fun k ↦ isMoorePenroseInverse_pinv (A k)

/-- **Block decomposition of `pseudoSensitivity` for `concatField`**: row `(i, k)` of
`pseudoSensitivity (concatField f) θ x` equals row `i` of `pseudoSensitivity (f k)`. -/
theorem pseudoSensitivity_concatField [Fintype XIdx] [Fintype MIdx]
    [DecidableEq XIdx] [DecidableEq MIdx] [DecidableEq UIdx]
    {f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)} {θ : UIdx → ℝ} {x : XIdx × MIdx → ℝ}
    (hf : ∀ k : MIdx, DifferentiableAt ℝ (fun x' ↦ f k θ x') (fun i ↦ x (i, k)))
    (i : XIdx) (k : MIdx) (j : UIdx) :
    pseudoSensitivity (concatField f) θ x (i, k) j =
      pseudoSensitivity (f k) θ (fun i' ↦ x (i', k)) i j := by
  rw [pseudoSensitivity_def, jacX_concatField hf, pinv_blockDiagonal, Matrix.neg_mul,
    Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [pseudoSensitivity_def, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_comm]
  have hcol : ∀ k' : MIdx,
      (∑ i' : XIdx,
        (Matrix.blockDiagonal fun r ↦ (jacX (f r) θ fun r' ↦ x (r', r)).pinv) (i, k) (i', k') *
          jacTheta (concatField f) θ x (i', k') j) =
      if k = k' then
        ∑ i' : XIdx, (jacX (f k) θ fun r' ↦ x (r', k)).pinv i i' *
          jacTheta (f k) θ (fun r' ↦ x (r', k)) i' j
      else 0 := fun k' ↦ by
    split_ifs with hkk'
    · subst hkk'
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Matrix.blockDiagonal_apply_eq, jacTheta_concatField]
    · simp only [Matrix.blockDiagonal_apply_ne _ _ _ hkk', zero_mul, Finset.sum_const_zero]
  simp only [hcol, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Entrywise state gradient of `concatObj` decomposes per experiment block. -/
theorem gradX_concatObj [Finite XIdx] [Fintype MIdx] [DecidableEq XIdx] [DecidableEq MIdx]
    {J : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {θ : UIdx → ℝ} {x : XIdx × MIdx → ℝ}
    (hJ : ∀ k : MIdx, DifferentiableAt ℝ (fun x' ↦ J k θ x') (fun i ↦ x (i, k)))
    (i : XIdx) (k : MIdx) :
    gradX (concatObj J) θ x (i, k) = gradX (J k) θ (fun i' ↦ x (i', k)) i := by
  cases nonempty_fintype XIdx
  have hsum : HasFDerivAt (fun x' : XIdx × MIdx → ℝ ↦ concatObj J θ x')
      (∑ k' : MIdx, (fderiv ℝ (fun x'' ↦ J k' θ x'') (blockProj k' x)).comp (blockProj k')) x :=
    HasFDerivAt.fun_sum fun k' _ ↦ (hJ k').hasFDerivAt.comp x (blockProj k').hasFDerivAt
  rw [gradX_apply, hsum.fderiv, sum_apply]
  have hterm : ∀ k' : MIdx,
      ((fderiv ℝ (fun x'' ↦ J k' θ x'') (blockProj k' x)).comp (blockProj k'))
        (Pi.single (i, k) (1 : ℝ)) =
      if k' = k then gradX (J k) θ (fun i' ↦ x (i', k)) i else 0 := fun k' ↦ by
    rw [ContinuousLinearMap.comp_apply, blockProj_single]
    split_ifs with hkk'
    · subst hkk'; rw [gradX_apply]; rfl
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Parameter gradient of `concatObj` equals the sum of per-experiment parameter gradients. -/
theorem gradTheta_concatObj [Finite UIdx] [Fintype MIdx] [DecidableEq UIdx]
    {J : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → ℝ} {θ : UIdx → ℝ} {x : XIdx × MIdx → ℝ}
    (hJ : ∀ k : MIdx, DifferentiableAt ℝ (fun θ' ↦ J k θ' (fun i ↦ x (i, k))) θ) :
    gradTheta (concatObj J) θ x = ∑ k : MIdx, gradTheta (J k) θ (fun i ↦ x (i, k)) := by
  cases nonempty_fintype UIdx
  have hsum : HasFDerivAt (fun θ' : UIdx → ℝ ↦ concatObj J θ' x)
      (∑ k : MIdx, fderiv ℝ (fun θ' ↦ J k θ' (fun i ↦ x (i, k))) θ) θ := by
    simpa only [concatObj_def] using
      HasFDerivAt.fun_sum fun k _ ↦ (hJ k).hasFDerivAt
  ext j
  rw [gradTheta_apply, hsum.fderiv, sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ (gradTheta_apply (J k) θ (fun i ↦ x (i, k)) j).symm

/-- **Additive total-gradient decomposition for multi-experiment concatenation**:
`pseudoTotalGrad (concatObj J) (concatField f) θ x` equals the sum of the per-experiment
pseudoinverse total gradients `∑ k, pseudoTotalGrad (J k) (f k) θ (fun i ↦ x (i, k))`. -/
theorem pseudoTotalGrad_concatObj [Finite UIdx] [Fintype XIdx] [Fintype MIdx]
    [DecidableEq XIdx] [DecidableEq MIdx] [DecidableEq UIdx]
    {J : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → ℝ}
    {f : MIdx → (UIdx → ℝ) → (XIdx → ℝ) → (XIdx → ℝ)}
    {θ : UIdx → ℝ} {x : XIdx × MIdx → ℝ}
    (hJx : ∀ k : MIdx, DifferentiableAt ℝ (fun x' ↦ J k θ x') (fun i ↦ x (i, k)))
    (hJθ : ∀ k : MIdx, DifferentiableAt ℝ (fun θ' ↦ J k θ' (fun i ↦ x (i, k))) θ)
    (hfx : ∀ k : MIdx, DifferentiableAt ℝ (fun x' ↦ f k θ x') (fun i ↦ x (i, k))) :
    pseudoTotalGrad (concatObj J) (concatField f) θ x =
      ∑ k : MIdx, pseudoTotalGrad (J k) (f k) θ (fun i ↦ x (i, k)) := by
  cases nonempty_fintype UIdx
  ext j
  rw [pseudoTotalGrad_def, Pi.add_apply, congrFun (gradTheta_concatObj hJθ) j]
  simp only [Finset.sum_apply]
  have hsens : ((pseudoSensitivity (concatField f) θ x)ᵀ *ᵥ gradX (concatObj J) θ x) j =
      ∑ k : MIdx,
        ((pseudoSensitivity (f k) θ (fun i ↦ x (i, k)))ᵀ *ᵥ
          gradX (J k) θ (fun i ↦ x (i, k))) j := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply,
      pseudoSensitivity_concatField hfx i k j, gradX_concatObj hJx i k]
  rw [hsens, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pseudoTotalGrad_def, Pi.add_apply]

/-- Characteristic polynomial of a block-diagonal matrix equals the product of the block
characteristic polynomials. -/
theorem charpoly_blockDiagonal [Fintype XIdx] [Fintype MIdx] [DecidableEq XIdx] [DecidableEq MIdx]
    [CommRing R] (M : MIdx → Matrix XIdx XIdx R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : MIdx, (M k).charpoly :=
  Matrix.charpoly_blockDiagonal M

/-- **Block-diagonal Hurwitz stability equivalence**: a block-diagonal real matrix is Hurwitz
stable iff every diagonal block is Hurwitz stable. -/
theorem isHurwitzStable_blockDiagonal_iff [Fintype XIdx] [Fintype MIdx]
    [DecidableEq XIdx] [DecidableEq MIdx] (M : MIdx → Matrix XIdx XIdx ℝ) :
    (Matrix.blockDiagonal M).IsHurwitzStable ↔ ∀ k : MIdx, (M k).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_def, charpoly_blockDiagonal, map_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  exact ⟨fun h k z hz ↦ h z ⟨k, hz⟩, fun h z ⟨k, hk⟩ ↦ h k z hk⟩

end MultiExperimentConcatenation

end Papers.arxiv_1511_01658
