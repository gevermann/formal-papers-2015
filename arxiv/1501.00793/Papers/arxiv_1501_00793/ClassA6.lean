module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songbo Hou, "Quasi-convergence of the Ricci
   flow on locally homogeneous closed 4-manifolds", arXiv:1501.00793,
   https://arxiv.org/abs/1501.00793. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1501_00793.UnimodularFlowHelpers
public import Papers.arxiv_1501_00793.SolvableLieGroups4D

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasi-Convergence of the Ricci Flow on Class A6 (`U1[3]`)

Formalization of Section 7 of Songbo Hou, *Quasi-convergence of the Ricci flow on locally
homogeneous closed 4-manifolds* (`arXiv:1501.00793v2`), proved in Lean with standard Lean axioms:

1. **Diagonalizing frames and Koszul Ricci curvature (Section 7.1)**:
   - Frame transitions `matLambdaA6 a1 a3 a4 a5 a6` (`det = 1`) preserving the nilpotent filiform
     Lie brackets of `GroupA6`, exact Koszul Ricci curvature, and diagonal Ricci flow ODEs
     `A' = B / D`, `B' = (A C - B²) / (A D)`, `C' = -C² / (B D)`, `D' = B / A + C / B`.
2. **Closed-form power-law Ricci flow solution and uniqueness (Section 7.1)**:
   - Explicit closed-form solution
     `A(t) = λ₁ (3 E₀ t + 1)^{1/3}`, `B(t) = λ₂ (3 E₀ t + 1)^{-1/3} (3 F₀ t + 1)^{1/3}`,
     `C(t) = λ₃ (3 F₀ t + 1)^{-1/3}`, `D(t) = λ₄ (3 E₀ t + 1)^{1/3} (3 F₀ t + 1)^{1/3}`,
     where `E₀ = λ₂ / (λ₁ λ₄)` and `F₀ = λ₃ / (λ₂ λ₄)`, smooth and positive on `(-δ, ∞)`
     (`δ = min(1/(3E₀), 1/(3F₀)) > 0`), lifted to `TauCeti.Manifold.IsSmoothRicciFlowOn` on
     `GroupA6`, together with uniqueness on `[0, ∞)` (`eq_ricciFlowWeightsA6_of_ode`).
3. **Lemma 7.1, arbitrary coordinate-pair determination, and Theorem 7.1 (Sections 7.1–7.2)**:
   - **Lemma 7.1** (`quasiConvergesTo_frameA6_sameFrame_iff`): `[g]_α` is a 2-parameter family
     determined by the four limit equations of `main.tex:580–583`, equivalently
     `λ̄₁² λ̄₂ / λ̄₄ = λ₁² λ₂ / λ₄` and `λ̄₃ λ̄₄ / λ̄₁ = λ₃ λ₄ / λ₁`, together with unique positive
     determination from each of the 6 coordinate pairs `(1,2), (1,3), (1,4), (2,3), (2,4), (3,4)`
     (`main.tex:584`).
   - Transition matrix `Λ Λ'⁻¹ = A` (`matLambdaA6_mul_inv_eq_transMatA6`), Gram matrix
     `ḡ_α = A ḡ_β Aᵀ` (`gramMatrix_frameA6_transform`), 10-term Frobenius norm expansion
     (`lieBilinDiffNormSq_frameA6_diffFrame`), and **Theorem 7.1**
     (`quasiConvergesTo_frameA6_iff`): `[g]` is a 2-parameter family.

## Main declarations

* `Papers.arxiv_1501_00793.matLambdaA6`, `Papers.arxiv_1501_00793.frameA6`,
  `Papers.arxiv_1501_00793.bracket_frameA6`,
  `Papers.arxiv_1501_00793.ricciOfForm_frameA6_diagBasisBilin`,
  `Papers.arxiv_1501_00793.isRicciDiagonalInFrame_frameA6`,
  `Papers.arxiv_1501_00793.isMetricFlowOn_frameA6_iff`.
* `Papers.arxiv_1501_00793.a6ParamE0`, `Papers.arxiv_1501_00793.a6ParamF0`,
  `Papers.arxiv_1501_00793.ricciFlowWeightsA6`,
  `Papers.arxiv_1501_00793.isMetricFlowOn_ricciFlowWeightsA6`,
  `Papers.arxiv_1501_00793.ricciFlowMetricA6`,
  `Papers.arxiv_1501_00793.isSmoothRicciFlowOn_ricciFlowMetricA6`,
  `Papers.arxiv_1501_00793.eq_ricciFlowWeightsA6_of_ode`.
* `Papers.arxiv_1501_00793.a6RatioLimits_iff`,
  `Papers.arxiv_1501_00793.a6_unique_of_pair_12`,
  `Papers.arxiv_1501_00793.a6_unique_of_pair_13`,
  `Papers.arxiv_1501_00793.a6_unique_of_pair_14`,
  `Papers.arxiv_1501_00793.a6_unique_of_pair_23`,
  `Papers.arxiv_1501_00793.a6_unique_of_pair_24`,
  `Papers.arxiv_1501_00793.a6_unique_of_pair_34`.
* `Papers.arxiv_1501_00793.transMatA6`,
  `Papers.arxiv_1501_00793.matLambdaA6_mul_inv_eq_transMatA6`,
  `Papers.arxiv_1501_00793.gramMatrix_frameA6_transform`,
  `Papers.arxiv_1501_00793.lieBilinDiffNormSq_frameA6_diffFrame`,
  `Papers.arxiv_1501_00793.quasiConvergesTo_frameA6_iff`,
  `Papers.arxiv_1501_00793.quasiConvergesTo_frameA6_sameFrame_iff`.

## Source correspondence

* `main.tex`, Section 7 (`A6`, `U1[3]`, lines 552–662).

## Formalization Notes

None in this module.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti Topology
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_1501_00793

/-! ### 1. Analytic Helpers for Affine Power Limits -/

section AnalyticHelpersA6

private theorem rpow_third_eq_one_iff {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 3 : ℝ) = 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.one_rpow]⟩
  have h3 := congrArg (fun y : ℝ ↦ y ^ (3 : ℝ)) h
  rw [← Real.rpow_mul hx.le, Real.one_rpow] at h3
  norm_num at h3
  exact h3

end AnalyticHelpersA6

/-! ### 2. Class A6 (`U1[3]`, Section 7) -/

section ClassA6

/-! #### 2.1 Diagonalizing Frames, Koszul Ricci Curvature, and Ricci Flow ODEs -/

/-- Transition matrix `Λ` diagonalizing initial metrics in class **A6** (`main.tex:592–597`). -/
@[expose] def matLambdaA6 (a1 a3 a4 a5 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a1, a3, 0;
     0, 1,  a1, 0;
     0, 0,  1,  0;
     a4, a5, a6, 1]

/-- Definitional unfolding of `matLambdaA6`. -/
theorem matLambdaA6_def (a1 a3 a4 a5 a6 : ℝ) :
    matLambdaA6 a1 a3 a4 a5 a6 =
      !![1, a1, a3, 0;
         0, 1,  a1, 0;
         0, 0,  1,  0;
         a4, a5, a6, 1] := rfl

/-- Determinant of `matLambdaA6 a1 a3 a4 a5 a6` equals `1`. -/
@[simp] theorem det_matLambdaA6 (a1 a3 a4 a5 a6 : ℝ) : (matLambdaA6 a1 a3 a4 a5 a6).det = 1 := by
  simp [matLambdaA6, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.succAbove]

/-- Invertibility of `matLambdaA6 a1 a3 a4 a5 a6`. -/
theorem isUnit_det_matLambdaA6 (a1 a3 a4 a5 a6 : ℝ) : IsUnit (matLambdaA6 a1 a3 a4 a5 a6).det := by
  rw [det_matLambdaA6]; exact isUnit_one

/-- Diagonalizing frame `α = (Y₁, Y₂, Y₃, Y₄)` on `GroupA6` obtained from `basisA6` by
`matLambdaA6 a1 a3 a4 a5 a6`. -/
@[expose] def frameA6 (a1 a3 a4 a5 a6 : ℝ) :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv GroupA6) :=
  frameTransform basisA6 (matLambdaA6 a1 a3 a4 a5 a6) (isUnit_det_matLambdaA6 a1 a3 a4 a5 a6)

/-- Definitional unfolding of `frameA6`. -/
theorem frameA6_def (a1 a3 a4 a5 a6 : ℝ) :
    frameA6 a1 a3 a4 a5 a6 =
      frameTransform basisA6 (matLambdaA6 a1 a3 a4 a5 a6) (isUnit_det_matLambdaA6 a1 a3 a4 a5 a6) :=
  rfl

/-- Setting `(a₁, a₃, a₄, a₅, a₆) = (0, 0, 0, 0, 0)` recovers the canonical basis `basisA6`. -/
@[simp] theorem frameA6_zero : frameA6 0 0 0 0 0 = basisA6 := by
  have h1 : matLambdaA6 0 0 0 0 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matLambdaA6]
  rw [frameA6_def]; simp [h1]

private def a6StructConstLocal : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 3, 1 => 1  | 3, 0, 1 => -1
  | 1, 3, 2 => 1  | 3, 1, 2 => -1
  | _, _, _ => 0

private theorem solvStructConst_matA6_eq (i j k : Fin 4) :
    solvStructConst matA6 i j k = a6StructConstLocal i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [solvStructConst_def, matA6_def, a6StructConstLocal]

private theorem weight4_two_a6 (A B C D : ℝ) : (![A, B, C, D] : Fin 4 → ℝ) 2 = C := rfl
private theorem weight4_three_a6 (A B C D : ℝ) : (![A, B, C, D] : Fin 4 → ℝ) 3 = D := rfl

/-- `frameA6 a1 a3 a4 a5 a6` preserves the exact structure constants `solvStructConst matA6`. -/
theorem bracket_frameA6 (a1 a3 a4 a5 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA6 a1 a3 a4 a5 a6 i, frameA6 a1 a3 a4 a5 a6 j⁆ =
      ∑ k : Fin 4, solvStructConst matA6 i j k • frameA6 a1 a3 a4 a5 a6 k := by
  rw [frameA6_def]
  change ⁅frameTransform (solvBasis4 matA6) (matLambdaA6 a1 a3 a4 a5 a6)
      (isUnit_det_matLambdaA6 a1 a3 a4 a5 a6) i,
    frameTransform (solvBasis4 matA6) (matLambdaA6 a1 a3 a4 a5 a6)
      (isUnit_det_matLambdaA6 a1 a3 a4 a5 a6) j⁆ =
    ∑ k : Fin 4, solvStructConst matA6 i j k •
      frameTransform (solvBasis4 matA6) (matLambdaA6 a1 a3 a4 a5 a6)
        (isUnit_det_matLambdaA6 a1 a3 a4 a5 a6) k
  refine frameTransform_lie_bracket (solvBasis4 matA6) (solvStructConst matA6)
    (bracket_solvBasis4 matA6) (matLambdaA6 a1 a3 a4 a5 a6)
    (isUnit_det_matLambdaA6 a1 a3 a4 a5 a6) (fun p q ↦ ?_) i j
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_four, matLambdaA6, add_lie, lie_add, smul_lie, lie_smul,
      bracket_solvBasis4, solvStructConst_matA6_eq, a6StructConstLocal]

private theorem bracket_frameA6_local (a1 a3 a4 a5 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA6 a1 a3 a4 a5 a6 i, frameA6 a1 a3 a4 a5 a6 j⁆ =
      ∑ k : Fin 4, a6StructConstLocal i j k • frameA6 a1 a3 a4 a5 a6 k := by
  simpa only [solvStructConst_matA6_eq] using bracket_frameA6 a1 a3 a4 a5 a6 i j

private def ricciA6Val (A B C D : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -B / (2 * D)
  | 1, 1 => -(A * C - B ^ 2) / (2 * A * D)
  | 2, 2 => C ^ 2 / (2 * B * D)
  | 3, 3 => -(B / (2 * A) + C / (2 * B))
  | _, _ => 0

private def koszulA6 (A B C D : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 3, 1 => 1 / 2        | 3, 0, 1 => -(1 / 2)
  | 0, 1, 3 => -B / (2 * D) | 1, 0, 3 => -B / (2 * D)
  | 3, 1, 0 => B / (2 * A)  | 1, 3, 0 => B / (2 * A)
  | 1, 3, 2 => 1 / 2        | 3, 1, 2 => -(1 / 2)
  | 1, 2, 3 => -C / (2 * D) | 2, 1, 3 => -C / (2 * D)
  | 3, 2, 1 => C / (2 * B)  | 2, 3, 1 => C / (2 * B)
  | _, _, _ => 0

private theorem koszulChristoffel_a6 {A B C D : ℝ} (_hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (_hD : D ≠ 0) (i j k : Fin 4) :
    koszulChristoffel a6StructConstLocal ![A, B, C, D] i j k = koszulA6 A B C D i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, koszulChristoffel_def,
      a6StructConstLocal, koszulA6]
  all_goals field_simp [_hA, hB, hC, _hD]

private theorem ricciA6_of_sum (a1 a3 a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (a b : Fin 4)
    (hsum : ∑ m : Fin 4, ∑ p : Fin 4,
        (koszulA6 A B C D a b p * koszulA6 A B C D m p m -
          koszulA6 A B C D m b p * koszulA6 A B C D a p m -
          a6StructConstLocal m a p * koszulA6 A B C D p b m) = ricciA6Val A B C D a b) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    LieAlgebra.ricciOfForm (diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![A, B, C, D])
        (isInnerProductForm_diagBasisBilin (frameA6 a1 a3 a4 a5 a6) hw)
        (frameA6 a1 a3 a4 a5 a6 a) (frameA6 a1 a3 a4 a5 a6 b) = ricciA6Val A B C D a b := by
  intro hw
  rw [ricciOfForm_diagBasisBilin_apply (frameA6 a1 a3 a4 a5 a6) a6StructConstLocal
    (bracket_frameA6_local a1 a3 a4 a5 a6) hw]
  simpa only [koszulChristoffel_a6 hA.ne' hB.ne' hC.ne' hD.ne'] using hsum

private theorem ricciA6_sum_row0 {A B C D : ℝ} (_hA : A ≠ 0) (_hB : B ≠ 0) (_hC : C ≠ 0)
    (_hD : D ≠ 0) (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA6 A B C D 0 b p * koszulA6 A B C D m p m -
        koszulA6 A B C D m b p * koszulA6 A B C D 0 p m -
        a6StructConstLocal m 0 p * koszulA6 A B C D p b m) = ricciA6Val A B C D 0 b := by
  fin_cases b <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
    koszulA6, a6StructConstLocal, ricciA6Val]
  all_goals field_simp [_hA, _hB, _hC, _hD]
  all_goals ring

private theorem ricciA6_sum_row1 {A B C D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA6 A B C D 1 b p * koszulA6 A B C D m p m -
        koszulA6 A B C D m b p * koszulA6 A B C D 1 p m -
        a6StructConstLocal m 1 p * koszulA6 A B C D p b m) = ricciA6Val A B C D 1 b := by
  fin_cases b <;> simp only [koszulA6, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    one_div, mul_zero, zero_sub, a6StructConstLocal, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Fin.sum_univ_four, zero_mul, add_zero, zero_add, sub_zero, neg_zero,
    ricciA6Val]
  field_simp [hA, hD]; ring

private theorem ricciA6_sum_row2 {A B C D : ℝ} (_hA : A ≠ 0) (_hB : B ≠ 0) (_hC : C ≠ 0)
    (_hD : D ≠ 0) (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA6 A B C D 2 b p * koszulA6 A B C D m p m -
        koszulA6 A B C D m b p * koszulA6 A B C D 2 p m -
        a6StructConstLocal m 2 p * koszulA6 A B C D p b m) = ricciA6Val A B C D 2 b := by
  fin_cases b <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
    koszulA6, a6StructConstLocal, ricciA6Val]
  all_goals field_simp [_hA, _hB, _hC, _hD]
  all_goals ring

private theorem ricciA6_sum_row3 {A B C D : ℝ} (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA6 A B C D 3 b p * koszulA6 A B C D m p m -
        koszulA6 A B C D m b p * koszulA6 A B C D 3 p m -
        a6StructConstLocal m 3 p * koszulA6 A B C D p b m) = ricciA6Val A B C D 3 b := by
  fin_cases b <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
    koszulA6, a6StructConstLocal, ricciA6Val]; ring

/-- Koszul Ricci curvature of `diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![A, B, C, D]`
in `frameA6`. -/
theorem ricciOfForm_frameA6_diagBasisBilin (a1 a3 a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (a b : Fin 4) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    LieAlgebra.ricciOfForm (diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![A, B, C, D])
        (isInnerProductForm_diagBasisBilin (frameA6 a1 a3 a4 a5 a6) hw)
        (frameA6 a1 a3 a4 a5 a6 a) (frameA6 a1 a3 a4 a5 a6 b) =
      match a, b with
      | 0, 0 => -B / (2 * D)
      | 1, 1 => -(A * C - B ^ 2) / (2 * A * D)
      | 2, 2 => C ^ 2 / (2 * B * D)
      | 3, 3 => -(B / (2 * A) + C / (2 * B))
      | _, _ => 0 := by
  intro hw
  change _ = ricciA6Val A B C D a b
  refine ricciA6_of_sum a1 a3 a4 a5 a6 hA hB hC hD a b ?_
  match a with
  | 0 => exact ricciA6_sum_row0 hA.ne' hB.ne' hC.ne' hD.ne' b
  | 1 => exact ricciA6_sum_row1 hA.ne' hD.ne' b
  | 2 => exact ricciA6_sum_row2 hA.ne' hB.ne' hC.ne' hD.ne' b
  | 3 => exact ricciA6_sum_row3 b

/-- Every diagonal form `diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![A, B, C, D]` with positive
weights belongs to the Ricci-diagonal locus `𝒟_α` (`IsRicciDiagonalInFrame`). -/
theorem isRicciDiagonalInFrame_frameA6 (a1 a3 a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    IsRicciDiagonalInFrame (frameA6 a1 a3 a4 a5 a6)
      (diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![A, B, C, D])
      (isInnerProductForm_diagBasisBilin (frameA6 a1 a3 a4 a5 a6) hw) := by
  intro hw
  rw [isRicciDiagonalInFrame_diagBasisBilin_iff]
  intro i j hij
  rw [ricciOfForm_frameA6_diagBasisBilin a1 a3 a4 a5 a6 hA hB hC hD i j]
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Ricci flow ODE equivalence for class A6** (`main.tex:562–564`): a positive diagonal family
`t ↦ diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![A t, B t, C t, D t]` satisfies the Lie-algebraic
Ricci flow equation on `s` if and only if
`A' = B / D`, `B' = (A C - B²) / (A D)`, `C' = -C² / (B D)`, `D' = B / A + C / B`. -/
theorem isMetricFlowOn_frameA6_iff (a1 a3 a4 a5 a6 : ℝ) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hpos : ∀ t ∈ s, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    let hw : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, D t] : Fin 4 → ℝ) i := by
      intro t ht i; obtain ⟨hA, hB, hC, hD⟩ := hpos t ht; fin_cases i <;> assumption
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin (frameA6 a1 a3 a4 a5 a6) (hw t ht)) ↔
      ∀ t ∈ s,
        HasDerivAt A (B t / D t) t ∧
        HasDerivAt B ((A t * C t - B t ^ 2) / (A t * D t)) t ∧
        HasDerivAt C (-C t ^ 2 / (B t * D t)) t ∧
        HasDerivAt D (B t / A t + C t / B t) t := by
  intro hw
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff _ _ _ hw]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hA, hB, hC, hD⟩ := hpos t ht
    obtain ⟨_, hdiag⟩ := h t ht
    have h0 := hdiag 0; have h1 := hdiag 1; have h2 := hdiag 2; have h3 := hdiag 3
    rw [ricciOfForm_frameA6_diagBasisBilin a1 a3 a4 a5 a6 hA hB hC hD 0 0] at h0
    rw [ricciOfForm_frameA6_diagBasisBilin a1 a3 a4 a5 a6 hA hB hC hD 1 1] at h1
    rw [ricciOfForm_frameA6_diagBasisBilin a1 a3 a4 a5 a6 hA hB hC hD 2 2] at h2
    rw [ricciOfForm_frameA6_diagBasisBilin a1 a3 a4 a5 a6 hA hB hC hD 3 3] at h3
    simp only [Fin.isValue] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h0.congr_deriv (by ring)
    · exact h1.congr_deriv (by ring)
    · exact h2.congr_deriv (by ring)
    · exact h3.congr_deriv (by ring)
  · obtain ⟨hA, hB, hC, hD⟩ := hpos t ht
    obtain ⟨hdA, hdB, hdC, hdD⟩ := h t ht
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [ricciOfForm_frameA6_diagBasisBilin a1 a3 a4 a5 a6 hA hB hC hD i j]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [ricciOfForm_frameA6_diagBasisBilin a1 a3 a4 a5 a6 hA hB hC hD i i]
      fin_cases i
      · refine hdA.congr_deriv (by
          simp only [Fin.zero_eta, Fin.isValue]; field_simp [hD.ne'])
      · refine hdB.congr_deriv (by
          simp only [Fin.mk_one, Fin.isValue]; field_simp [hA.ne', hD.ne'])
      · refine hdC.congr_deriv (by
          simp only [Fin.reduceFinMk, Fin.isValue]; field_simp [hB.ne', hD.ne'])
      · refine hdD.congr_deriv (by
          simp only [Fin.reduceFinMk, Fin.isValue]; field_simp [hA.ne', hB.ne'])

/-! #### 2.2 Closed-Form Power-Law Solution and Smooth Ricci Flow for Class A6 -/

/-- Scale parameter `E₀ = λ₂ / (λ₁ λ₄)` in class **A6** (`main.tex:570`). -/
def a6ParamE0 (lam1 lam2 lam4 : ℝ) : ℝ := lam2 / (lam1 * lam4)

/-- Scale parameter `F₀ = λ₃ / (λ₂ λ₄)` in class **A6** (`main.tex:570`). -/
def a6ParamF0 (lam2 lam3 lam4 : ℝ) : ℝ := lam3 / (lam2 * lam4)

/-- Explicit closed-form Ricci flow weights `(A(t), B(t), C(t), D(t))` for class **A6**
(`main.tex:567–570`). -/
def ricciFlowWeightsA6 (lam1 lam2 lam3 lam4 t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let E0 := a6ParamE0 lam1 lam2 lam4
  let F0 := a6ParamF0 lam2 lam3 lam4
  (lam1 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ),
   lam2 * (3 * E0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ),
   lam3 * (3 * F0 * t + 1) ^ (-1 / 3 : ℝ),
   lam4 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ))

/-- Maximal backward-time margin `δ = min(1 / (3 E₀), 1 / (3 F₀)) > 0` for class **A6**. -/
def a6Horizon (lam1 lam2 lam3 lam4 : ℝ) : ℝ :=
  min (1 / (3 * a6ParamE0 lam1 lam2 lam4)) (1 / (3 * a6ParamF0 lam2 lam3 lam4))

/-- Positivity of the backward-time margin `a6Horizon` for positive initial weights. -/
theorem a6Horizon_pos {lam1 lam2 lam3 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    0 < a6Horizon lam1 lam2 lam3 lam4 := by
  unfold a6Horizon a6ParamE0 a6ParamF0; exact lt_min (by positivity) (by positivity)

private theorem a6Factors_pos {lam1 lam2 lam3 lam4 t : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (ht : t ∈ Ioi (-a6Horizon lam1 lam2 lam3 lam4)) :
    0 < 3 * a6ParamE0 lam1 lam2 lam4 * t + 1 ∧ 0 < 3 * a6ParamF0 lam2 lam3 lam4 * t + 1 := by
  have hE : 0 < a6ParamE0 lam1 lam2 lam4 := by unfold a6ParamE0; positivity
  have hF : 0 < a6ParamF0 lam2 lam3 lam4 := by unfold a6ParamF0; positivity
  have ht1 : -(1 / (3 * a6ParamE0 lam1 lam2 lam4)) < t :=
    lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht
  have ht2 : -(1 / (3 * a6ParamF0 lam2 lam3 lam4)) < t :=
    lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht
  refine ⟨?_, ?_⟩
  · have hmul :=
      (mul_lt_mul_iff_of_pos_left (by positivity : 0 < 3 * a6ParamE0 lam1 lam2 lam4)).mpr ht1
    rw [mul_neg, mul_one_div_cancel (by positivity)] at hmul; linarith
  · have hmul :=
      (mul_lt_mul_iff_of_pos_left (by positivity : 0 < 3 * a6ParamF0 lam2 lam3 lam4)).mpr ht2
    rw [mul_neg, mul_one_div_cancel (by positivity)] at hmul; linarith

/-- Verification that `ricciFlowWeightsA6` is positive, smooth (`C^∞`), starts at
`(λ₁, λ₂, λ₃, λ₄)`, and satisfies the exact A6 Ricci flow ODEs on `(-δ, ∞)` (`main.tex:562–570`). -/
theorem isMetricFlowOn_ricciFlowWeightsA6 {lam1 lam2 lam3 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    let δ := a6Horizon lam1 lam2 lam3 lam4
    let w := ricciFlowWeightsA6 lam1 lam2 lam3 lam4
    (∀ t ∈ Ioi (-δ), 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2) ∧
    (w 0 = (lam1, lam2, lam3, lam4)) ∧
    (ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ))) ∧
    (∀ t ∈ Ioi (-δ),
      HasDerivAt (fun s ↦ (w s).1) ((w t).2.1 / (w t).2.2.2) t ∧
      HasDerivAt (fun s ↦ (w s).2.1)
        (((w t).1 * (w t).2.2.1 - (w t).2.1 ^ 2) / ((w t).1 * (w t).2.2.2)) t ∧
      HasDerivAt (fun s ↦ (w s).2.2.1) (-(w t).2.2.1 ^ 2 / ((w t).2.1 * (w t).2.2.2)) t ∧
      HasDerivAt (fun s ↦ (w s).2.2.2)
        ((w t).2.1 / (w t).1 + (w t).2.2.1 / (w t).2.1) t) := by
  intro δ w
  let E0 := a6ParamE0 lam1 lam2 lam4
  let F0 := a6ParamF0 lam2 lam3 lam4
  have hpos : ∀ t ∈ Ioi (-δ), 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 := by
    intro t ht; obtain ⟨hu, hv⟩ := a6Factors_pos hlam1 hlam2 hlam3 hlam4 ht
    refine ⟨mul_pos hlam1 (Real.rpow_pos_of_pos hu _),
      mul_pos (mul_pos hlam2 (Real.rpow_pos_of_pos hu _)) (Real.rpow_pos_of_pos hv _),
      mul_pos hlam3 (Real.rpow_pos_of_pos hv _),
      mul_pos (mul_pos hlam4 (Real.rpow_pos_of_pos hu _)) (Real.rpow_pos_of_pos hv _)⟩
  have h0 : w 0 = (lam1, lam2, lam3, lam4) := by
    simp [w, ricciFlowWeightsA6]
  have hsm_u : ContDiffOn ℝ ∞ (fun t ↦ 3 * E0 * t + 1) (Ioi (-δ)) :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const)
  have hsm_v : ContDiffOn ℝ ∞ (fun t ↦ 3 * F0 * t + 1) (Ioi (-δ)) :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const)
  have hu_ne : ∀ t ∈ Ioi (-δ), 3 * E0 * t + 1 ≠ 0 :=
    fun t ht ↦ (a6Factors_pos hlam1 hlam2 hlam3 hlam4 ht).1.ne'
  have hv_ne : ∀ t ∈ Ioi (-δ), 3 * F0 * t + 1 ≠ 0 :=
    fun t ht ↦ (a6Factors_pos hlam1 hlam2 hlam3 hlam4 ht).2.ne'
  have hsmooth : ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ)) :=
    ⟨contDiffOn_const.mul (hsm_u.rpow_const_of_ne hu_ne),
     (contDiffOn_const.mul (hsm_u.rpow_const_of_ne hu_ne)).mul (hsm_v.rpow_const_of_ne hv_ne),
     contDiffOn_const.mul (hsm_v.rpow_const_of_ne hv_ne),
     (contDiffOn_const.mul (hsm_u.rpow_const_of_ne hu_ne)).mul (hsm_v.rpow_const_of_ne hv_ne)⟩
  have hode : ∀ t ∈ Ioi (-δ),
      HasDerivAt (fun s ↦ (w s).1) ((w t).2.1 / (w t).2.2.2) t ∧
      HasDerivAt (fun s ↦ (w s).2.1)
        (((w t).1 * (w t).2.2.1 - (w t).2.1 ^ 2) / ((w t).1 * (w t).2.2.2)) t ∧
      HasDerivAt (fun s ↦ (w s).2.2.1) (-(w t).2.2.1 ^ 2 / ((w t).2.1 * (w t).2.2.2)) t ∧
      HasDerivAt (fun s ↦ (w s).2.2.2)
        ((w t).2.1 / (w t).1 + (w t).2.2.1 / (w t).2.1) t := by
    intro t ht
    obtain ⟨hu, hv⟩ := a6Factors_pos hlam1 hlam2 hlam3 hlam4 ht
    set u : ℝ := 3 * E0 * t + 1
    set v : ℝ := 3 * F0 * t + 1
    have hdu : HasDerivAt (fun s ↦ 3 * E0 * s + 1) (3 * E0) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 * E0)).add_const 1
    have hdv : HasDerivAt (fun s ↦ 3 * F0 * s + 1) (3 * F0) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 * F0)).add_const 1
    have hdu_p1 := hdu.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hu.ne')
    have hdu_m1 := hdu.rpow_const (p := (-1 / 3 : ℝ)) (Or.inl hu.ne')
    have hdv_p1 := hdv.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hv.ne')
    have hdv_m1 := hdv.rpow_const (p := (-1 / 3 : ℝ)) (Or.inl hv.ne')
    have hu_cancel : u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hu]; norm_num
    have hv_cancel : v ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hv]; norm_num
    have hu_exp1 : (1 / 3 : ℝ) - 1 = (-1 / 3 : ℝ) + (-1 / 3 : ℝ) := by norm_num
    have hu_exp2 :
        (-1 / 3 : ℝ) - 1 = (-1 / 3 : ℝ) + (-1 / 3 : ℝ) + (-1 / 3 : ℝ) + (-1 / 3 : ℝ) := by
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hdu_p1.const_mul lam1).congr_deriv ?_
      change lam1 * (3 * E0 * (1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1)) =
        (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) /
          (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ))
      rw [hu_exp1, Real.rpow_add hu]
      have h1 : lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) /
          (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) =
          (lam2 / lam4) * u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ) := by
        have hv1 : v ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
        have hu1 : u ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
        rw [div_eq_iff (by positivity)]
        calc lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) =
              (lam2 / lam4) * u ^ (-1 / 3 : ℝ) * (u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ)) *
                (lam4 * v ^ (1 / 3 : ℝ)) := by rw [hu_cancel]; field_simp [hlam4.ne']
          _ = (lam2 / lam4) * u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ) *
                (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) := by ring
      rw [h1]; dsimp only [E0, a6ParamE0]; field_simp [hlam1.ne', hlam4.ne']
    · refine ((hdu_m1.const_mul lam2).mul hdv_p1).congr_deriv ?_
      change (lam2 * (3 * E0 * (-1 / 3 : ℝ) * u ^ ((-1 / 3 : ℝ) - 1))) * v ^ (1 / 3 : ℝ) +
          (lam2 * u ^ (-1 / 3 : ℝ)) * (3 * F0 * (1 / 3 : ℝ) * v ^ ((1 / 3 : ℝ) - 1)) =
        ((lam1 * u ^ (1 / 3 : ℝ)) * (lam3 * v ^ (-1 / 3 : ℝ)) -
          (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) ^ 2) /
          ((lam1 * u ^ (1 / 3 : ℝ)) * (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)))
      rw [hu_exp2, hu_exp1, Real.rpow_add hu, Real.rpow_add hu, Real.rpow_add hu, Real.rpow_add hv]
      have hA_ne : lam1 * u ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      have hD_ne : lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff (mul_ne_zero hA_ne hD_ne)]
      have h1 : (lam1 * u ^ (1 / 3 : ℝ)) * (lam3 * v ^ (-1 / 3 : ℝ)) =
          lam2 * u ^ (-1 / 3 : ℝ) *
            (3 * F0 * (1 / 3 : ℝ) * (v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ))) *
            ((lam1 * u ^ (1 / 3 : ℝ)) * (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ))) := by
        dsimp only [F0, a6ParamF0]
        calc (lam1 * u ^ (1 / 3 : ℝ)) * (lam3 * v ^ (-1 / 3 : ℝ)) =
              (lam1 * lam3) * (u ^ (-1 / 3 : ℝ) * (u ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ))) *
                (v ^ (-1 / 3 : ℝ) * (v ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ))) := by
              linear_combination -lam1 * lam3 * u ^ (1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ) *
                (hu_cancel + u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) * hv_cancel)
          _ = lam2 * u ^ (-1 / 3 : ℝ) *
                (3 * (lam3 / (lam2 * lam4)) * (1 / 3 : ℝ) *
                  (v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ))) *
                ((lam1 * u ^ (1 / 3 : ℝ)) * (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ))) := by
              field_simp [hlam2.ne', hlam4.ne']
      have h2 : (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) ^ 2 =
          -(lam2 * (3 * E0 * (-1 / 3 : ℝ) *
            (u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ))) *
            v ^ (1 / 3 : ℝ) *
            ((lam1 * u ^ (1 / 3 : ℝ)) * (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)))) := by
        dsimp only [E0, a6ParamE0]
        calc (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) ^ 2 =
              lam2 ^ 2 * (u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ) *
                (u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ)) * (u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ))) *
                (v ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) := by
              rw [hu_cancel]; ring
          _ = -(lam2 * (3 * (lam2 / (lam1 * lam4)) * (-1 / 3 : ℝ) *
                (u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ))) *
                v ^ (1 / 3 : ℝ) *
                ((lam1 * u ^ (1 / 3 : ℝ)) * (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)))) := by
              field_simp [hlam1.ne', hlam4.ne']
      linarith
    · refine (hdv_m1.const_mul lam3).congr_deriv ?_
      change lam3 * (3 * F0 * (-1 / 3 : ℝ) * v ^ ((-1 / 3 : ℝ) - 1)) =
        -(lam3 * v ^ (-1 / 3 : ℝ)) ^ 2 /
          ((lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) *
            (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)))
      rw [hu_exp2, Real.rpow_add hv, Real.rpow_add hv, Real.rpow_add hv]
      have hB_ne : lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      have hD_ne : lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff (mul_ne_zero hB_ne hD_ne)]
      dsimp only [F0, a6ParamF0]
      calc lam3 * (3 * (lam3 / (lam2 * lam4)) * (-1 / 3 : ℝ) *
              (v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ))) *
            (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) *
              (lam4 * u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ))) =
          -(lam3 ^ 2 * (u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ)) *
              (v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ) *
                (v ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) * (v ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)))) := by
            field_simp [hlam2.ne', hlam4.ne']
        _ = -(lam3 * v ^ (-1 / 3 : ℝ)) ^ 2 := by rw [hu_cancel, hv_cancel]; ring
    · refine ((hdu_p1.const_mul lam4).mul hdv_p1).congr_deriv ?_
      change (lam4 * (3 * E0 * (1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1))) * v ^ (1 / 3 : ℝ) +
          (lam4 * u ^ (1 / 3 : ℝ)) * (3 * F0 * (1 / 3 : ℝ) * v ^ ((1 / 3 : ℝ) - 1)) =
        (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) / (lam1 * u ^ (1 / 3 : ℝ)) +
          (lam3 * v ^ (-1 / 3 : ℝ)) / (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ))
      rw [hu_exp1, Real.rpow_add hu, Real.rpow_add hv]
      have hA_ne : lam1 * u ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      have hB_ne : lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      have h1 : lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) / (lam1 * u ^ (1 / 3 : ℝ)) =
          lam4 * (3 * (lam2 / (lam1 * lam4)) * (1 / 3 : ℝ) *
            (u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ))) * v ^ (1 / 3 : ℝ) := by
        rw [div_eq_iff hA_ne]
        calc lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) =
              lam2 * u ^ (-1 / 3 : ℝ) * (u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ)) * v ^ (1 / 3 : ℝ) := by
                rw [hu_cancel]; ring
          _ = lam4 * (3 * (lam2 / (lam1 * lam4)) * (1 / 3 : ℝ) *
                (u ^ (-1 / 3 : ℝ) * u ^ (-1 / 3 : ℝ))) * v ^ (1 / 3 : ℝ) *
                (lam1 * u ^ (1 / 3 : ℝ)) := by
              field_simp [hlam1.ne', hlam4.ne']
      have h2 : lam3 * v ^ (-1 / 3 : ℝ) / (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) =
          lam4 * u ^ (1 / 3 : ℝ) * (3 * (lam3 / (lam2 * lam4)) * (1 / 3 : ℝ) *
            (v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ))) := by
        rw [div_eq_iff hB_ne]
        calc lam3 * v ^ (-1 / 3 : ℝ) =
              lam3 * (u ^ (-1 / 3 : ℝ) * u ^ (1 / 3 : ℝ)) *
                (v ^ (-1 / 3 : ℝ) * (v ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ))) := by
                rw [hu_cancel, hv_cancel]; ring
          _ = lam4 * u ^ (1 / 3 : ℝ) * (3 * (lam3 / (lam2 * lam4)) * (1 / 3 : ℝ) *
                (v ^ (-1 / 3 : ℝ) * v ^ (-1 / 3 : ℝ))) *
                (lam2 * u ^ (-1 / 3 : ℝ) * v ^ (1 / 3 : ℝ)) := by
              field_simp [hlam2.ne', hlam4.ne']
      dsimp only [E0, F0, a6ParamE0, a6ParamF0]
      rw [h1, h2]
  exact ⟨hpos, h0, hsmooth, hode⟩

/-- Canonical global forward smooth Ricci flow metric family on `GroupA6` diagonal in
`frameA6 a1 a3 a4 a5 a6` with initial weights `(λ₁, λ₂, λ₃, λ₄)`. -/
def ricciFlowMetricA6 (a1 a3 a4 a5 a6 lam1 lam2 lam3 lam4 : ℝ)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ) (fun x : GroupA6 ↦ TangentSpace I4Solv x) :=
  let δ := a6Horizon lam1 lam2 lam3 lam4
  let w := ricciFlowWeightsA6 lam1 lam2 lam3 lam4
  let hpos := (isMetricFlowOn_ricciFlowWeightsA6 hlam1 hlam2 hlam3 hlam4).1
  let hb : ∀ t ∈ Ioi (-δ), IsInnerProductForm
      (diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2]) :=
    fun t ht ↦ isInnerProductForm_diagBasisBilin (frameA6 a1 a3 a4 a5 a6) fun i ↦ by
      obtain ⟨hA, hB, hC, hD⟩ := hpos t ht
      match i with | 0 => exact hA | 1 => exact hB | 2 => exact hC | 3 => exact hD
  lieMetricFamilyOn (I := I4Solv)
    (fun t ↦
      diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2])
    (Ioi (-δ)) hb
    (lieLeftInvariantMetric (I := I4Solv)
      (diagBasisBilin (frameA6 a1 a3 a4 a5 a6) ![(w 0).1, (w 0).2.1, (w 0).2.2.1, (w 0).2.2.2])
      (hb 0 (neg_lt_zero.mpr (a6Horizon_pos hlam1 hlam2 hlam3 hlam4))))

/-- `ricciFlowMetricA6` is a smooth Ricci flow on `GroupA6` for all `t ∈ [0, ∞)`
(`main.tex:567`). -/
theorem isSmoothRicciFlowOn_ricciFlowMetricA6 (a1 a3 a4 a5 a6 lam1 lam2 lam3 lam4 : ℝ)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA6 a1 a3 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4) (Ici 0) := by
  dsimp only [ricciFlowMetricA6]
  obtain ⟨hpos, _, hsmooth, hode⟩ :=
    isMetricFlowOn_ricciFlowWeightsA6 hlam1 hlam2 hlam3 hlam4
  exact isSmoothRicciFlowOn_Ici_of_lieMetricFlow (a6Horizon_pos hlam1 hlam2 hlam3 hlam4) _ _
    (fun u v ↦ contDiffOn_diagBasisBilin_four _
      hsmooth.1 hsmooth.2.1 hsmooth.2.2.1 hsmooth.2.2.2 u v)
    ((isMetricFlowOn_frameA6_iff a1 a3 a4 a5 a6 _ _ _ _
      (Ioi (-a6Horizon lam1 lam2 lam3 lam4)) hpos).mpr hode)

/-- Uniqueness on `[0, ∞)`: any positive solution `(A, B, C, D)` of the A6 Ricci flow ODEs on
`[0, ∞)` with initial values `(λ₁, λ₂, λ₃, λ₄)` agrees on `[0, ∞)` with `ricciFlowWeightsA6`. -/
theorem eq_ricciFlowWeightsA6_of_ode {lam1 lam2 lam3 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt A (B t / D t) t ∧
      HasDerivAt B ((A t * C t - B t ^ 2) / (A t * D t)) t ∧
      HasDerivAt C (-C t ^ 2 / (B t * D t)) t ∧
      HasDerivAt D (B t / A t + C t / B t) t) :
    ∀ t ∈ Ici (0 : ℝ),
      (A t, B t, C t, D t) = ricciFlowWeightsA6 lam1 lam2 lam3 lam4 t := by
  let E0 : ℝ := a6ParamE0 lam1 lam2 lam4
  let F0 : ℝ := a6ParamF0 lam2 lam3 lam4
  have hE0 : 0 < E0 := by unfold E0 a6ParamE0; positivity
  have hF0 : 0 < F0 := by unfold F0 a6ParamF0; positivity
  have hABC : ∀ t ∈ Ici (0 : ℝ), A t * B t * C t = lam1 * lam2 * lam3 := fun t ht ↦ by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ A s * B s * C s)
      (fun s hs ↦ by
        obtain ⟨hAs, hBs, _, hDs⟩ := hpos s hs.1
        obtain ⟨hdA, hdB, hdC, _⟩ := hode s hs.1
        convert (hdA.mul hdB).mul hdC using 1
        dsimp only [Pi.mul_apply]; field_simp [hAs.ne', hBs.ne', hDs.ne']; ring) ht
    simpa [h0.1, h0.2.1, h0.2.2.1] using hconst
  have hDCA : ∀ t ∈ Ici (0 : ℝ), D t * C t / A t = lam3 * lam4 / lam1 := fun t ht ↦ by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ D s * C s / A s)
      (fun s hs ↦ by
        obtain ⟨hAs, hBs, _, hDs⟩ := hpos s hs.1
        obtain ⟨hdA, _, hdC, hdD⟩ := hode s hs.1
        convert (hdD.mul hdC).div hdA hAs.ne' using 1
        dsimp only [Pi.mul_apply]; field_simp [hAs.ne', hBs.ne', hDs.ne']; ring) ht
    rw [hconst, h0.1, h0.2.2.1, h0.2.2.2, mul_comm lam4 lam3]
  have hA2BD : ∀ t ∈ Ici (0 : ℝ), A t ^ 2 * B t / D t = lam1 ^ 2 * lam2 / lam4 := fun t ht ↦ by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ A s ^ 2 * B s / D s)
      (fun s hs ↦ by
        obtain ⟨hAs, hBs, _, hDs⟩ := hpos s hs.1
        obtain ⟨hdA, hdB, _, hdD⟩ := hode s hs.1
        have hdA2 : HasDerivAt (fun x ↦ A x ^ 2) (2 * A s * (B s / D s)) s := by
          convert hdA.fun_pow 2 using 1
          rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring
        convert (hdA2.mul hdB).div hdD hDs.ne' using 1
        dsimp only [Pi.mul_apply]; field_simp [hAs.ne', hBs.ne', hDs.ne']; ring) ht
    simpa [h0.1, h0.2.1, h0.2.2.2] using hconst
  have hBCD2 : ∀ t ∈ Ici (0 : ℝ), B t * C t ^ 2 * D t = lam2 * lam3 ^ 2 * lam4 := fun t ht ↦ by
    obtain ⟨hAt, _, _, _⟩ := hpos t ht
    calc B t * C t ^ 2 * D t = (A t * B t * C t) * (D t * C t / A t) := by
          field_simp [hAt.ne']
      _ = (lam1 * lam2 * lam3) * (lam3 * lam4 / lam1) := by rw [hABC t ht, hDCA t ht]
      _ = lam2 * lam3 ^ 2 * lam4 := by field_simp [hlam1.ne']
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hu : 0 < 3 * E0 * t + 1 := by positivity
  have hv : 0 < 3 * F0 * t + 1 := by positivity
  obtain ⟨hAt, hBt, hCt, hDt⟩ := hpos t ht
  have hA_cubed : A t ^ 3 = lam1 ^ 3 * (3 * E0 * t + 1) := by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t)
      (f := fun s ↦ A s ^ 3 - lam1 ^ 3 * (3 * E0 * s + 1))
      (fun s hs ↦ by
        obtain ⟨_, _, _, hDs⟩ := hpos s hs.1
        obtain ⟨hdA, _, _, _⟩ := hode s hs.1
        have hdA3 : HasDerivAt (fun x ↦ A x ^ 3) (3 * A s ^ 2 * (B s / D s)) s := by
          convert hdA.fun_pow 3 using 1
        have hd_lin :
            HasDerivAt (fun x ↦ lam1 ^ 3 * (3 * E0 * x + 1)) (lam1 ^ 3 * (3 * E0)) s :=
          ((((hasDerivAt_id s).const_mul (3 * E0)).add_const 1).const_mul
            (lam1 ^ 3)).congr_deriv (by ring)
        refine (hdA3.sub hd_lin).congr_deriv ?_
        have h1 : 3 * A s ^ 2 * (B s / D s) = 3 * (A s ^ 2 * B s / D s) := by ring
        rw [h1, hA2BD s hs.1]
        dsimp only [E0, a6ParamE0]
        field_simp [hlam1.ne', hlam4.ne']; ring) ht
    have hzero : A 0 ^ 3 - lam1 ^ 3 * (3 * E0 * 0 + 1) = 0 := by rw [h0.1]; ring
    rw [hzero, sub_eq_zero] at hconst
    exact hconst
  have hAt_eq : A t = lam1 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) := by
    have hrhs_pos : 0 < lam1 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) :=
      mul_pos hlam1 (Real.rpow_pos_of_pos hu _)
    have hrhs_cubed : (lam1 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ)) ^ 3 =
        lam1 ^ 3 * (3 * E0 * t + 1) := by
      rw [mul_pow, ← Real.rpow_natCast ((3 * E0 * t + 1) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul hu.le, show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact (pow_left_inj₀ hAt.le hrhs_pos.le (by norm_num : (3 : ℕ) ≠ 0)).mp
      (hA_cubed.trans hrhs_cubed.symm)
  have hC_inv_cubed : (C t)⁻¹ ^ 3 = lam3⁻¹ ^ 3 * (3 * F0 * t + 1) := by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t)
      (f := fun s ↦ (C s)⁻¹ ^ 3 - lam3⁻¹ ^ 3 * (3 * F0 * s + 1))
      (fun s hs ↦ by
        obtain ⟨_, hBs, hCs, hDs⟩ := hpos s hs.1
        obtain ⟨_, _, hdC, _⟩ := hode s hs.1
        have hdCinv : HasDerivAt (fun x ↦ (C x)⁻¹) (1 / (B s * D s)) s := by
          refine (hdC.inv hCs.ne').congr_deriv ?_
          field_simp [hBs.ne', hCs.ne', hDs.ne']
        have hdCinv3 : HasDerivAt (fun x ↦ (C x)⁻¹ ^ 3)
            (3 * (C s)⁻¹ ^ 2 * (1 / (B s * D s))) s := by
          convert hdCinv.fun_pow 3 using 1
        have hd_lin :
            HasDerivAt (fun x ↦ lam3⁻¹ ^ 3 * (3 * F0 * x + 1)) (lam3⁻¹ ^ 3 * (3 * F0)) s :=
          ((((hasDerivAt_id s).const_mul (3 * F0)).add_const 1).const_mul
            (lam3⁻¹ ^ 3)).congr_deriv (by ring)
        refine (hdCinv3.sub hd_lin).congr_deriv ?_
        have h1 : 3 * (C s)⁻¹ ^ 2 * (1 / (B s * D s)) = 3 / (B s * C s ^ 2 * D s) := by
          field_simp [hBs.ne', hCs.ne', hDs.ne']
        rw [h1, hBCD2 s hs.1]
        dsimp only [F0, a6ParamF0]
        field_simp [hlam2.ne', hlam3.ne', hlam4.ne']; ring) ht
    have hzero : (C 0)⁻¹ ^ 3 - lam3⁻¹ ^ 3 * (3 * F0 * 0 + 1) = 0 := by rw [h0.2.2.1]; ring
    rw [hzero, sub_eq_zero] at hconst
    exact hconst
  have hCt_eq : C t = lam3 * (3 * F0 * t + 1) ^ (-1 / 3 : ℝ) := by
    let Crhs : ℝ := lam3 * (3 * F0 * t + 1) ^ (-1 / 3 : ℝ)
    have hCrhs_pos : 0 < Crhs := mul_pos hlam3 (Real.rpow_pos_of_pos hv _)
    have hCrhs_inv_cubed : Crhs⁻¹ ^ 3 = lam3⁻¹ ^ 3 * (3 * F0 * t + 1) := by
      have hinv : Crhs⁻¹ = lam3⁻¹ * (3 * F0 * t + 1) ^ (1 / 3 : ℝ) := by
        dsimp only [Crhs]
        rw [mul_inv, show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hv.le, inv_inv]
      rw [hinv, mul_pow, ← Real.rpow_natCast ((3 * F0 * t + 1) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul hv.le, show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hinv_eq : (C t)⁻¹ = Crhs⁻¹ :=
      (pow_left_inj₀ (inv_pos.mpr hCt).le (inv_pos.mpr hCrhs_pos).le
        (by norm_num : (3 : ℕ) ≠ 0)).mp (hC_inv_cubed.trans hCrhs_inv_cubed.symm)
    exact inv_injective hinv_eq
  have hu_cancel : (3 * E0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hu]; norm_num
  have hv_cancel : (3 * F0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hv]; norm_num
  have hBt_eq :
      B t = lam2 * (3 * E0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ) := by
    have hprod :
        A t * (lam2 * (3 * E0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ)) *
          C t = A t * B t * C t := by
      rw [hABC t ht, hAt_eq, hCt_eq]
      calc (lam1 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ)) *
            (lam2 * (3 * E0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ)) *
            (lam3 * (3 * F0 * t + 1) ^ (-1 / 3 : ℝ))
          = (lam1 * lam2 * lam3) *
              ((3 * E0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * E0 * t + 1) ^ (1 / 3 : ℝ)) *
              ((3 * F0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ)) := by ring
        _ = lam1 * lam2 * lam3 := by rw [hu_cancel, hv_cancel, mul_one, mul_one]
    exact mul_left_cancel₀ hAt.ne' (mul_right_cancel₀ hCt.ne' hprod.symm)
  have hDt_eq :
      D t = lam4 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ) := by
    have hu13_ne : (3 * E0 * t + 1) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have hdiv :
        (lam4 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ)) * C t /
          A t = D t * C t / A t := by
      rw [hDCA t ht, hAt_eq, hCt_eq]
      calc (lam4 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ)) *
            (lam3 * (3 * F0 * t + 1) ^ (-1 / 3 : ℝ)) / (lam1 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ))
          = (lam3 * lam4 / lam1) *
              ((3 * F0 * t + 1) ^ (-1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ)) *
              ((3 * E0 * t + 1) ^ (1 / 3 : ℝ) / (3 * E0 * t + 1) ^ (1 / 3 : ℝ)) := by ring
        _ = lam3 * lam4 / lam1 := by rw [hv_cancel, div_self hu13_ne, mul_one, mul_one]
    have hmul :
        (lam4 * (3 * E0 * t + 1) ^ (1 / 3 : ℝ) * (3 * F0 * t + 1) ^ (1 / 3 : ℝ)) * C t =
          D t * C t := (div_left_inj₀ hAt.ne').mp hdiv
    exact mul_right_cancel₀ hCt.ne' hmul.symm
  exact Prod.ext hAt_eq (Prod.ext hBt_eq (Prod.ext hCt_eq hDt_eq))

/-! #### 2.3 Lemma 7.1, Coordinate-Pair Unique Determination, and Theorem 7.1 -/

/-- Equivalence between the four A6 ratio limit equations (`main.tex:580–583`), the four
polynomial invariants `λ₁² λ₂ / λ₄`, `λ₁ λ₂ λ₃`, `λ₂ λ₃² λ₄`, `λ₃ λ₄ / λ₁`, and the two
independent invariants `λ₁² λ₂ / λ₄` and `λ₃ λ₄ / λ₁`. -/
theorem a6RatioLimits_iff {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2)
    (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4) :
    ((lamBar1 / lam1) *
        (a6ParamE0 lamBar1 lamBar2 lamBar4 / a6ParamE0 lam1 lam2 lam4) ^ (1 / 3 : ℝ) = 1 ∧
      (lamBar2 / lam2) *
        (a6ParamE0 lam1 lam2 lam4 / a6ParamE0 lamBar1 lamBar2 lamBar4) ^ (1 / 3 : ℝ) *
        (a6ParamF0 lamBar2 lamBar3 lamBar4 / a6ParamF0 lam2 lam3 lam4) ^ (1 / 3 : ℝ) = 1 ∧
      (lamBar3 / lam3) *
        (a6ParamF0 lam2 lam3 lam4 / a6ParamF0 lamBar2 lamBar3 lamBar4) ^ (1 / 3 : ℝ) = 1 ∧
      (lamBar4 / lam4) *
        (a6ParamE0 lamBar1 lamBar2 lamBar4 / a6ParamE0 lam1 lam2 lam4) ^ (1 / 3 : ℝ) *
        (a6ParamF0 lamBar2 lamBar3 lamBar4 / a6ParamF0 lam2 lam3 lam4) ^ (1 / 3 : ℝ) = 1) ↔
      (lamBar1 ^ 2 * lamBar2 / lamBar4 = lam1 ^ 2 * lam2 / lam4 ∧
        lamBar3 * lamBar4 / lamBar1 = lam3 * lam4 / lam1) := by
  let E0 := a6ParamE0 lam1 lam2 lam4; let F0 := a6ParamF0 lam2 lam3 lam4
  let EBar0 := a6ParamE0 lamBar1 lamBar2 lamBar4; let FBar0 := a6ParamF0 lamBar2 lamBar3 lamBar4
  have hE0 : 0 < E0 := by unfold E0 a6ParamE0; positivity
  have hF0 : 0 < F0 := by unfold F0 a6ParamF0; positivity
  have hEBar0 : 0 < EBar0 := by unfold EBar0 a6ParamE0; positivity
  have hFBar0 : 0 < FBar0 := by unfold FBar0 a6ParamF0; positivity
  have h1_iff : (lamBar1 / lam1) * (EBar0 / E0) ^ (1 / 3 : ℝ) = 1 ↔
      lamBar1 ^ 2 * lamBar2 / lamBar4 = lam1 ^ 2 * lam2 / lam4 := by
    have hpos_lhs : 0 < (lamBar1 / lam1) ^ 3 * (EBar0 / E0) := by positivity
    have hrew : (lamBar1 / lam1) * (EBar0 / E0) ^ (1 / 3 : ℝ) =
        ((lamBar1 / lam1) ^ 3 * (EBar0 / E0)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrew, rpow_third_eq_one_iff hpos_lhs]
    dsimp only [E0, EBar0, a6ParamE0]
    rw [div_pow, div_div_div_eq, div_mul_div_comm, div_eq_one_iff_eq (by positivity),
      div_eq_div_iff hlamBar4.ne' hlam4.ne']
    constructor <;> intro h
    · have hcancel : lam1 * lamBar1 * (lamBar1 ^ 2 * lamBar2 * lam4) =
          lam1 * lamBar1 * (lam1 ^ 2 * lam2 * lamBar4) := by
        linarith [(show lamBar1 ^ 3 * (lamBar2 * (lam1 * lam4)) =
            lam1 * lamBar1 * (lamBar1 ^ 2 * lamBar2 * lam4) by ring),
          (show lam1 ^ 3 * (lamBar1 * lamBar4 * lam2) =
            lam1 * lamBar1 * (lam1 ^ 2 * lam2 * lamBar4) by ring)]
      exact mul_left_cancel₀ (mul_ne_zero hlam1.ne' hlamBar1.ne') hcancel
    · calc lamBar1 ^ 3 * (lamBar2 * (lam1 * lam4)) =
            lam1 * lamBar1 * (lamBar1 ^ 2 * lamBar2 * lam4) := by ring
        _ = lam1 * lamBar1 * (lam1 ^ 2 * lam2 * lamBar4) := by rw [h]
        _ = lam1 ^ 3 * (lamBar1 * lamBar4 * lam2) := by ring
  have h3_iff : (lamBar3 / lam3) * (F0 / FBar0) ^ (1 / 3 : ℝ) = 1 ↔
      lamBar2 * lamBar3 ^ 2 * lamBar4 = lam2 * lam3 ^ 2 * lam4 := by
    have hpos_lhs : 0 < (lamBar3 / lam3) ^ 3 * (F0 / FBar0) := by positivity
    have hrew : (lamBar3 / lam3) * (F0 / FBar0) ^ (1 / 3 : ℝ) =
        ((lamBar3 / lam3) ^ 3 * (F0 / FBar0)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrew, rpow_third_eq_one_iff hpos_lhs]
    dsimp only [F0, FBar0, a6ParamF0]
    rw [div_pow, div_div_div_eq, div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
    constructor <;> intro h
    · have hcancel : lam3 * lamBar3 * (lamBar2 * lamBar3 ^ 2 * lamBar4) =
          lam3 * lamBar3 * (lam2 * lam3 ^ 2 * lam4) := by
        calc lam3 * lamBar3 * (lamBar2 * lamBar3 ^ 2 * lamBar4) =
              lamBar3 ^ 3 * (lam3 * (lamBar2 * lamBar4)) := by ring
          _ = lam3 ^ 3 * (lam2 * lam4 * lamBar3) := h
          _ = lam3 * lamBar3 * (lam2 * lam3 ^ 2 * lam4) := by ring
      exact mul_left_cancel₀ (mul_ne_zero hlam3.ne' hlamBar3.ne') hcancel
    · calc lamBar3 ^ 3 * (lam3 * (lamBar2 * lamBar4)) =
            lam3 * lamBar3 * (lamBar2 * lamBar3 ^ 2 * lamBar4) := by ring
        _ = lam3 * lamBar3 * (lam2 * lam3 ^ 2 * lam4) := by rw [h]
        _ = lam3 ^ 3 * (lam2 * lam4 * lamBar3) := by ring
  have h2_iff : (lamBar2 / lam2) * (E0 / EBar0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ) = 1 ↔
      lamBar1 * lamBar2 * lamBar3 = lam1 * lam2 * lam3 := by
    have hpos_lhs : 0 < (lamBar2 / lam2) ^ 3 * (E0 / EBar0) * (FBar0 / F0) := by positivity
    have hrew : (lamBar2 / lam2) * (E0 / EBar0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ) =
        ((lamBar2 / lam2) ^ 3 * (E0 / EBar0) * (FBar0 / F0)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrew, rpow_third_eq_one_iff hpos_lhs]
    dsimp only [E0, EBar0, F0, FBar0, a6ParamE0, a6ParamF0]
    have hquot : (lamBar2 / lam2) ^ 3 * (lam2 / (lam1 * lam4) / (lamBar2 / (lamBar1 * lamBar4))) *
        (lamBar3 / (lamBar2 * lamBar4) / (lam3 / (lam2 * lam4))) =
        (lamBar1 * lamBar2 * lamBar3) / (lam1 * lam2 * lam3) := by
      field_simp [hlam1.ne', hlam2.ne', hlam3.ne', hlam4.ne',
        hlamBar1.ne', hlamBar2.ne', hlamBar3.ne', hlamBar4.ne']
    rw [hquot, div_eq_one_iff_eq (by positivity)]
  have h4_iff : (lamBar4 / lam4) * (EBar0 / E0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ) = 1 ↔
      lamBar3 * lamBar4 / lamBar1 = lam3 * lam4 / lam1 := by
    have hpos_lhs : 0 < (lamBar4 / lam4) ^ 3 * (EBar0 / E0) * (FBar0 / F0) := by positivity
    have hrew : (lamBar4 / lam4) * (EBar0 / E0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ) =
        ((lamBar4 / lam4) ^ 3 * (EBar0 / E0) * (FBar0 / F0)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrew, rpow_third_eq_one_iff hpos_lhs]
    dsimp only [E0, EBar0, F0, FBar0, a6ParamE0, a6ParamF0]
    have hquot : (lamBar4 / lam4) ^ 3 * (lamBar2 / (lamBar1 * lamBar4) / (lam2 / (lam1 * lam4))) *
        (lamBar3 / (lamBar2 * lamBar4) / (lam3 / (lam2 * lam4))) =
        (lamBar3 * lamBar4 / lamBar1) / (lam3 * lam4 / lam1) := by
      field_simp [hlam1.ne', hlam2.ne', hlam3.ne', hlam4.ne',
        hlamBar1.ne', hlamBar2.ne', hlamBar3.ne', hlamBar4.ne']
    rw [hquot, div_eq_one_iff_eq (by positivity)]
  rw [h1_iff, h2_iff, h3_iff, h4_iff]
  refine ⟨fun ⟨h1, _, _, h4⟩ ↦ ⟨h1, h4⟩, fun ⟨h1, h4⟩ ↦ ⟨h1, ?_, ?_, h4⟩⟩
  · have hmul : (lamBar1 ^ 2 * lamBar2 / lamBar4) * (lamBar3 * lamBar4 / lamBar1) =
        (lam1 ^ 2 * lam2 / lam4) * (lam3 * lam4 / lam1) := by rw [h1, h4]
    have hL : (lamBar1 ^ 2 * lamBar2 / lamBar4) * (lamBar3 * lamBar4 / lamBar1) =
        lamBar1 * lamBar2 * lamBar3 := by field_simp [hlamBar1.ne', hlamBar4.ne']
    have hR : (lam1 ^ 2 * lam2 / lam4) * (lam3 * lam4 / lam1) =
        lam1 * lam2 * lam3 := by field_simp [hlam1.ne', hlam4.ne']
    linarith
  · have hmul : (lamBar1 ^ 2 * lamBar2 / lamBar4) * (lamBar3 * lamBar4 / lamBar1) ^ 2 =
        (lam1 ^ 2 * lam2 / lam4) * (lam3 * lam4 / lam1) ^ 2 := by rw [h1, h4]
    have hL : (lamBar1 ^ 2 * lamBar2 / lamBar4) * (lamBar3 * lamBar4 / lamBar1) ^ 2 =
        lamBar2 * lamBar3 ^ 2 * lamBar4 := by field_simp [hlamBar1.ne', hlamBar4.ne']
    have hR : (lam1 ^ 2 * lam2 / lam4) * (lam3 * lam4 / lam1) ^ 2 =
        lam2 * lam3 ^ 2 * lam4 := by field_simp [hlam1.ne', hlam4.ne']
    linarith

/-! #### 2.4 Section 7.2 and Theorem 7.1: Frame Transformations and `[g]` in Class A6 -/

/-- Relative frame transition matrix `A = Λ Λ'⁻¹` between two A6 frames (`main.tex:621–626`). -/
def transMatA6 (a b c d e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a, e, 0;
     0, 1, a, 0;
     0, 0, 1, 0;
     b, c, d, 1]

/-- Determinant of `transMatA6 a b c d e` equals `1`. -/
@[simp] theorem det_transMatA6 (a b c d e : ℝ) : (transMatA6 a b c d e).det = 1 := by
  simp [transMatA6, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.succAbove]

/-- **Relative frame transition law** `Λ * Λ'⁻¹ = A` in class **A6** (`main.tex:618–626`). -/
theorem matLambdaA6_mul_inv_eq_transMatA6 (a1 a3 a4 a5 a6 a1' a3' a4' a5' a6' : ℝ) :
    matLambdaA6 a1 a3 a4 a5 a6 * (matLambdaA6 a1' a3' a4' a5' a6')⁻¹ =
      transMatA6 (a1 - a1') (a4 - a4') (a5 - a5' + a1' * a4' - a1' * a4)
        (a6 - a6' + a1' * a5' - a1' * a5 + a1' ^ 2 * a4 - a1' ^ 2 * a4' +
          a3' * a4' - a3' * a4)
        (a3 - a3' + a1' ^ 2 - a1 * a1') := by
  have hunit : IsUnit (matLambdaA6 a1' a3' a4' a5' a6').det :=
    isUnit_det_matLambdaA6 a1' a3' a4' a5' a6'
  let _ : Invertible (matLambdaA6 a1' a3' a4' a5' a6').det := hunit.invertible
  let _ : Invertible (matLambdaA6 a1' a3' a4' a5' a6') := Matrix.invertibleOfDetInvertible _
  refine (Matrix.mul_inv_eq_iff_eq_mul_of_invertible _ _ _).mpr ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matLambdaA6, transMatA6, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **Gram matrix transformation law** `ḡ_α = A ḡ_β Aᵀ` in class **A6** (`main.tex:645–648`). -/
theorem gramMatrix_frameA6_transform {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α β : Module.Basis (Fin 4) ℝ L) (a b c d e ABar BBar CBar DBar : ℝ)
    (hα : ∀ i, α i = ∑ k, transMatA6 a b c d e i k • β k) :
    gramMatrix (diagBasisBilin β ![ABar, BBar, CBar, DBar]) α =
      !![ABar + a ^ 2 * BBar + e ^ 2 * CBar, a * BBar + a * e * CBar, e * CBar,
           b * ABar + a * c * BBar + d * e * CBar;
         a * BBar + a * e * CBar, BBar + a ^ 2 * CBar, a * CBar, c * BBar + a * d * CBar;
         e * CBar, a * CBar, CBar, d * CBar;
         b * ABar + a * c * BBar + d * e * CBar, c * BBar + a * d * CBar, d * CBar,
           b ^ 2 * ABar + c ^ 2 * BBar + d ^ 2 * CBar + DBar] := by
  rw [gramMatrix_frameTransform _ α β (transMatA6 a b c d e) hα, gramMatrix_diagBasisBilin]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [transMatA6, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four] <;> ring

/-- **Ten-term Frobenius norm expansion** `|ḡ - g|²_g` across two A6 frames `α` and `β`
(`main.tex:652–654`). -/
theorem lieBilinDiffNormSq_frameA6_diffFrame {L : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (α β : Module.Basis (Fin 4) ℝ L)
    (a b c d e A B C D ABar BBar CBar DBar : ℝ)
    (hα : ∀ i, α i = ∑ k, transMatA6 a b c d e i k • β k)
    (hb : IsInnerProductForm (diagBasisBilin α ![A, B, C, D])) :
    lieBilinDiffNormSq (diagBasisBilin β ![ABar, BBar, CBar, DBar])
        (diagBasisBilin α ![A, B, C, D]) hb =
      ((A - ABar - a ^ 2 * BBar - e ^ 2 * CBar) / A) ^ 2 +
        ((B - BBar - a ^ 2 * CBar) / B) ^ 2 +
        ((C - CBar) / C) ^ 2 +
        ((b ^ 2 * ABar + c ^ 2 * BBar + d ^ 2 * CBar + DBar - D) / D) ^ 2 +
        2 * (a * BBar + a * e * CBar) ^ 2 / (A * B) +
        2 * (e * CBar) ^ 2 / (A * C) +
        2 * (b * ABar + a * c * BBar + d * e * CBar) ^ 2 / (A * D) +
        2 * (a * CBar) ^ 2 / (B * C) +
        2 * (c * BBar + a * d * CBar) ^ 2 / (B * D) +
        2 * (d * CBar) ^ 2 / (C * D) := by
  have hw := (isInnerProductForm_diagBasisBilin_iff α ![A, B, C, D]).mp hb
  have hA : 0 < A := hw 0; have hB : 0 < B := hw 1
  have hC : 0 < C := hw 2; have hD : 0 < D := hw 3
  rw [lieBilinDiffNormSq_eq_sum_gramMatrix,
    gramMatrix_frameA6_transform α β a b c d e ABar BBar CBar DBar hα, Fin.sum_univ_four]
  simp [Fin.sum_univ_four, weight4_two_a6, weight4_three_a6]
  field_simp [hA.ne', hB.ne', hC.ne', hD.ne']
  ring

private theorem a6_base_ratios_tendsto_zero {lam1 lam2 lam3 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    let w := ricciFlowWeightsA6 lam1 lam2 lam3 lam4
    Tendsto (fun t ↦ (w t).2.2.1 / (w t).2.1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.1 / (w t).1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.2.1 / (w t).1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).1 / (w t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.1 / (w t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.2.1 / (w t).2.2.2) atTop (𝓝 0) := by
  intro w
  let E0 := a6ParamE0 lam1 lam2 lam4; let F0 := a6ParamF0 lam2 lam3 lam4
  have hE0_eq : E0 = a6ParamE0 lam1 lam2 lam4 := rfl
  have hF0_eq : F0 = a6ParamF0 lam2 lam3 lam4 := rfl
  have hE0 : 0 < E0 := by unfold E0 a6ParamE0; positivity
  have hF0 : 0 < F0 := by unfold F0 a6ParamF0; positivity
  have hu_pos : ∀ᶠ t in atTop, 0 < 3 * E0 * t + 1 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by positivity
  have hv_pos : ∀ᶠ t in atTop, 0 < 3 * F0 * t + 1 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by positivity
  have hCB : Tendsto (fun t ↦ (w t).2.2.1 / (w t).2.1) atTop (𝓝 0) := by
    have hlim :=
      ((tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * E0) (α₂ := 1) (β₂ := 3 * F0)
        (p := (1 / 3 : ℝ)) (by positivity) (by positivity)).mul
        (tendsto_linear_rpow_nhds_zero (α := 1) (β := 3 * F0) (p := (-1 / 3 : ℝ))
          (by positivity) (by norm_num))).const_mul (lam3 / lam2)
    rw [mul_zero, mul_zero] at hlim
    refine hlim.congr' ((hu_pos.and hv_pos).mono fun t ⟨hu, hv⟩ ↦ ?_)
    have hu' : 0 < 3 * a6ParamE0 lam1 lam2 lam4 * t + 1 := hu
    have hv' : 0 < 3 * a6ParamF0 lam2 lam3 lam4 * t + 1 := hv
    dsimp only [w, ricciFlowWeightsA6]
    rw [hE0_eq, hF0_eq, add_comm 1 (3 * a6ParamE0 lam1 lam2 lam4 * t),
      add_comm 1 (3 * a6ParamF0 lam2 lam3 lam4 * t),
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hu'.le, Real.rpow_neg hv'.le]
    field_simp [hlam2.ne', (Real.rpow_pos_of_pos hu' (1 / 3 : ℝ)).ne',
      (Real.rpow_pos_of_pos hv' (1 / 3 : ℝ)).ne']
  have hBA : Tendsto (fun t ↦ (w t).2.1 / (w t).1) atTop (𝓝 0) := by
    have hlim :=
      ((tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * F0) (α₂ := 1) (β₂ := 3 * E0)
        (p := (1 / 3 : ℝ)) (by positivity) (by positivity)).mul
        (tendsto_linear_rpow_nhds_zero (α := 1) (β := 3 * E0) (p := (-1 / 3 : ℝ))
          (by positivity) (by norm_num))).const_mul (lam2 / lam1)
    rw [mul_zero, mul_zero] at hlim
    refine hlim.congr' ((hu_pos.and hv_pos).mono fun t ⟨hu, hv⟩ ↦ ?_)
    have hu' : 0 < 3 * a6ParamE0 lam1 lam2 lam4 * t + 1 := hu
    have hv' : 0 < 3 * a6ParamF0 lam2 lam3 lam4 * t + 1 := hv
    dsimp only [w, ricciFlowWeightsA6]
    rw [hE0_eq, hF0_eq, add_comm 1 (3 * a6ParamE0 lam1 lam2 lam4 * t),
      add_comm 1 (3 * a6ParamF0 lam2 lam3 lam4 * t),
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hu'.le]
    field_simp [hlam1.ne', (Real.rpow_pos_of_pos hu' (1 / 3 : ℝ)).ne',
      (Real.rpow_pos_of_pos hv' (1 / 3 : ℝ)).ne']
  have hCA : Tendsto (fun t ↦ (w t).2.2.1 / (w t).1) atTop (𝓝 0) := by
    have hmul := hCB.mul hBA; rw [mul_zero] at hmul
    refine hmul.congr' ((hu_pos.and hv_pos).mono fun t ⟨_, _⟩ ↦ ?_)
    have hB_ne : (w t).2.1 ≠ 0 := by dsimp only [w, ricciFlowWeightsA6]; positivity
    field_simp [hB_ne]
  have hAD : Tendsto (fun t ↦ (w t).1 / (w t).2.2.2) atTop (𝓝 0) := by
    have hlim := (tendsto_linear_rpow_nhds_zero (α := 1) (β := 3 * F0) (p := (-1 / 3 : ℝ))
      (by positivity) (by norm_num)).const_mul (lam1 / lam4)
    rw [mul_zero] at hlim
    refine hlim.congr' ((hu_pos.and hv_pos).mono fun t ⟨hu, hv⟩ ↦ ?_)
    have hu' : 0 < 3 * a6ParamE0 lam1 lam2 lam4 * t + 1 := hu
    have hv' : 0 < 3 * a6ParamF0 lam2 lam3 lam4 * t + 1 := hv
    dsimp only [w, ricciFlowWeightsA6]
    rw [hF0_eq, add_comm 1 (3 * a6ParamF0 lam2 lam3 lam4 * t),
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hv'.le]
    set u1 := (3 * a6ParamE0 lam1 lam2 lam4 * t + 1) ^ (1 / 3 : ℝ)
    set v1 := (3 * a6ParamF0 lam2 lam3 lam4 * t + 1) ^ (1 / 3 : ℝ)
    have hu1 : u1 ≠ 0 := (Real.rpow_pos_of_pos hu' _).ne'
    have hv1 : v1 ≠ 0 := (Real.rpow_pos_of_pos hv' _).ne'
    field_simp [hlam4.ne', hu1, hv1]
  have hBD : Tendsto (fun t ↦ (w t).2.1 / (w t).2.2.2) atTop (𝓝 0) := by
    have hlim := (tendsto_linear_rpow_nhds_zero (α := 1) (β := 3 * E0) (p := (-2 / 3 : ℝ))
      (by positivity) (by norm_num)).const_mul (lam2 / lam4)
    rw [mul_zero] at hlim
    refine hlim.congr' ((hu_pos.and hv_pos).mono fun t ⟨hu, hv⟩ ↦ ?_)
    have hu' : 0 < 3 * a6ParamE0 lam1 lam2 lam4 * t + 1 := hu
    have hv' : 0 < 3 * a6ParamF0 lam2 lam3 lam4 * t + 1 := hv
    dsimp only [w, ricciFlowWeightsA6]
    rw [hE0_eq, add_comm 1 (3 * a6ParamE0 lam1 lam2 lam4 * t),
      show (-2 / 3 : ℝ) = -(1 / 3 : ℝ) - (1 / 3 : ℝ) by norm_num, Real.rpow_sub hu',
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hu'.le]
    set u1 := (3 * a6ParamE0 lam1 lam2 lam4 * t + 1) ^ (1 / 3 : ℝ)
    set v1 := (3 * a6ParamF0 lam2 lam3 lam4 * t + 1) ^ (1 / 3 : ℝ)
    have hu1 : u1 ≠ 0 := (Real.rpow_pos_of_pos hu' _).ne'
    have hv1 : v1 ≠ 0 := (Real.rpow_pos_of_pos hv' _).ne'
    field_simp [hlam4.ne', hu1, hv1]
  have hCD : Tendsto (fun t ↦ (w t).2.2.1 / (w t).2.2.2) atTop (𝓝 0) := by
    have hmul := hCB.mul hBD; rw [mul_zero] at hmul
    refine hmul.congr' ((hu_pos.and hv_pos).mono fun t ⟨_, _⟩ ↦ ?_)
    have hB_ne : (w t).2.1 ≠ 0 := by dsimp only [w, ricciFlowWeightsA6]; positivity
    field_simp [hB_ne]
  exact ⟨hCB, hBA, hCA, hAD, hBD, hCD⟩

/-- **Theorem 7.1** (`main.tex:661`): across **any** two A6 frames `α = frameA6 a1 a3 a4 a5 a6` and
`β = frameA6 a1' a3' a4' a5' a6'`, a Ricci flow solution `ḡ` diagonal in `β` with initial weights
`(λ̄₁, λ̄₂, λ̄₃, λ̄₄)` belongs to `[g]` if and only if
`λ̄₁² λ̄₂ / λ̄₄ = λ₁² λ₂ / λ₄` and `λ̄₃ λ̄₄ / λ̄₁ = λ₃ λ₄ / λ₁`. Thus `[g]` is a 2-parameter
family. -/
theorem quasiConvergesTo_frameA6_iff (a1 a3 a4 a5 a6 a1' a3' a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2)
    (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowMetricA6 a1' a3' a4' a5' a6' lamBar1 lamBar2 lamBar3 lamBar4
          hlamBar1 hlamBar2 hlamBar3 hlamBar4)
        (ricciFlowMetricA6 a1 a3 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4) ↔
      lamBar1 ^ 2 * lamBar2 / lamBar4 = lam1 ^ 2 * lam2 / lam4 ∧
        lamBar3 * lamBar4 / lamBar1 = lam3 * lam4 / lam1 := by
  let α := frameA6 a1 a3 a4 a5 a6; let β := frameA6 a1' a3' a4' a5' a6'
  let a : ℝ := a1 - a1'; let b : ℝ := a4 - a4'
  let c : ℝ := a5 - a5' + a1' * a4' - a1' * a4
  let d : ℝ := a6 - a6' + a1' * a5' - a1' * a5 + a1' ^ 2 * a4 - a1' ^ 2 * a4' +
    a3' * a4' - a3' * a4
  let e : ℝ := a3 - a3' + a1' ^ 2 - a1 * a1'
  have hαβ : ∀ i, α i = ∑ k, transMatA6 a b c d e i k • β k := fun i ↦ by
    have htr := (frameTransform_frameTransform basisA6 (matLambdaA6 a1 a3 a4 a5 a6)
      (matLambdaA6 a1' a3' a4' a5' a6') (isUnit_det_matLambdaA6 a1 a3 a4 a5 a6)
      (isUnit_det_matLambdaA6 a1' a3' a4' a5' a6')).2 i
    simpa only [α, β, frameA6_def, matLambdaA6_mul_inv_eq_transMatA6] using htr
  let w := ricciFlowWeightsA6 lam1 lam2 lam3 lam4
  let wBar := ricciFlowWeightsA6 lamBar1 lamBar2 lamBar3 lamBar4
  let δ := a6Horizon lam1 lam2 lam3 lam4; let δBar := a6Horizon lamBar1 lamBar2 lamBar3 lamBar4
  have hδ := a6Horizon_pos hlam1 hlam2 hlam3 hlam4
  have hδBar := a6Horizon_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4
  have hpos := (isMetricFlowOn_ricciFlowWeightsA6 hlam1 hlam2 hlam3 hlam4).1
  have hposBar := (isMetricFlowOn_ricciFlowWeightsA6 hlamBar1 hlamBar2 hlamBar3 hlamBar4).1
  have hpos_ev : ∀ᶠ t in atTop, 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hpos t (lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht)
  let wVec : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ if t ∈ Ioi (-δ) then w t else w 0
  let wBarVec : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ if t ∈ Ioi (-δBar) then wBar t else wBar 0
  have hb : ∀ t : ℝ, IsInnerProductForm
      (diagBasisBilin α ![(wVec t).1, (wVec t).2.1, (wVec t).2.2.1, (wVec t).2.2.2]) :=
    fun t ↦ isInnerProductForm_diagBasisBilin α fun i ↦ by
      have hp : 0 < (wVec t).1 ∧ 0 < (wVec t).2.1 ∧ 0 < (wVec t).2.2.1 ∧ 0 < (wVec t).2.2.2 := by
        dsimp only [wVec]; split_ifs with ht
        · exact hpos t ht
        · exact hpos 0 (neg_lt_zero.mpr hδ)
      obtain ⟨h1, h2, h3, h4⟩ := hp
      match i with | 0 => exact h1 | 1 => exact h2 | 2 => exact h3 | 3 => exact h4
  have hbBar : ∀ t : ℝ, IsInnerProductForm
      (diagBasisBilin β
        ![(wBarVec t).1, (wBarVec t).2.1, (wBarVec t).2.2.1, (wBarVec t).2.2.2]) :=
    fun t ↦ isInnerProductForm_diagBasisBilin β fun i ↦ by
      have hp : 0 < (wBarVec t).1 ∧ 0 < (wBarVec t).2.1 ∧
          0 < (wBarVec t).2.2.1 ∧ 0 < (wBarVec t).2.2.2 := by
        dsimp only [wBarVec]; split_ifs with ht
        · exact hposBar t ht
        · exact hposBar 0 (neg_lt_zero.mpr hδBar)
      obtain ⟨h1, h2, h3, h4⟩ := hp
      match i with | 0 => exact h1 | 1 => exact h2 | 2 => exact h3 | 3 => exact h4
  have hcongr1 : ∀ᶠ t in atTop,
      ricciFlowMetricA6 a1' a3' a4' a5' a6' lamBar1 lamBar2 lamBar3 lamBar4
        hlamBar1 hlamBar2 hlamBar3 hlamBar4 t =
      lieLeftInvariantMetric (I := I4Solv)
        (diagBasisBilin β ![(wBarVec t).1, (wBarVec t).2.1, (wBarVec t).2.2.1, (wBarVec t).2.2.2])
        (hbBar t) := (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
    have ht' : t ∈ Ioi (-δBar) := lt_of_lt_of_le (neg_lt_zero.mpr hδBar) ht
    have hwv : wBarVec t = wBar t := by simp only [wBarVec, ht', ↓reduceIte]
    dsimp only [ricciFlowMetricA6, β]; rw [lieMetricFamilyOn_of_mem _ _ _ _ ht']; simp_rw [hwv]; rfl
  have hcongr2 : ∀ᶠ t in atTop,
      ricciFlowMetricA6 a1 a3 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4 t =
      lieLeftInvariantMetric (I := I4Solv)
        (diagBasisBilin α ![(wVec t).1, (wVec t).2.1, (wVec t).2.2.1, (wVec t).2.2.2])
        (hb t) := (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
    have ht' : t ∈ Ioi (-δ) := lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht
    have hwv : wVec t = w t := by simp only [wVec, ht', ↓reduceIte]
    dsimp only [ricciFlowMetricA6, α]; rw [lieMetricFamilyOn_of_mem _ _ _ _ ht']; simp_rw [hwv]; rfl
  rw [quasiConvergesTo_congr_atTop hcongr1 hcongr2, quasiConvergesTo_lieLeftInvariantMetric_iff]
  simp_rw [lieBilinDiffNormSq_frameA6_diffFrame α β a b c d e _ _ _ _ _ _ _ _ hαβ]
  let t1 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    ((v.1 - vBar.1 - a ^ 2 * vBar.2.1 - e ^ 2 * vBar.2.2.1) / v.1) ^ 2
  let t2 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    ((v.2.1 - vBar.2.1 - a ^ 2 * vBar.2.2.1) / v.2.1) ^ 2
  let t3 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ ((v.2.2.1 - vBar.2.2.1) / v.2.2.1) ^ 2
  let t4 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    ((b ^ 2 * vBar.1 + c ^ 2 * vBar.2.1 + d ^ 2 * vBar.2.2.1 + vBar.2.2.2 - v.2.2.2) /
      v.2.2.2) ^ 2
  let t5 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    2 * (a * vBar.2.1 + a * e * vBar.2.2.1) ^ 2 / (v.1 * v.2.1)
  let t6 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ 2 * (e * vBar.2.2.1) ^ 2 / (v.1 * v.2.2.1)
  let t7 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    2 * (b * vBar.1 + a * c * vBar.2.1 + d * e * vBar.2.2.1) ^ 2 / (v.1 * v.2.2.2)
  let t8 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ 2 * (a * vBar.2.2.1) ^ 2 / (v.2.1 * v.2.2.1)
  let t9 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    2 * (c * vBar.2.1 + a * d * vBar.2.2.1) ^ 2 / (v.2.1 * v.2.2.2)
  let t10 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ 2 * (d * vBar.2.2.1) ^ 2 / (v.2.2.1 * v.2.2.2)
  let t510 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    t5 v vBar + t6 v vBar + t7 v vBar + t8 v vBar + t9 v vBar + t10 v vBar
  let term := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    t1 v vBar + t2 v vBar + t3 v vBar + t4 v vBar + t5 v vBar + t6 v vBar + t7 v vBar +
      t8 v vBar + t9 v vBar + t10 v vBar
  have hnorm_ev : (fun t ↦ term (wVec t) (wBarVec t)) =ᶠ[atTop] (fun t ↦ term (w t) (wBar t)) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      have ht' : t ∈ Ioi (-δ) := lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht
      have htBar' : t ∈ Ioi (-δBar) := lt_of_lt_of_le (neg_lt_zero.mpr hδBar) ht
      simp only [wVec, wBarVec, ht', htBar', ↓reduceIte]
  change Tendsto (fun t ↦ term (wVec t) (wBarVec t)) atTop (𝓝 0) ↔ _
  rw [tendsto_congr' hnorm_ev]
  let E0 := a6ParamE0 lam1 lam2 lam4; let F0 := a6ParamF0 lam2 lam3 lam4
  let EBar0 := a6ParamE0 lamBar1 lamBar2 lamBar4; let FBar0 := a6ParamF0 lamBar2 lamBar3 lamBar4
  have hE0_eq : E0 = a6ParamE0 lam1 lam2 lam4 := rfl
  have hF0_eq : F0 = a6ParamF0 lam2 lam3 lam4 := rfl
  have hEBar0_eq : EBar0 = a6ParamE0 lamBar1 lamBar2 lamBar4 := rfl
  have hFBar0_eq : FBar0 = a6ParamF0 lamBar2 lamBar3 lamBar4 := rfl
  have hE0 : 0 < E0 := by unfold E0 a6ParamE0; positivity
  have hF0 : 0 < F0 := by unfold F0 a6ParamF0; positivity
  have hEBar0 : 0 < EBar0 := by unfold EBar0 a6ParamE0; positivity
  have hFBar0 : 0 < FBar0 := by unfold FBar0 a6ParamF0; positivity
  let L1 := (lamBar1 / lam1) * (EBar0 / E0) ^ (1 / 3 : ℝ)
  let L2 := (lamBar2 / lam2) * (E0 / EBar0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ)
  let L3 := (lamBar3 / lam3) * (F0 / FBar0) ^ (1 / 3 : ℝ)
  let L4 := (lamBar4 / lam4) * (EBar0 / E0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ)
  have h3_ne : (3 : ℝ) ≠ 0 := by norm_num
  have hu_pos : ∀ᶠ t in atTop, 0 < 3 * E0 * t + 1 ∧ 0 < 3 * F0 * t + 1 ∧
      0 < 3 * EBar0 * t + 1 ∧ 0 < 3 * FBar0 * t + 1 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
      ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hlim_A : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 L1) := by
    have hraw := (tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * EBar0) (α₂ := 1) (β₂ := 3 * E0)
      (p := (1 / 3 : ℝ)) (by positivity) (by positivity)).const_mul (lamBar1 / lam1)
    rw [mul_div_mul_left _ _ h3_ne] at hraw
    refine hraw.congr' (hu_pos.mono fun t ⟨hu, _, huB, _⟩ ↦ ?_)
    dsimp only [w, wBar, ricciFlowWeightsA6, L1]
    rw [add_comm 1 (3 * EBar0 * t), add_comm 1 (3 * E0 * t)]; ring
  have hlim_B : Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 L2) := by
    have hraw :=
      ((tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * E0) (α₂ := 1) (β₂ := 3 * EBar0)
        (p := (1 / 3 : ℝ)) (by positivity) (by positivity)).mul
        (tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * FBar0) (α₂ := 1) (β₂ := 3 * F0)
          (p := (1 / 3 : ℝ)) (by positivity) (by positivity))).const_mul (lamBar2 / lam2)
    simp only [mul_div_mul_left _ _ h3_ne] at hraw
    rw [show (lamBar2 / lam2) * ((E0 / EBar0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ)) = L2
      from (mul_assoc _ _ _).symm] at hraw
    refine hraw.congr' (hu_pos.mono fun t ⟨hu, hv, huB, hvB⟩ ↦ ?_)
    have hu' : 0 < 3 * a6ParamE0 lam1 lam2 lam4 * t + 1 := hu
    have hv' : 0 < 3 * a6ParamF0 lam2 lam3 lam4 * t + 1 := hv
    have huB' : 0 < 3 * a6ParamE0 lamBar1 lamBar2 lamBar4 * t + 1 := huB
    have hvB' : 0 < 3 * a6ParamF0 lamBar2 lamBar3 lamBar4 * t + 1 := hvB
    dsimp only [w, wBar, ricciFlowWeightsA6]
    rw [hE0_eq, hF0_eq, hEBar0_eq, hFBar0_eq,
      add_comm 1 (3 * a6ParamE0 lam1 lam2 lam4 * t),
      add_comm 1 (3 * a6ParamE0 lamBar1 lamBar2 lamBar4 * t),
      add_comm 1 (3 * a6ParamF0 lamBar2 lamBar3 lamBar4 * t),
      add_comm 1 (3 * a6ParamF0 lam2 lam3 lam4 * t),
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hu'.le, Real.rpow_neg huB'.le]
    field_simp [(Real.rpow_pos_of_pos hu' (1 / 3 : ℝ)).ne',
      (Real.rpow_pos_of_pos huB' (1 / 3 : ℝ)).ne', (Real.rpow_pos_of_pos hv' (1 / 3 : ℝ)).ne',
      (Real.rpow_pos_of_pos hvB' (1 / 3 : ℝ)).ne']
  have hlim_C : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 L3) := by
    have hraw := (tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * F0) (α₂ := 1) (β₂ := 3 * FBar0)
      (p := (1 / 3 : ℝ)) (by positivity) (by positivity)).const_mul (lamBar3 / lam3)
    rw [mul_div_mul_left _ _ h3_ne] at hraw
    refine hraw.congr' (hu_pos.mono fun t ⟨_, hv, _, hvB⟩ ↦ ?_)
    dsimp only [w, wBar, ricciFlowWeightsA6, L3]
    rw [add_comm 1 (3 * F0 * t), add_comm 1 (3 * FBar0 * t),
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_neg hvB.le]
    field_simp [(Real.rpow_pos_of_pos hv (1 / 3 : ℝ)).ne',
      (Real.rpow_pos_of_pos hvB (1 / 3 : ℝ)).ne']
  have hlim_D : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 L4) := by
    have hraw :=
      ((tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * EBar0) (α₂ := 1) (β₂ := 3 * E0)
        (p := (1 / 3 : ℝ)) (by positivity) (by positivity)).mul
        (tendsto_linear_rpow_ratio (α₁ := 1) (β₁ := 3 * FBar0) (α₂ := 1) (β₂ := 3 * F0)
          (p := (1 / 3 : ℝ)) (by positivity) (by positivity))).const_mul (lamBar4 / lam4)
    simp only [mul_div_mul_left _ _ h3_ne] at hraw
    rw [show (lamBar4 / lam4) * ((EBar0 / E0) ^ (1 / 3 : ℝ) * (FBar0 / F0) ^ (1 / 3 : ℝ)) = L4
      from (mul_assoc _ _ _).symm] at hraw
    refine hraw.congr' (hu_pos.mono fun t ⟨_, _, _, _⟩ ↦ ?_)
    dsimp only [w, wBar, ricciFlowWeightsA6]
    rw [add_comm 1 (3 * EBar0 * t), add_comm 1 (3 * E0 * t),
      add_comm 1 (3 * FBar0 * t), add_comm 1 (3 * F0 * t)]; ring
  obtain ⟨hCB, hBA, hCA, hAD, hBD, hCD⟩ := a6_base_ratios_tendsto_zero hlam1 hlam2 hlam3 hlam4
  have hA_ne : ∀ᶠ t in atTop, (w t).1 ≠ 0 := hpos_ev.mono fun _ h ↦ h.1.ne'
  have hB_ne : ∀ᶠ t in atTop, (w t).2.1 ≠ 0 := hpos_ev.mono fun _ h ↦ h.2.1.ne'
  have hC_ne : ∀ᶠ t in atTop, (w t).2.2.1 ≠ 0 := hpos_ev.mono fun _ h ↦ h.2.2.1.ne'
  have hD_ne : ∀ᶠ t in atTop, (w t).2.2.2 ≠ 0 := hpos_ev.mono fun _ h ↦ h.2.2.2.ne'
  have trans0 : ∀ {f g h : ℝ → ℝ} {L : ℝ}, (∀ᶠ t in atTop, g t ≠ 0) →
      Tendsto (fun t ↦ f t / g t) atTop (𝓝 L) → Tendsto (fun t ↦ g t / h t) atTop (𝓝 0) →
      Tendsto (fun t ↦ f t / h t) atTop (𝓝 0) := fun hg hfg hgh ↦ by
    have hm := hfg.mul hgh; rw [mul_zero] at hm
    exact hm.congr' (hg.mono fun _ ht ↦ div_mul_div_cancel₀ ht)
  have hCBarB_0 : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.1) atTop (𝓝 0) :=
    trans0 hC_ne hlim_C hCB
  have hBBarA_0 : Tendsto (fun t ↦ (wBar t).2.1 / (w t).1) atTop (𝓝 0) :=
    trans0 hB_ne hlim_B hBA
  have hCBarA_0 : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).1) atTop (𝓝 0) :=
    trans0 hC_ne hlim_C hCA
  have hABarD_0 : Tendsto (fun t ↦ (wBar t).1 / (w t).2.2.2) atTop (𝓝 0) :=
    trans0 hA_ne hlim_A hAD
  have hBBarD_0 : Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.2.2) atTop (𝓝 0) :=
    trans0 hB_ne hlim_B hBD
  have hCBarD_0 : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.2) atTop (𝓝 0) :=
    trans0 hC_ne hlim_C hCD
  rw [← a6RatioLimits_iff hlam1 hlam2 hlam3 hlam4 hlamBar1 hlamBar2 hlamBar3 hlamBar4]
  refine ⟨fun hlim ↦ ?_, fun ⟨hL1, hL2, hL3, hL4⟩ ↦ ?_⟩
  · have hnn1' : ∀ᶠ t in atTop, 0 ≤ t1 (w t) (wBar t) := Eventually.of_forall fun _ ↦ sq_nonneg _
    have hnn2 : ∀ᶠ t in atTop, 0 ≤ t2 (w t) (wBar t) := Eventually.of_forall fun _ ↦ sq_nonneg _
    have hnn3 : ∀ᶠ t in atTop, 0 ≤ t3 (w t) (wBar t) := Eventually.of_forall fun _ ↦ sq_nonneg _
    have hnn4 : ∀ᶠ t in atTop, 0 ≤ t4 (w t) (wBar t) := Eventually.of_forall fun _ ↦ sq_nonneg _
    have hnn510 : ∀ᶠ t in atTop, 0 ≤ t510 (w t) (wBar t) :=
      hpos_ev.mono fun _ ⟨h1, h2, h3, h4⟩ ↦ by
        dsimp only [t510, t5, t6, t7, t8, t9, t10]; positivity
    have hlim' : Tendsto (fun t ↦
        (t1 (w t) (wBar t) + t2 (w t) (wBar t) + t3 (w t) (wBar t) + t4 (w t) (wBar t)) +
        t510 (w t) (wBar t)) atTop (𝓝 0) := by
      simpa only [term, t510, add_assoc] using hlim
    have h1234 := tendsto_nonneg_left_of_add
      ((hnn1'.and (hnn2.and (hnn3.and hnn4))).mono fun _ ⟨p1, p2, p3, p4⟩ ↦ by linarith)
      hnn510 hlim'
    have h123 := tendsto_nonneg_left_of_add
      ((hnn1'.and (hnn2.and hnn3)).mono fun _ ⟨p1, p2, p3⟩ ↦ by linarith) hnn4 h1234
    have h12 := tendsto_nonneg_left_of_add
      ((hnn1'.and hnn2).mono fun _ ⟨p1, p2⟩ ↦ by linarith) hnn3 h123
    have hq1 := tendsto_zero_of_sq_tendsto_zero (tendsto_nonneg_left_of_add hnn1' hnn2 h12)
    have hq2 := tendsto_zero_of_sq_tendsto_zero (tendsto_nonneg_right_of_add hnn1' hnn2 h12)
    have hq3 := tendsto_zero_of_sq_tendsto_zero (tendsto_nonneg_right_of_add
      ((hnn1'.and hnn2).mono fun _ ⟨p1, p2⟩ ↦ by linarith) hnn3 h123)
    have hq4 := tendsto_zero_of_sq_tendsto_zero (tendsto_nonneg_right_of_add
      ((hnn1'.and (hnn2.and hnn3)).mono fun _ ⟨p1, p2, p3⟩ ↦ by linarith) hnn4 h1234)
    have hL3_eq : L3 = 1 := by
      have h1 := (tendsto_div_nhds_one_iff_sub hC_ne).mpr hq3
      exact tendsto_nhds_unique hlim_C h1
    have hL2_eq : L2 = 1 := by
      have hsub : Tendsto (fun t ↦ ((w t).2.1 - (wBar t).2.1) / (w t).2.1) atTop (𝓝 0) := by
        have hsum := hq2.add (hCBarB_0.const_mul (a ^ 2))
        simp only [mul_zero, add_zero] at hsum
        refine hsum.congr' (hB_ne.mono fun t hbt ↦ ?_); field_simp [hbt]; ring
      exact tendsto_nhds_unique hlim_B ((tendsto_div_nhds_one_iff_sub hB_ne).mpr hsub)
    have hL1_eq : L1 = 1 := by
      have hsub : Tendsto (fun t ↦ ((w t).1 - (wBar t).1) / (w t).1) atTop (𝓝 0) := by
        have hsum := (hq1.add (hBBarA_0.const_mul (a ^ 2))).add (hCBarA_0.const_mul (e ^ 2))
        simp only [mul_zero, add_zero] at hsum
        refine hsum.congr' (hA_ne.mono fun t hat ↦ ?_); field_simp [hat]; ring
      exact tendsto_nhds_unique hlim_A ((tendsto_div_nhds_one_iff_sub hA_ne).mpr hsub)
    have hL4_eq : L4 = 1 := by
      have hsub : Tendsto (fun t ↦ ((wBar t).2.2.2 - (w t).2.2.2) / (w t).2.2.2) atTop (𝓝 0) := by
        have hsum := hq4.sub (((hABarD_0.const_mul (b ^ 2)).add (hBBarD_0.const_mul (c ^ 2))).add
          (hCBarD_0.const_mul (d ^ 2)))
        simp only [mul_zero, add_zero, sub_zero] at hsum
        refine hsum.congr' (hD_ne.mono fun t hdt ↦ ?_); field_simp [hdt]; ring
      have hsub' : Tendsto (fun t ↦ ((w t).2.2.2 - (wBar t).2.2.2) / (w t).2.2.2) atTop (𝓝 0) := by
        have hneg := hsub.neg; rw [neg_zero] at hneg
        exact hneg.congr' (Eventually.of_forall fun _ ↦ by ring)
      exact tendsto_nhds_unique hlim_D ((tendsto_div_nhds_one_iff_sub hD_ne).mpr hsub')
    exact ⟨hL1_eq, hL2_eq, hL3_eq, hL4_eq⟩
  · have hA_r : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) := hL1 ▸ hlim_A
    have hB_r : Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) := hL2 ▸ hlim_B
    have hC_r : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 1) := hL3 ▸ hlim_C
    have hD_r : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 1) := hL4 ▸ hlim_D
    have ht1 : Tendsto (fun t ↦ t1 (w t) (wBar t)) atTop (𝓝 0) := by
      have hlin := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hA_r).sub
        (hBBarA_0.const_mul (a ^ 2))).sub (hCBarA_0.const_mul (e ^ 2)))
      simp only [sub_self, mul_zero] at hlin
      have hsq := hlin.pow 2; rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr' (hA_ne.mono fun t hat ↦ ?_)
      dsimp only [t1]; congr 1; field_simp [hat]
    have ht2 : Tendsto (fun t ↦ t2 (w t) (wBar t)) atTop (𝓝 0) := by
      have hlin :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hB_r).sub (hCBarB_0.const_mul (a ^ 2))
      simp only [sub_self, mul_zero] at hlin
      have hsq := hlin.pow 2; rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr' (hB_ne.mono fun t hbt ↦ ?_)
      dsimp only [t2]; congr 1; field_simp [hbt]
    have ht3 : Tendsto (fun t ↦ t3 (w t) (wBar t)) atTop (𝓝 0) := by
      have hsq := ((tendsto_div_nhds_one_iff_sub hC_ne).mp hC_r).pow 2
      rw [zero_pow (by norm_num)] at hsq
      exact hsq
    have ht4 : Tendsto (fun t ↦ t4 (w t) (wBar t)) atTop (𝓝 0) := by
      have hlin := (((hABarD_0.const_mul (b ^ 2)).add (hBBarD_0.const_mul (c ^ 2))).add
        (hCBarD_0.const_mul (d ^ 2))).add (hD_r.sub (tendsto_const_nhds (x := (1 : ℝ))))
      simp only [mul_zero, add_zero, sub_self] at hlin
      have hsq := hlin.pow 2; rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr' (hD_ne.mono fun t hdt ↦ ?_)
      dsimp only [t4]; congr 1; field_simp [hdt]; ring
    have ht5 : Tendsto (fun t ↦ t5 (w t) (wBar t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ (a * (wBar t).2.1 + a * e * (wBar t).2.2.1) / (w t).2.1)
          atTop (𝓝 a) := by
        have hsum := (hB_r.const_mul a).add (hCBarB_0.const_mul (a * e))
        rw [mul_one, mul_zero, add_zero] at hsum
        exact hsum.congr' (Eventually.of_forall fun _ ↦ by ring)
      have h2 : Tendsto (fun t ↦ (a * (wBar t).2.1 + a * e * (wBar t).2.2.1) / (w t).1)
          atTop (𝓝 0) := by
        have hsum := (hBBarA_0.const_mul a).add (hCBarA_0.const_mul (a * e))
        rw [mul_zero, mul_zero, add_zero] at hsum
        exact hsum.congr' (Eventually.of_forall fun _ ↦ by ring)
      exact (tendsto_offdiag_term hB_ne hA_ne h1 h2).congr' (Eventually.of_forall fun _ ↦ by
        dsimp only [t5]; ring)
    have ht6 : Tendsto (fun t ↦ t6 (w t) (wBar t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_offdiag_term hC_ne hA_ne hC_r hCBarA_0).const_mul
        (e ^ 2)).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t6]; ring)
    have ht7 : Tendsto (fun t ↦ t7 (w t) (wBar t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦
          (b * (wBar t).1 + a * c * (wBar t).2.1 + d * e * (wBar t).2.2.1) / (w t).1)
          atTop (𝓝 b) := by
        have hsum := ((hA_r.const_mul b).add (hBBarA_0.const_mul (a * c))).add
          (hCBarA_0.const_mul (d * e))
        rw [mul_one, mul_zero, add_zero, mul_zero, add_zero] at hsum
        exact hsum.congr' (Eventually.of_forall fun _ ↦ by ring)
      have h2 : Tendsto (fun t ↦
          (b * (wBar t).1 + a * c * (wBar t).2.1 + d * e * (wBar t).2.2.1) / (w t).2.2.2)
          atTop (𝓝 0) := by
        have hsum := ((hABarD_0.const_mul b).add (hBBarD_0.const_mul (a * c))).add
          (hCBarD_0.const_mul (d * e))
        rw [mul_zero, mul_zero, add_zero, mul_zero, add_zero] at hsum
        exact hsum.congr' (Eventually.of_forall fun _ ↦ by ring)
      exact tendsto_offdiag_term hA_ne hD_ne h1 h2
    have ht8 : Tendsto (fun t ↦ t8 (w t) (wBar t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_offdiag_term hC_ne hB_ne hC_r hCBarB_0).const_mul
        (a ^ 2)).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t8]; ring)
    have ht9 : Tendsto (fun t ↦ t9 (w t) (wBar t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ (c * (wBar t).2.1 + a * d * (wBar t).2.2.1) / (w t).2.1)
          atTop (𝓝 c) := by
        have hsum := (hB_r.const_mul c).add (hCBarB_0.const_mul (a * d))
        rw [mul_one, mul_zero, add_zero] at hsum
        exact hsum.congr' (Eventually.of_forall fun _ ↦ by ring)
      have h2 : Tendsto (fun t ↦ (c * (wBar t).2.1 + a * d * (wBar t).2.2.1) / (w t).2.2.2)
          atTop (𝓝 0) := by
        have hsum := (hBBarD_0.const_mul c).add (hCBarD_0.const_mul (a * d))
        rw [mul_zero, mul_zero, add_zero] at hsum
        exact hsum.congr' (Eventually.of_forall fun _ ↦ by ring)
      exact tendsto_offdiag_term hB_ne hD_ne h1 h2
    have ht10 : Tendsto (fun t ↦ t10 (w t) (wBar t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_offdiag_term hC_ne hD_ne hC_r hCBarD_0).const_mul
        (d ^ 2)).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t10]; ring)
    dsimp only [term]
    simpa only [add_zero] using
      (((((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8).add ht9).add
        ht10)

/-- **Lemma 7.1** (`main.tex:573`): within a fixed diagonalizing frame `α = frameA6 a1 a3 a4 a5 a6`,
a Ricci flow solution `ḡ` with initial weights `(λ̄₁, λ̄₂, λ̄₃, λ̄₄)` belongs to `[g]_α` if and
only if `λ̄₁² λ̄₂ / λ̄₄ = λ₁² λ₂ / λ₄` and `λ̄₃ λ̄₄ / λ̄₁ = λ₃ λ₄ / λ₁` (equivalently the four ratio
equations of `main.tex:580–583`). -/
theorem quasiConvergesTo_frameA6_sameFrame_iff (a1 a3 a4 a5 a6 : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2)
    (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowMetricA6 a1 a3 a4 a5 a6 lamBar1 lamBar2 lamBar3 lamBar4
          hlamBar1 hlamBar2 hlamBar3 hlamBar4)
        (ricciFlowMetricA6 a1 a3 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4) ↔
      lamBar1 ^ 2 * lamBar2 / lamBar4 = lam1 ^ 2 * lam2 / lam4 ∧
        lamBar3 * lamBar4 / lamBar1 = lam3 * lam4 / lam1 :=
  quasiConvergesTo_frameA6_iff a1 a3 a4 a5 a6 a1 a3 a4 a5 a6 hlam1 hlam2 hlam3 hlam4
    hlamBar1 hlamBar2 hlamBar3 hlamBar4

end ClassA6

end Papers.arxiv_1501_00793

end
