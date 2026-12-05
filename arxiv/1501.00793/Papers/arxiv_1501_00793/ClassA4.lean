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

public import Papers.arxiv_1501_00793.ClassesA1ToA2

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Quasi-Convergence of the Ricci Flow on Solvable Class A4

Formalization of Section 5 (class **A4**, `U1[2,1]`) of Songbo Hou, *Quasi-convergence of the
Ricci flow on locally homogeneous closed 4-manifolds* (`arXiv:1501.00793v2`), proved in Lean with
standard Lean axioms:

1. **Diagonalizing 6-parameter frame (`main.tex:343–348`)**: frame matrix `matLambdaA4` (`det = 1`),
   bracket preservation on `GroupA4`, and Koszul Ricci curvature (`Ric_11 = -B/(2 D)`,
   `Ric_22 = B^2/(2 A D)`, `Ric_33 = 0`, `Ric_44 = -B/(2 A)`).
2. **Explicit Ricci flow, ODE uniqueness, and quotient descent (`main.tex:351–353`)**: power-law
   solution `A(t) = lam1 (1 + 3 lam2 t/(lam1 lam4))^{1/3}`,
   `B(t) = lam2 (1 + 3 lam2 t/(lam1 lam4))^{-1/3}`, `C(t) = lam3`,
   `D(t) = lam4 (1 + 3 lam2 t/(lam1 lam4))^{1/3}` on `(-δ, ∞)`, uniqueness
   `eq_ricciFlowWeightsA4_of_ode` on `[0, ∞)`, solving `TauCeti.Manifold.IsSmoothRicciFlowOn` on
   `GroupA4`, and descending to the closed non-abelian 4-manifold
   `CompactManifoldA4 = LatticeA4 \ GroupA4`.
3. **Within-frame and cross-frame `1`-parameter classification (`main.tex:358, 401–445`)**:
   Lemma 5.1 (`[g]_α`), 6-parameter transition `Λ * Λ'⁻¹ = A`, 10-term Frobenius norm formula,
   necessity of `a4' = a4` (`d = 0`), and Theorem 5.1 (`[g]`) on both `GroupA4` and
   `CompactManifoldA4`.

## Main declarations

* `Papers.arxiv_1501_00793.matLambdaA4`, `Papers.arxiv_1501_00793.matTransitionA4`,
  `Papers.arxiv_1501_00793.matLambdaA4_mul_inv`
* `Papers.arxiv_1501_00793.ricciFlowA4`, `Papers.arxiv_1501_00793.ricciFlowA4_def`,
  `Papers.arxiv_1501_00793.isSmoothRicciFlowOn_ricciFlowA4`,
  `Papers.arxiv_1501_00793.eq_ricciFlowWeightsA4_of_ode`
* `Papers.arxiv_1501_00793.ricciFlowA4Quotient`,
  `Papers.arxiv_1501_00793.isSmoothRicciFlowOn_ricciFlowA4Quotient`
* `Papers.arxiv_1501_00793.lieBilinDiffNormSq_frameA4_transition`,
  `Papers.arxiv_1501_00793.lemma_5_1_A4`, `Papers.arxiv_1501_00793.theorem_5_1_A4`,
  `Papers.arxiv_1501_00793.theorem_5_1_A4_quotient`

## Source correspondence

* `main.tex`, Section 5 (lines 335–449).
-/

@[expose] public noncomputable section

open Bundle FiberBundle Filter Function Manifold MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

/-! ### 5. Class A4 (`U1[2,1]`, Section 5 + Quotient Descent to `CompactManifoldA4`) -/

section ClassA4

/-- Diagonalizing frame matrix `Λ` for class **A4** (`main.tex:343–348`). -/
def matLambdaA4 (a1 a2 a3 a4 a5 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, a2, a3, 0],
    ![0, 1, 0, 0],
    ![0, a1, 1, 0],
    ![a4, a5, a6, 1]]

@[simp] theorem matLambdaA4_apply (a1 a2 a3 a4 a5 a6 : ℝ) (i j : Fin 4) :
    matLambdaA4 a1 a2 a3 a4 a5 a6 i j =
      (![![1, a2, a3, 0], ![0, 1, 0, 0], ![0, a1, 1, 0], ![a4, a5, a6, 1]] :
        Fin 4 → Fin 4 → ℝ) i j := rfl

@[simp] theorem det_matLambdaA4 (a1 a2 a3 a4 a5 a6 : ℝ) :
    (matLambdaA4 a1 a2 a3 a4 a5 a6).det = 1 := by
  simp [matLambdaA4_apply, Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]

theorem isUnit_det_matLambdaA4 (a1 a2 a3 a4 a5 a6 : ℝ) :
    IsUnit (matLambdaA4 a1 a2 a3 a4 a5 a6).det := by
  rw [det_matLambdaA4]; exact isUnit_one

/-- Transition matrix `A` from frame `β` to frame `α` in Section 5.2 (`main.tex:405–410`). -/
def matTransitionA4 (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, b, c, 0],
    ![0, 1, 0, 0],
    ![0, a, 1, 0],
    ![d, e, f, 1]]

@[simp] theorem matTransitionA4_apply (a b c d e f : ℝ) (i j : Fin 4) :
    matTransitionA4 a b c d e f i j =
      (![![1, b, c, 0], ![0, 1, 0, 0], ![0, a, 1, 0], ![d, e, f, 1]] :
        Fin 4 → Fin 4 → ℝ) i j := rfl

/-- Exact transition formula `Λ * Λ'⁻¹ = A` (`main.tex:395–410`) with
`a = a1 - a1'`, `b = a2 - a2' + a1' a3' - a1' a3`, `c = a3 - a3'`, `d = a4 - a4'`,
`e = a5 - a5' + a2' a4' - a2' a4 + a1' a6' - a1' a6 + a1' a3' a4 - a1' a3' a4'`,
`f = a6 - a6' + a3' a4' - a3' a4`. -/
theorem matLambdaA4_mul_inv (a1 a2 a3 a4 a5 a6 a1' a2' a3' a4' a5' a6' : ℝ) :
    matLambdaA4 a1 a2 a3 a4 a5 a6 * (matLambdaA4 a1' a2' a3' a4' a5' a6')⁻¹ =
      matTransitionA4
        (a1 - a1')
        (a2 - a2' + a1' * a3' - a1' * a3)
        (a3 - a3')
        (a4 - a4')
        (a5 - a5' + a2' * a4' - a2' * a4 + a1' * a6' - a1' * a6 +
          a1' * a3' * a4 - a1' * a3' * a4')
        (a6 - a6' + a3' * a4' - a3' * a4) := by
  have hmul : matTransitionA4
        (a1 - a1')
        (a2 - a2' + a1' * a3' - a1' * a3)
        (a3 - a3')
        (a4 - a4')
        (a5 - a5' + a2' * a4' - a2' * a4 + a1' * a6' - a1' * a6 +
          a1' * a3' * a4 - a1' * a3' * a4')
        (a6 - a6' + a3' * a4' - a3' * a4) *
      matLambdaA4 a1' a2' a3' a4' a5' a6' =
      matLambdaA4 a1 a2 a3 a4 a5 a6 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matTransitionA4_apply, matLambdaA4_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring
  calc
    matLambdaA4 a1 a2 a3 a4 a5 a6 * (matLambdaA4 a1' a2' a3' a4' a5' a6')⁻¹
      = (matTransitionA4 _ _ _ _ _ _ * matLambdaA4 a1' a2' a3' a4' a5' a6') *
          (matLambdaA4 a1' a2' a3' a4' a5' a6')⁻¹ := by rw [hmul]
    _ = matTransitionA4 _ _ _ _ _ _ *
          (matLambdaA4 a1' a2' a3' a4' a5' a6' * (matLambdaA4 a1' a2' a3' a4' a5' a6')⁻¹) := by
        rw [Matrix.mul_assoc]
    _ = matTransitionA4 _ _ _ _ _ _ := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_det_matLambdaA4 a1' a2' a3' a4' a5' a6'),
          Matrix.mul_one]

/-- Adapted left-invariant frame `α = (Y₁, Y₂, Y₃, Y₄)` on `GroupA4` (`main.tex:341`). -/
def frameA4 (a1 a2 a3 a4 a5 a6 : ℝ) :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv GroupA4) :=
  frameTransform basisA4 (matLambdaA4 a1 a2 a3 a4 a5 a6)
    (isUnit_det_matLambdaA4 a1 a2 a3 a4 a5 a6)

/-- `frameA4 a1 a2 a3 a4 a5 a6` has the exact same Lie brackets and structure constants as
`basisA4`. -/
theorem bracket_frameA4 (a1 a2 a3 a4 a5 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA4 a1 a2 a3 a4 a5 a6 i, frameA4 a1 a2 a3 a4 a5 a6 j⁆ =
      ∑ r : Fin 4, solvStructConst matA4 i j r • frameA4 a1 a2 a3 a4 a5 a6 r := by
  refine frameTransform_lie_bracket basisA4 (solvStructConst matA4)
    (bracket_solvBasis4 matA4) (matLambdaA4 a1 a2 a3 a4 a5 a6)
    (isUnit_det_matLambdaA4 a1 a2 a3 a4 a5 a6) ?_ i j
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp [matLambdaA4_apply, Fin.sum_univ_four, solvStructConst_def, matA4_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      add_lie, lie_add, smul_lie, lie_smul]

private theorem koszulChristoffel_matA4_eval (A B C D : ℝ) (hB : 0 < B) (i j p : Fin 4) :
    koszulChristoffel (solvStructConst matA4) ![A, B, C, D] i j p =
      if (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ p = 3 then -B / (2 * D)
      else if i = 0 ∧ j = 3 ∧ p = 1 then 1 / 2
      else if i = 3 ∧ j = 0 ∧ p = 1 then -1 / 2
      else if (i = 1 ∧ j = 3 ∨ i = 3 ∧ j = 1) ∧ p = 0 then B / (2 * A)
      else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases p <;>
    simp only [koszulChristoffel_def, solvStructConst_def, matA4_def] <;>
    norm_num <;>
    field_simp [hB.ne']

/-- Exact Koszul Ricci curvature on `GroupA4` in `frameA4 a1 a2 a3 a4 a5 a6` for `diagForm4`:
`Ric_11 = -B/(2 D)`, `Ric_22 = B^2/(2 A D)`, `Ric_33 = 0`, `Ric_44 = -B/(2 A)`, and off-diagonal
entries vanish. -/
theorem ricciOfForm_diagForm4_A4 (a1 a2 a3 a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (i j : Fin 4) :
    LieAlgebra.ricciOfForm (diagForm4 (frameA4 a1 a2 a3 a4 a5 a6) A B C D)
      (isInnerProductForm_diagForm4 (frameA4 a1 a2 a3 a4 a5 a6) hA hB hC hD)
      (frameA4 a1 a2 a3 a4 a5 a6 i) (frameA4 a1 a2 a3 a4 a5 a6 j) =
      match i, j with
      | 0, 0 => -B / (2 * D)
      | 1, 1 => B ^ 2 / (2 * A * D)
      | 3, 3 => -B / (2 * A)
      | _, _ => 0 := by
  have h := ricciOfForm_diagBasisBilin_apply (frameA4 a1 a2 a3 a4 a5 a6)
    (solvStructConst matA4) (bracket_frameA4 a1 a2 a3 a4 a5 a6) (w := ![A, B, C, D])
    (hw := fun p ↦ by fin_cases p <;> assumption) i j
  have h' : LieAlgebra.ricciOfForm (diagForm4 (frameA4 a1 a2 a3 a4 a5 a6) A B C D)
      (isInnerProductForm_diagForm4 (frameA4 a1 a2 a3 a4 a5 a6) hA hB hC hD)
      (frameA4 a1 a2 a3 a4 a5 a6 i) (frameA4 a1 a2 a3 a4 a5 a6 j) = _ := h
  rw [h']
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_four, koszulChristoffel_matA4_eval A B C D hB] <;>
    simp [solvStructConst_def, matA4_def] <;>
    field_simp [hA.ne', hB.ne', hC.ne', hD.ne'] <;>
    ring

/-- **Class A4 Ricci flow ODE**: `A' = B/D`, `B' = -B^2/(A D)`, `C' = 0`, `D' = B/A`. -/
theorem isMetricFlowOn_A4_iff (a1 a2 a3 a4 a5 a6 : ℝ) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hw : ∀ t ∈ s, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq)
        (fun t ↦ diagForm4 (frameA4 a1 a2 a3 a4 a5 a6) (A t) (B t) (C t) (D t)) s
        (fun t ht ↦ isInnerProductForm_diagForm4 (frameA4 a1 a2 a3 a4 a5 a6)
          (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) ↔
      ∀ t ∈ s,
        HasDerivAt A (B t / D t) t ∧
        HasDerivAt B (-(B t ^ 2 / (A t * D t))) t ∧
        HasDerivAt C 0 t ∧
        HasDerivAt D (B t / A t) t := by
  rw [isMetricFlowOn_ricci_diagForm4_iff (frameA4 a1 a2 a3 a4 a5 a6) A B C D s hw]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hA, hB, hC, hD⟩ := hw t ht
  have hric := fun i j ↦ ricciOfForm_diagForm4_A4 a1 a2 a3 a4 a5 a6 hA hB hC hD i j
  constructor
  · rintro ⟨_, h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hric 0 0] at h0; convert h0 using 1
      change B t / D t = -2 * (-B t / (2 * D t)); field_simp [hD.ne']
    · rw [hric 1 1] at h1; convert h1 using 1
      change -(B t ^ 2 / (A t * D t)) = -2 * (B t ^ 2 / (2 * A t * D t))
      field_simp [hA.ne', hD.ne']
    · rw [hric 2 2] at h2; simpa using h2
    · rw [hric 3 3] at h3; convert h3 using 1
      change B t / A t = -2 * (-B t / (2 * A t)); field_simp [hA.ne']
  · rintro ⟨hA', hB', hC', hD'⟩
    refine ⟨fun i j hij ↦ ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · rw [hric 0 0]; convert hA' using 1
      change -2 * (-B t / (2 * D t)) = B t / D t; field_simp [hD.ne']
    · rw [hric 1 1]; convert hB' using 1
      change -2 * (B t ^ 2 / (2 * A t * D t)) = -(B t ^ 2 / (A t * D t))
      field_simp [hA.ne', hD.ne']
    · rw [hric 2 2]; simpa using hC'
    · rw [hric 3 3]; convert hD' using 1
      change -2 * (-B t / (2 * A t)) = B t / A t; field_simp [hA.ne']

/-- Explicit **A4** Ricci flow curve `A(t)` (`main.tex:351`):
`A(t) = lam1 (1 + 3 lam2 t / (lam1 lam4))^{1/3}`. -/
def solA4_A (lam1 lam2 lam4 t : ℝ) : ℝ :=
  lam1 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)

theorem solA4_A_def (lam1 lam2 lam4 t : ℝ) :
    solA4_A lam1 lam2 lam4 t =
      lam1 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) := rfl

/-- Explicit **A4** Ricci flow curve `B(t)` (`main.tex:352`):
`B(t) = lam2 (1 + 3 lam2 t / (lam1 lam4))^{-1/3}`. -/
def solA4_B (lam1 lam2 lam4 t : ℝ) : ℝ :=
  lam2 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3)

theorem solA4_B_def (lam1 lam2 lam4 t : ℝ) :
    solA4_B lam1 lam2 lam4 t =
      lam2 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3) := rfl

/-- Explicit **A4** Ricci flow curve `D(t)` (`main.tex:353`):
`D(t) = lam4 (1 + 3 lam2 t / (lam1 lam4))^{1/3}`. -/
def solA4_D (lam1 lam2 lam4 t : ℝ) : ℝ :=
  lam4 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)

theorem solA4_D_def (lam1 lam2 lam4 t : ℝ) :
    solA4_D lam1 lam2 lam4 t =
      lam4 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) := rfl

theorem solA4_base_pos {lam1 lam2 lam4 t : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4)
    (ht : t ∈ Set.Ioi (-(lam1 * lam4 / (3 * lam2)))) :
    0 < 1 + 3 * lam2 / (lam1 * lam4) * t := by
  have hlt : -t < lam1 * lam4 / (3 * lam2) := neg_lt.mp ht
  have hmul : -t * (3 * lam2) < lam1 * lam4 := (lt_div_iff₀ (by positivity : 0 < 3 * lam2)).mp hlt
  have h1' : -1 < 3 * lam2 / (lam1 * lam4) * t := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < lam1 * lam4)]
    linarith
  linarith

theorem solA4_pos {lam1 lam2 lam3 lam4 t : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (ht : t ∈ Set.Ioi (-(lam1 * lam4 / (3 * lam2)))) :
    0 < solA4_A lam1 lam2 lam4 t ∧ 0 < solA4_B lam1 lam2 lam4 t ∧
      0 < lam3 ∧ 0 < solA4_D lam1 lam2 lam4 t := by
  have hb := solA4_base_pos h1 h2 h4 ht
  exact ⟨mul_pos h1 (Real.rpow_pos_of_pos hb _),
    mul_pos h2 (Real.rpow_pos_of_pos hb _), h3,
    mul_pos h4 (Real.rpow_pos_of_pos hb _)⟩

/-- Explicit left-invariant Ricci flow family `g(t)` on `GroupA4` (`main.tex:351–353`)
diagonal in `frameA4 a1 a2 a3 a4 a5 a6` with initial weights `(lam1, lam2, lam3, lam4)`. -/
def ricciFlowA4 (a1 a2 a3 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ)
      (fun x : GroupA4 ↦ TangentSpace I4Solv x) :=
  let δ := lam1 * lam4 / (3 * lam2)
  let b := fun τ ↦ diagForm4 (frameA4 a1 a2 a3 a4 a5 a6)
    (solA4_A lam1 lam2 lam4 τ) (solA4_B lam1 lam2 lam4 τ) lam3 (solA4_D lam1 lam2 lam4 τ)
  have hb : ∀ τ ∈ Set.Ioi (-δ), IsInnerProductForm (b τ) := fun _ hτ ↦
    let h := solA4_pos h1 h2 h3 h4 hτ
    isInnerProductForm_diagForm4 _ h.1 h.2.1 h.2.2.1 h.2.2.2
  lieMetricFamilyOn (I := I4Solv) b (Set.Ioi (-δ)) hb
    (lieLeftInvariantMetric (I := I4Solv) (b 0) (hb 0 (neg_lt_zero.mpr (by positivity))))

/-- Definitional unfolding of `ricciFlowA4`. -/
theorem ricciFlowA4_def (a1 a2 a3 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 =
      let δ := lam1 * lam4 / (3 * lam2)
      let b := fun τ ↦ diagForm4 (frameA4 a1 a2 a3 a4 a5 a6)
        (solA4_A lam1 lam2 lam4 τ) (solA4_B lam1 lam2 lam4 τ) lam3 (solA4_D lam1 lam2 lam4 τ)
      have hb : ∀ τ ∈ Set.Ioi (-δ), IsInnerProductForm (b τ) := fun _ hτ ↦
        let h := solA4_pos h1 h2 h3 h4 hτ
        isInnerProductForm_diagForm4 _ h.1 h.2.1 h.2.2.1 h.2.2.2
      lieMetricFamilyOn (I := I4Solv) b (Set.Ioi (-δ)) hb
        (lieLeftInvariantMetric (I := I4Solv) (b 0) (hb 0 (neg_lt_zero.mpr (by positivity)))) :=
  rfl

theorem ricciFlowA4_of_mem (a1 a2 a3 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Set.Ioi (-(lam1 * lam4 / (3 * lam2)))) :
    ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t =
      lieLeftInvariantMetric (I := I4Solv)
        (diagForm4 (frameA4 a1 a2 a3 a4 a5 a6)
          (solA4_A lam1 lam2 lam4 t) (solA4_B lam1 lam2 lam4 t) lam3 (solA4_D lam1 lam2 lam4 t))
        (let h := solA4_pos h1 h2 h3 h4 ht
         isInnerProductForm_diagForm4 _ h.1 h.2.1 h.2.2.1 h.2.2.2) := by
  rw [ricciFlowA4_def]
  exact lieMetricFamilyOn_of_mem _ _ _ _ ht

/-- `ricciFlowA4` solves `TauCeti.Manifold.IsSmoothRicciFlowOn` on `GroupA4` for `t ∈ [0, ∞)`. -/
theorem isSmoothRicciFlowOn_ricciFlowA4 (a1 a2 a3 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4) (Set.Ici 0) := by
  let δ := lam1 * lam4 / (3 * lam2)
  have hδ : 0 < δ := by positivity
  let base : ℝ → ℝ := fun τ ↦ 1 + 3 * lam2 / (lam1 * lam4) * τ
  have hbase_smooth : ContDiffOn ℝ ∞ base (Set.Ioi (-δ)) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiff_id.contDiffOn)
  have hbase_pos : ∀ τ ∈ Set.Ioi (-δ), base τ ≠ 0 := fun τ hτ ↦
    (solA4_base_pos h1 h2 h4 hτ).ne'
  refine isSmoothRicciFlowOn_Ici_of_lieMetricFlow (I := I4Solv) (G := GroupA4) hδ _ _
    (fun u v ↦ ?_) ?_
  · exact contDiffOn_diagForm4 _
      (contDiffOn_const.mul (hbase_smooth.rpow contDiffOn_const hbase_pos))
      (contDiffOn_const.mul (hbase_smooth.rpow contDiffOn_const hbase_pos))
      contDiffOn_const
      (contDiffOn_const.mul (hbase_smooth.rpow contDiffOn_const hbase_pos))
      u v
  · refine (isMetricFlowOn_A4_iff a1 a2 a3 a4 a5 a6
      (solA4_A lam1 lam2 lam4) (solA4_B lam1 lam2 lam4) (fun _ ↦ lam3)
      (solA4_D lam1 lam2 lam4) (Set.Ioi (-δ))
      (fun _ hτ ↦ solA4_pos h1 h2 h3 h4 hτ)).mpr fun τ hτ ↦ ?_
    have hb := solA4_base_pos h1 h2 h4 hτ
    have hb_ne := hb.ne'
    have hbase_deriv : HasDerivAt base (3 * lam2 / (lam1 * lam4)) τ := by
      simpa [base, mul_one] using
        ((hasDerivAt_id' τ).const_mul (3 * lam2 / (lam1 * lam4))).const_add 1
    have hrpow1 : HasDerivAt (fun s ↦ base s ^ ((1 : ℝ) / 3))
        ((3 * lam2 / (lam1 * lam4)) * ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3 - 1)) τ :=
      hbase_deriv.rpow_const (p := (1 : ℝ) / 3) (Or.inl hb_ne)
    have hrpow2 : HasDerivAt (fun s ↦ base s ^ (-(1 : ℝ) / 3))
        ((3 * lam2 / (lam1 * lam4)) * (-(1 : ℝ) / 3) * base τ ^ (-(1 : ℝ) / 3 - 1)) τ :=
      hbase_deriv.rpow_const (p := -(1 : ℝ) / 3) (Or.inl hb_ne)
    have hbp_ne : base τ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    have hp1 : base τ ^ ((1 : ℝ) / 3 - 1) * base τ ^ ((1 : ℝ) / 3) = base τ ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add hb]; congr 1; norm_num
    have hp2 : base τ ^ (-(1 : ℝ) / 3 - 1) * base τ ^ ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3) =
        (base τ ^ (-(1 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_add hb, ← Real.rpow_add hb, sq, ← Real.rpow_add hb]; congr 1; norm_num
    have hA_eq : solA4_A lam1 lam2 lam4 = fun s ↦ lam1 * base s ^ ((1 : ℝ) / 3) := rfl
    have hB_eq : solA4_B lam1 lam2 lam4 = fun s ↦ lam2 * base s ^ (-(1 : ℝ) / 3) := rfl
    have hD_eq : solA4_D lam1 lam2 lam4 = fun s ↦ lam4 * base s ^ ((1 : ℝ) / 3) := rfl
    refine ⟨?_, ?_, hasDerivAt_const τ lam3, ?_⟩
    · rw [hA_eq]; refine (hrpow1.const_mul lam1).congr_deriv ?_
      change lam1 * ((3 * lam2 / (lam1 * lam4)) * ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3 - 1)) =
        (lam2 * base τ ^ (-(1 : ℝ) / 3)) / (lam4 * base τ ^ ((1 : ℝ) / 3))
      rw [← hp1]
      field_simp [h1.ne', h4.ne', hbp_ne]
    · rw [hB_eq]; refine (hrpow2.const_mul lam2).congr_deriv ?_
      change lam2 * ((3 * lam2 / (lam1 * lam4)) * (-(1 : ℝ) / 3) * base τ ^ (-(1 : ℝ) / 3 - 1)) =
        -((lam2 * base τ ^ (-(1 : ℝ) / 3)) ^ 2 /
          ((lam1 * base τ ^ ((1 : ℝ) / 3)) * (lam4 * base τ ^ ((1 : ℝ) / 3))))
      rw [mul_pow, ← hp2]
      field_simp [h1.ne', h4.ne', hbp_ne]
    · rw [hD_eq]; refine (hrpow1.const_mul lam4).congr_deriv ?_
      change lam4 * ((3 * lam2 / (lam1 * lam4)) * ((1 : ℝ) / 3) * base τ ^ ((1 : ℝ) / 3 - 1)) =
        (lam2 * base τ ^ (-(1 : ℝ) / 3)) / (lam1 * base τ ^ ((1 : ℝ) / 3))
      rw [← hp1]
      field_simp [h1.ne', h4.ne', hbp_ne]

/-- Uniqueness on `[0, ∞)`: any positive solution `(A, B, C, D)` of the **A4** Ricci flow ODEs on
`[0, ∞)` with initial values `(lam1, lam2, lam3, lam4)` agrees on `[0, ∞)` with
`(solA4_A lam1 lam2 lam4 t, solA4_B lam1 lam2 lam4 t, lam3, solA4_D lam1 lam2 lam4 t)`. -/
theorem eq_ricciFlowWeightsA4_of_ode {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt A (B t / D t) t ∧
      HasDerivAt B (-(B t ^ 2 / (A t * D t))) t ∧
      HasDerivAt C 0 t ∧
      HasDerivAt D (B t / A t) t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      A t = solA4_A lam1 lam2 lam4 t ∧
      B t = solA4_B lam1 lam2 lam4 t ∧
      C t = lam3 ∧
      D t = solA4_D lam1 lam2 lam4 t := by
  have hAB : ∀ t ∈ Set.Ici (0 : ℝ), A t * B t = lam1 * lam2 := fun t ht ↦ by
    have hconst := solv_eq_of_hasDerivAt_zero_Ici (f := fun s ↦ A s * B s) (fun s hs ↦ by
      obtain ⟨hAs, _, _, hDs⟩ := hpos s hs
      obtain ⟨hdA, hdB, _, _⟩ := hode s hs
      convert hdA.mul hdB using 1; field_simp [hAs.ne', hDs.ne']; ring) ht
    simpa [h0.1, h0.2.1] using hconst
  have hAD : ∀ t ∈ Set.Ici (0 : ℝ), A t / D t = lam1 / lam4 := fun t ht ↦ by
    have hconst := solv_eq_of_hasDerivAt_zero_Ici (f := fun s ↦ A s / D s) (fun s hs ↦ by
      obtain ⟨hAs, _, _, hDs⟩ := hpos s hs
      obtain ⟨hdA, _, _, hdD⟩ := hode s hs
      convert hdA.div hdD hDs.ne' using 1; field_simp [hAs.ne', hDs.ne']; ring) ht
    simpa [h0.1, h0.2.2.2] using hconst
  have hC : ∀ t ∈ Set.Ici (0 : ℝ), C t = lam3 := fun t ht ↦
    (solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).2.2.1) ht).trans h0.2.2.1
  intro t ht
  have ht_dom : t ∈ Set.Ioi (-(lam1 * lam4 / (3 * lam2))) :=
    lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) ht
  have hb_pos := solA4_base_pos h1 h2 h4 ht_dom
  have hsol_pos := solA4_pos h1 h2 h3 h4 ht_dom
  have hAt_pos : 0 < A t := (hpos t ht).1
  have hA3_eq : A t ^ 3 = lam1 ^ 3 + (3 * lam1 ^ 2 * lam2 / lam4) * t := by
    let rate : ℝ := 3 * lam1 ^ 2 * lam2 / lam4
    have hd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun τ ↦ A τ ^ 3 - (lam1 ^ 3 + rate * τ)) 0 s := fun s hs ↦ by
      obtain ⟨hAs, _, _, hDs⟩ := hpos s hs
      have hdA3 : HasDerivAt (fun τ ↦ A τ ^ 3) (3 * A s ^ 2 * (B s / D s)) s := by
        simpa using (hode s hs).1.fun_pow 3
      have hrate_s : 3 * A s ^ 2 * (B s / D s) = rate := by
        have hABs := hAB s hs
        have hADs := hAD s hs
        have hBs : B s = lam1 * lam2 / A s := (eq_div_iff_mul_eq hAs.ne').mpr (by linarith)
        have hDs_inv : D s = lam4 / lam1 * A s := by
          field_simp [h1.ne', h4.ne', hDs.ne'] at hADs ⊢; exact hADs.symm
        rw [hBs, hDs_inv]; dsimp [rate]; field_simp [hAs.ne', h1.ne', h4.ne']
      have hd_lin : HasDerivAt (fun τ ↦ lam1 ^ 3 + rate * τ) rate s := by
        simpa using ((hasDerivAt_id' s).const_mul rate).const_add (lam1 ^ 3)
      rw [hrate_s] at hdA3
      simpa only [sub_self] using hdA3.fun_sub hd_lin
    have hconst := solv_eq_of_hasDerivAt_zero_Ici hd ht
    simp only [mul_zero, add_zero, h0.1, sub_self] at hconst
    linarith
  have hsolA3_eq : solA4_A lam1 lam2 lam4 t ^ 3 =
      lam1 ^ 3 + (3 * lam1 ^ 2 * lam2 / lam4) * t := by
    dsimp [solA4_A]
    rw [mul_pow, ← Real.rpow_natCast ((1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hb_pos.le, show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp [h1.ne', h4.ne']
  have hA_eq : A t = solA4_A lam1 lam2 lam4 t := by
    have hfac : (A t - solA4_A lam1 lam2 lam4 t) *
        (A t ^ 2 + A t * solA4_A lam1 lam2 lam4 t + solA4_A lam1 lam2 lam4 t ^ 2) = 0 := by
      linear_combination hA3_eq - hsolA3_eq
    have hquad_pos :
        0 < A t ^ 2 + A t * solA4_A lam1 lam2 lam4 t + solA4_A lam1 lam2 lam4 t ^ 2 := by
      have hA_sol_pos : 0 < solA4_A lam1 lam2 lam4 t := hsol_pos.1
      positivity
    linarith [(mul_eq_zero.mp hfac).resolve_right hquad_pos.ne']
  have hB_eq : B t = solA4_B lam1 lam2 lam4 t := by
    have hABt := hAB t ht
    have hsol_AB : solA4_A lam1 lam2 lam4 t * solA4_B lam1 lam2 lam4 t = lam1 * lam2 := by
      dsimp [solA4_A, solA4_B]
      rw [show lam1 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) *
          (lam2 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3)) =
          lam1 * lam2 * ((1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) *
            (1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3)) by ring,
        ← Real.rpow_add hb_pos, show (1 : ℝ) / 3 + -(1 : ℝ) / 3 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    rw [hA_eq] at hABt
    exact mul_left_cancel₀ hsol_pos.1.ne' (hABt.trans hsol_AB.symm)
  have hD_eq : D t = solA4_D lam1 lam2 lam4 t := by
    have hADt := hAD t ht
    have hsol_AD : solA4_A lam1 lam2 lam4 t / solA4_D lam1 lam2 lam4 t = lam1 / lam4 := by
      dsimp [solA4_A, solA4_D]
      set r := (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)
      have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
      field_simp [hr_ne, h4.ne']
    rw [hA_eq] at hADt
    have hDt_ne : D t ≠ 0 := (hpos t ht).2.2.2.ne'
    have hsolD_ne : solA4_D lam1 lam2 lam4 t ≠ 0 := hsol_pos.2.2.2.ne'
    have hmul : lam1 * D t = lam1 * solA4_D lam1 lam2 lam4 t := by
      have h1' : solA4_A lam1 lam2 lam4 t * lam4 = lam1 * D t := by
        field_simp [hDt_ne, h4.ne'] at hADt; linarith
      have h2' : solA4_A lam1 lam2 lam4 t * lam4 = lam1 * solA4_D lam1 lam2 lam4 t := by
        field_simp [hsolD_ne, h4.ne'] at hsol_AD; linarith
      linarith
    exact mul_left_cancel₀ h1.ne' hmul
  exact ⟨hA_eq, hB_eq, hC t ht, hD_eq⟩

/-- `ricciFlowA4` is invariant under left translation by `LatticeA4`. -/
theorem ricciFlowA4_smul_invariant (a1 a2 a3 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (t : ℝ) (γ : LatticeA4) (x : GroupA4) (v w : TangentSpace I4Solv x) :
    (ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t).inner (γ • x)
        (mfderiv I4Solv I4Solv (γ • ·) x v) (mfderiv I4Solv I4Solv (γ • ·) x w) =
      (ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t).inner x v w := by
  rw [ricciFlowA4_def]
  exact lieMetricFamilyOn_smul_invariant (fun (γ' : LatticeA4) (y : GroupA4) ↦ rfl)
    _ _ _ _ (lieLeftInvariantMetric_smul_invariant (fun (γ' : LatticeA4) (y : GroupA4) ↦ rfl) _ _)
    t γ x v w

/-- Quotient Ricci flow family on the **closed non-abelian locally homogeneous 4-manifold**
`CompactManifoldA4 = LatticeA4 \ GroupA4` induced by `ricciFlowA4`. -/
def ricciFlowA4Quotient (a1 a2 a3 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) (t : ℝ) :
    ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ)
      (fun x : CompactManifoldA4 ↦ TangentSpace I4Solv x) :=
  (ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t).quotient
    (ricciFlowA4_smul_invariant a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t)

theorem ricciFlowA4Quotient_def (a1 a2 a3 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowA4Quotient a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 =
      fun t ↦ (ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t).quotient
        (ricciFlowA4_smul_invariant a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t) :=
  rfl

/-- `ricciFlowA4Quotient` is a smooth Ricci flow on the closed non-abelian 4-manifold
`CompactManifoldA4` for all `t ∈ [0, ∞)`. -/
theorem isSmoothRicciFlowOn_ricciFlowA4Quotient (a1 a2 a3 a4 a5 a6 : ℝ)
    {lam1 lam2 lam3 lam4 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowA4Quotient a1 a2 a3 a4 a5 a6 h1 h2 h3 h4) (Set.Ici 0) :=
  isSmoothRicciFlowOn_quotient
    (g := ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4)
    (fun t ↦ ricciFlowA4_smul_invariant a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 t)
    (isSmoothRicciFlowOn_ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4)

/-- Off-diagonal transition coefficient `b` for class **A4** (`main.tex:401`). -/
def transA4_b (a2 a3 a1' a2' a3' : ℝ) : ℝ :=
  a2 - a2' + a1' * a3' - a1' * a3

/-- Off-diagonal transition coefficient `e` for class **A4** (`main.tex:402`). -/
def transA4_e (a4 a5 a6 a1' a2' a3' a4' a5' a6' : ℝ) : ℝ :=
  a5 - a5' + a2' * a4' - a2' * a4 + a1' * a6' - a1' * a6 +
    a1' * a3' * a4 - a1' * a3' * a4'

/-- Off-diagonal transition coefficient `f` for class **A4** (`main.tex:403`). -/
def transA4_f (a4 a6 a3' a4' a6' : ℝ) : ℝ :=
  a6 - a6' + a3' * a4' - a3' * a4

/-- **Section 5.2 (`A4`, `main.tex:430–433`)**: Gram matrix law `ḡ_α(t) = A ḡ_β(t) Aᵀ`. -/
theorem gramMatrix_frameA4_transition
    (a1 a2 a3 a4 a5 a6 a1' a2' a3' a4' a5' a6' ABar BBar CBar DBar : ℝ) :
    let a := a1 - a1'
    let b := transA4_b a2 a3 a1' a2' a3'
    let c := a3 - a3'
    let d := a4 - a4'
    let e := transA4_e a4 a5 a6 a1' a2' a3' a4' a5' a6'
    let f := transA4_f a4 a6 a3' a4' a6'
    gramMatrix (diagForm4 (frameA4 a1' a2' a3' a4' a5' a6') ABar BBar CBar DBar)
        (frameA4 a1 a2 a3 a4 a5 a6) =
      Matrix.of
        ![![ABar + b ^ 2 * BBar + c ^ 2 * CBar, b * BBar, b * BBar * a + c * CBar,
            d * ABar + b * BBar * e + c * CBar * f],
          ![b * BBar, BBar, a * BBar, e * BBar],
          ![b * BBar * a + c * CBar, a * BBar, a ^ 2 * BBar + CBar, a * BBar * e + f * CBar],
          ![d * ABar + b * BBar * e + c * CBar * f, e * BBar, a * BBar * e + f * CBar,
            d ^ 2 * ABar + e ^ 2 * BBar + f ^ 2 * CBar + DBar]] := by
  have hrel := (frameTransform_frameTransform basisA4 (matLambdaA4 a1 a2 a3 a4 a5 a6)
    (matLambdaA4 a1' a2' a3' a4' a5' a6') (isUnit_det_matLambdaA4 a1 a2 a3 a4 a5 a6)
    (isUnit_det_matLambdaA4 a1' a2' a3' a4' a5' a6')).2
  rw [matLambdaA4_mul_inv] at hrel
  rw [gramMatrix_frameTransform _ (frameA4 a1 a2 a3 a4 a5 a6)
    (frameA4 a1' a2' a3' a4' a5' a6') _ hrel, diagForm4_def, gramMatrix_diagBasisBilin]
  dsimp only
  dsimp only [transA4_b, transA4_e, transA4_f]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, matTransitionA4_apply, Fin.sum_univ_four] <;>
    ring

/-- **Section 5.2 (`A4`, `main.tex:437–439`)**: exact 10-term Frobenius norm expansion between
metrics diagonal in `frameA4 a1' a2' a3' a4' a5' a6'` and `frameA4 a1 a2 a3 a4 a5 a6`. -/
theorem lieBilinDiffNormSq_frameA4_transition
    (a1 a2 a3 a4 a5 a6 a1' a2' a3' a4' a5' a6' A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm (diagForm4 (frameA4 a1 a2 a3 a4 a5 a6) A B C D)) :
    let a := a1 - a1'
    let b := transA4_b a2 a3 a1' a2' a3'
    let c := a3 - a3'
    let d := a4 - a4'
    let e := transA4_e a4 a5 a6 a1' a2' a3' a4' a5' a6'
    let f := transA4_f a4 a6 a3' a4' a6'
    lieBilinDiffNormSq (diagForm4 (frameA4 a1' a2' a3' a4' a5' a6') ABar BBar CBar DBar)
        (diagForm4 (frameA4 a1 a2 a3 a4 a5 a6) A B C D) hb =
      ((ABar + b ^ 2 * BBar + c ^ 2 * CBar - A) / A) ^ 2 +
        ((B - BBar) / B) ^ 2 +
        ((C - CBar - a ^ 2 * BBar) / C) ^ 2 +
        ((d ^ 2 * ABar + e ^ 2 * BBar + f ^ 2 * CBar + DBar - D) / D) ^ 2 +
        2 * (b * BBar) ^ 2 / (A * B) +
        2 * (b * BBar * a + c * CBar) ^ 2 / (A * C) +
        2 * (d * ABar + b * BBar * e + c * CBar * f) ^ 2 / (A * D) +
        2 * (a * BBar) ^ 2 / (B * C) +
        2 * (e * BBar) ^ 2 / (B * D) +
        2 * (a * BBar * e + f * CBar) ^ 2 / (C * D) := by
  have hrel := (frameTransform_frameTransform basisA4 (matLambdaA4 a1 a2 a3 a4 a5 a6)
    (matLambdaA4 a1' a2' a3' a4' a5' a6') (isUnit_det_matLambdaA4 a1 a2 a3 a4 a5 a6)
    (isUnit_det_matLambdaA4 a1' a2' a3' a4' a5' a6')).2
  rw [matLambdaA4_mul_inv] at hrel
  have h := lieBilinDiffNormSq_frameTransform_four (frameA4 a1 a2 a3 a4 a5 a6)
    (frameA4 a1' a2' a3' a4' a5' a6') _ hrel A B C D ABar BBar CBar DBar hb
  have hw0 : (![A, B, C, D] : Fin 4 → ℝ) 0 = A := rfl
  have hw1 : (![A, B, C, D] : Fin 4 → ℝ) 1 = B := rfl
  have hw2 : (![A, B, C, D] : Fin 4 → ℝ) 2 = C := rfl
  have hw3 : (![A, B, C, D] : Fin 4 → ℝ) 3 = D := rfl
  have hwb0 : (![ABar, BBar, CBar, DBar] : Fin 4 → ℝ) 0 = ABar := rfl
  have hwb1 : (![ABar, BBar, CBar, DBar] : Fin 4 → ℝ) 1 = BBar := rfl
  have hwb2 : (![ABar, BBar, CBar, DBar] : Fin 4 → ℝ) 2 = CBar := rfl
  have hwb3 : (![ABar, BBar, CBar, DBar] : Fin 4 → ℝ) 3 = DBar := rfl
  simp_rw [diagForm4_def]
  rw [h]
  dsimp only [transA4_b, transA4_e, transA4_f]
  simp [Fin.sum_univ_four, Matrix.mul_apply, matTransitionA4_apply,
    hw0, hw1, hw2, hw3, hwb0, hwb1, hwb2, hwb3]
  ring

/-- **Theorem 5.1 (`A4`, `main.tex:441–445`)**: across ANY two diagonalizing frames
`α = frameA4 a1 a2 a3 a4 a5 a6` and `β = frameA4 a1' a2' a3' a4' a5' a6'`, `QuasiConvergesTo`
forces `a4' = a4` (`d = 0`), and under `a4' = a4` the class `[g]` is a `1`-parameter family
(`lamBar3 = lam3 ∧ lamBar2 / lam2 = (lamBar1 / lam1)⁻¹ ∧ lamBar4 / lam4 = lamBar1 / lam1`, with
`lamBar1 > 0` and `(a1', a2', a3', a5', a6') ∈ ℝ⁵` free). -/
theorem theorem_5_1_A4 (a1 a2 a3 a4 a5 a6 a1' a2' a3' a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowA4 a1' a2' a3' a4' a5' a6' hb1 hb2 hb3 hb4)
        (ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4) ↔
      a4' = a4 ∧ lamBar3 = lam3 ∧
        lamBar2 / lam2 = (lamBar1 / lam1)⁻¹ ∧ lamBar4 / lam4 = lamBar1 / lam1 := by
  let δ := lam1 * lam4 / (3 * lam2)
  let δBar := lamBar1 * lamBar4 / (3 * lamBar2)
  have hδ : 0 < δ := by positivity
  have hδBar : 0 < δBar := by positivity
  let b := fun t ↦ diagForm4 (frameA4 a1 a2 a3 a4 a5 a6)
    (solA4_A lam1 lam2 lam4 t) (solA4_B lam1 lam2 lam4 t) lam3 (solA4_D lam1 lam2 lam4 t)
  let bBar := fun t ↦ diagForm4 (frameA4 a1' a2' a3' a4' a5' a6')
    (solA4_A lamBar1 lamBar2 lamBar4 t) (solA4_B lamBar1 lamBar2 lamBar4 t) lamBar3
    (solA4_D lamBar1 lamBar2 lamBar4 t)
  have hb_ev : ∀ᶠ t in atTop, IsInnerProductForm (b t) := by
    filter_upwards [eventually_gt_atTop (-δ)] with t ht
    let h := solA4_pos h1 h2 h3 h4 ht
    exact isInnerProductForm_diagForm4 _ h.1 h.2.1 h.2.2.1 h.2.2.2
  have hbBar_ev : ∀ᶠ t in atTop, IsInnerProductForm (bBar t) := by
    filter_upwards [eventually_gt_atTop (-δBar)] with t ht
    let h := solA4_pos hb1 hb2 hb3 hb4 ht
    exact isInnerProductForm_diagForm4 _ h.1 h.2.1 h.2.2.1 h.2.2.2
  let a := a1 - a1'
  let b_tr := transA4_b a2 a3 a1' a2' a3'
  let c := a3 - a3'
  let d := a4 - a4'
  let e := transA4_e a4 a5 a6 a1' a2' a3' a4' a5' a6'
  let f := transA4_f a4 a6 a3' a4' a6'
  let κ := 3 * lam2 / (lam1 * lam4)
  let κBar := 3 * lamBar2 / (lamBar1 * lamBar4)
  have hκ : 0 < κ := by positivity
  have hκBar : 0 < κBar := by positivity
  let term7 : ℝ → ℝ := fun t ↦
    2 * (d * solA4_A lamBar1 lamBar2 lamBar4 t +
      b_tr * solA4_B lamBar1 lamBar2 lamBar4 t * e + c * lamBar3 * f) ^ 2 /
      (solA4_A lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t)
  let rest : ℝ → ℝ := fun t ↦
    ((solA4_A lamBar1 lamBar2 lamBar4 t + b_tr ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t +
      c ^ 2 * lamBar3 - solA4_A lam1 lam2 lam4 t) / solA4_A lam1 lam2 lam4 t) ^ 2 +
    ((solA4_B lam1 lam2 lam4 t - solA4_B lamBar1 lamBar2 lamBar4 t) /
      solA4_B lam1 lam2 lam4 t) ^ 2 +
    ((lam3 - lamBar3 - a ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t) / lam3) ^ 2 +
    ((d ^ 2 * solA4_A lamBar1 lamBar2 lamBar4 t + e ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t +
      f ^ 2 * lamBar3 + solA4_D lamBar1 lamBar2 lamBar4 t - solA4_D lam1 lam2 lam4 t) /
      solA4_D lam1 lam2 lam4 t) ^ 2 +
    2 * (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2 /
      (solA4_A lam1 lam2 lam4 t * solA4_B lam1 lam2 lam4 t) +
    2 * (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t * a + c * lamBar3) ^ 2 /
      (solA4_A lam1 lam2 lam4 t * lam3) +
    2 * (a * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2 / (solA4_B lam1 lam2 lam4 t * lam3) +
    2 * (e * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2 /
      (solA4_B lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t) +
    2 * (a * solA4_B lamBar1 lamBar2 lamBar4 t * e + f * lamBar3) ^ 2 /
      (lam3 * solA4_D lam1 lam2 lam4 t)
  rw [quasiConvergesTo_of_eventually_lieLeftInvariantMetric (rhs := fun t ↦ term7 t + rest t)
    hbBar_ev hb_ev
    (by filter_upwards [eventually_gt_atTop (-δBar)] with t ht _
        exact ricciFlowA4_of_mem a1' a2' a3' a4' a5' a6' hb1 hb2 hb3 hb4 ht)
    (by filter_upwards [eventually_gt_atTop (-δ)] with t ht _
        exact ricciFlowA4_of_mem a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 ht)
    (by filter_upwards with t _ hbt
        have h := lieBilinDiffNormSq_frameA4_transition a1 a2 a3 a4 a5 a6 a1' a2' a3' a4' a5' a6'
          (solA4_A lam1 lam2 lam4 t) (solA4_B lam1 lam2 lam4 t) lam3 (solA4_D lam1 lam2 lam4 t)
          (solA4_A lamBar1 lamBar2 lamBar4 t) (solA4_B lamBar1 lamBar2 lamBar4 t) lamBar3
          (solA4_D lamBar1 lamBar2 lamBar4 t) hbt
        rw [h]
        dsimp only [term7, rest]
        ring)]
  have hbase_top : Tendsto (fun t : ℝ ↦ 1 + κ * t) atTop atTop :=
    ((tendsto_id.const_mul_atTop hκ).atTop_add tendsto_const_nhds).congr fun t ↦ add_comm _ _
  have hbaseBar_top : Tendsto (fun t : ℝ ↦ 1 + κBar * t) atTop atTop :=
    ((tendsto_id.const_mul_atTop hκBar).atTop_add tendsto_const_nhds).congr fun t ↦ add_comm _ _
  have hA_top : Tendsto (solA4_A lam1 lam2 lam4) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hbase_top).const_mul_atTop h1
  have hD_top : Tendsto (solA4_D lam1 lam2 lam4) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hbase_top).const_mul_atTop h4
  have hBBar_zero : Tendsto (solA4_B lamBar1 lamBar2 lamBar4) atTop (𝓝 0) := by
    convert Filter.Tendsto.const_mul lamBar2
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hbaseBar_top) using 1
    · ext t; dsimp [solA4_B, κBar]
      rw [show -(1 : ℝ) / 3 = -(1 / 3 : ℝ) by ring, show 3 * lamBar2 / (lamBar1 * lamBar4) * t =
        t * (3 * lamBar2 / (lamBar1 * lamBar4)) by ring]
    · rw [mul_zero]
  have hratio_A : Tendsto (fun t ↦ solA4_A lamBar1 lamBar2 lamBar4 t / solA4_A lam1 lam2 lam4 t)
      atTop (𝓝 ((lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3))) := by
    have hr := (tendsto_linear_ratio_rpow (p := (1 : ℝ) / 3) hκBar hκ).const_mul (lamBar1 / lam1)
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (-δ), eventually_gt_atTop (-δBar)] with t ht htBar
    have hb_pos := solA4_base_pos h1 h2 h4 ht
    have hbBar_pos := solA4_base_pos hb1 hb2 hb4 htBar
    dsimp [solA4_A, κ, κBar]
    rw [Real.div_rpow hbBar_pos.le hb_pos.le]; ring
  have hratio_B : Tendsto (fun t ↦ solA4_B lamBar1 lamBar2 lamBar4 t / solA4_B lam1 lam2 lam4 t)
      atTop (𝓝 ((lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3))) := by
    have hr := (tendsto_linear_ratio_rpow (p := -(1 : ℝ) / 3) hκBar hκ).const_mul (lamBar2 / lam2)
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (-δ), eventually_gt_atTop (-δBar)] with t ht htBar
    have hb_pos := solA4_base_pos h1 h2 h4 ht
    have hbBar_pos := solA4_base_pos hb1 hb2 hb4 htBar
    dsimp [solA4_B, κ, κBar]
    rw [Real.div_rpow hbBar_pos.le hb_pos.le]; ring
  have hratio_D : Tendsto (fun t ↦ solA4_D lamBar1 lamBar2 lamBar4 t / solA4_D lam1 lam2 lam4 t)
      atTop (𝓝 ((lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3))) := by
    have hr := (tendsto_linear_ratio_rpow (p := (1 : ℝ) / 3) hκBar hκ).const_mul (lamBar4 / lam4)
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (-δ), eventually_gt_atTop (-δBar)] with t ht htBar
    have hb_pos := solA4_base_pos h1 h2 h4 ht
    have hbBar_pos := solA4_base_pos hb1 hb2 hb4 htBar
    dsimp [solA4_D, κ, κBar]
    rw [Real.div_rpow hbBar_pos.le hb_pos.le]; ring
  have hterm7_lim : Tendsto term7 atTop
      (𝓝 (2 * d ^ 2 * ((lamBar1 ^ 2 / (lam1 * lam4)) * (κBar / κ) ^ ((2 : ℝ) / 3)))) := by
    have hA_sq : Tendsto (fun t ↦ solA4_A lamBar1 lamBar2 lamBar4 t ^ 2 /
        (solA4_A lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t)) atTop
        (𝓝 ((lamBar1 ^ 2 / (lam1 * lam4)) * (κBar / κ) ^ ((2 : ℝ) / 3))) := by
      have hr := (tendsto_linear_ratio_rpow (p := (2 : ℝ) / 3) hκBar hκ).const_mul
        (lamBar1 ^ 2 / (lam1 * lam4))
      refine hr.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ), eventually_gt_atTop (-δBar)] with t ht htBar
      have hb_pos := solA4_base_pos h1 h2 h4 ht
      have hbBar_pos := solA4_base_pos hb1 hb2 hb4 htBar
      dsimp [solA4_A, solA4_D, κ, κBar]
      rw [Real.div_rpow hbBar_pos.le hb_pos.le]
      have hp_num : ((1 + 3 * lamBar2 / (lamBar1 * lamBar4) * t) ^ ((1 : ℝ) / 3)) ^ 2 =
          (1 + 3 * lamBar2 / (lamBar1 * lamBar4) * t) ^ ((2 : ℝ) / 3) := by
        rw [sq, ← Real.rpow_add hbBar_pos]; congr 1; norm_num
      have hp_den : (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) *
          (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) =
          (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hb_pos]; congr 1; norm_num
      have hnum' : (lamBar1 * (1 + 3 * lamBar2 / (lamBar1 * lamBar4) * t) ^ ((1 : ℝ) / 3)) ^ 2 =
          lamBar1 ^ 2 * (1 + 3 * lamBar2 / (lamBar1 * lamBar4) * t) ^ ((2 : ℝ) / 3) := by
        rw [mul_pow, hp_num]
      have hden' : (lam1 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)) *
          (lam4 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)) =
          (lam1 * lam4) * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((2 : ℝ) / 3) := by
        linear_combination (lam1 * lam4) * hp_den
      rw [hnum', hden']; ring
    have hA_cross : Tendsto (fun t ↦ solA4_A lamBar1 lamBar2 lamBar4 t /
        (solA4_A lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t)) atTop (𝓝 0) := by
      have h1_lim := hratio_A.div_atTop hD_top
      refine h1_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      have hpos := solA4_pos h1 h2 h3 h4 ht
      field_simp [hpos.1.ne', hpos.2.2.2.ne']
    have hAD_top : Tendsto (fun t ↦ solA4_A lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t)
        atTop atTop := Filter.Tendsto.atTop_mul_atTop₀ hA_top hD_top
    have hrem_num : Tendsto (fun t ↦
        b_tr * solA4_B lamBar1 lamBar2 lamBar4 t * e + c * lamBar3 * f)
        atTop (𝓝 (b_tr * 0 * e + c * lamBar3 * f)) :=
      ((tendsto_const_nhds.mul hBBar_zero).mul tendsto_const_nhds).add tendsto_const_nhds
    have hrem_sq : Tendsto (fun t ↦
        (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t * e + c * lamBar3 * f) ^ 2 /
          (solA4_A lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t)) atTop (𝓝 0) :=
      (hrem_num.pow 2).div_atTop hAD_top
    have hcross2 : Tendsto (fun t ↦
        (4 * d * (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t * e + c * lamBar3 * f)) *
          (solA4_A lamBar1 lamBar2 lamBar4 t /
            (solA4_A lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t))) atTop (𝓝 0) := by
      simpa using (hrem_num.const_mul (4 * d)).mul hA_cross
    have htot7' := ((hA_sq.const_mul (2 * d ^ 2)).add hcross2).add (hrem_sq.const_mul 2)
    simp only [mul_zero, add_zero] at htot7'
    refine htot7'.congr' ?_
    filter_upwards [eventually_gt_atTop (-δ)] with t ht
    have hpos := solA4_pos h1 h2 h3 h4 ht
    dsimp [term7]; field_simp [hpos.1.ne', hpos.2.2.2.ne']; ring
  have hd_zero_of_lim : Tendsto (fun t ↦ term7 t + rest t) atTop (𝓝 0) → d = 0 := by
    intro hsum
    have h7_nonneg : ∀ᶠ t in atTop, 0 ≤ term7 t := by
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨hA, _, _, hD⟩ := solA4_pos h1 h2 h3 h4 ht
      dsimp [term7]; positivity
    have hrest_nonneg : ∀ᶠ t in atTop, 0 ≤ rest t := by
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨hA, hB, _, hD⟩ := solA4_pos h1 h2 h3 h4 ht
      dsimp [rest]; positivity
    have h7_lim0 := (tendsto_zero_of_add_nonneg h7_nonneg hrest_nonneg hsum).1
    have heq0 : 2 * d ^ 2 * ((lamBar1 ^ 2 / (lam1 * lam4)) * (κBar / κ) ^ ((2 : ℝ) / 3)) = 0 :=
      tendsto_nhds_unique hterm7_lim h7_lim0
    have hpos_coef : 0 < 2 * ((lamBar1 ^ 2 / (lam1 * lam4)) * (κBar / κ) ^ ((2 : ℝ) / 3)) :=
      mul_pos zero_lt_two (mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hκBar hκ) _))
    have hd2 : d ^ 2 = 0 := by
      have hmul :
          d ^ 2 * (2 * ((lamBar1 ^ 2 / (lam1 * lam4)) * (κBar / κ) ^ ((2 : ℝ) / 3))) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right hpos_coef.ne'
    exact sq_eq_zero_iff.mp hd2
  have hrest_lim_when_d0 (hd0 : d = 0) :
      Tendsto rest atTop
        (𝓝 ((1 - (lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2 +
            (1 - (lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3)) ^ 2 +
            ((lam3 - lamBar3) / lam3) ^ 2 +
            (1 - (lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2)) := by
    have h1_part : Tendsto (fun t ↦
        ((solA4_A lamBar1 lamBar2 lamBar4 t + b_tr ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t +
          c ^ 2 * lamBar3 - solA4_A lam1 lam2 lam4 t) / solA4_A lam1 lam2 lam4 t) ^ 2)
        atTop (𝓝 ((1 - (lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2)) := by
      have htail1 : Tendsto (fun t ↦
          (b_tr ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t + c ^ 2 * lamBar3) /
            solA4_A lam1 lam2 lam4 t) atTop (𝓝 0) :=
        (((tendsto_const_nhds.mul hBBar_zero).add tendsto_const_nhds).div_atTop hA_top)
      have hq := (hratio_A.add htail1).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [add_zero] at hq
      have hq' : Tendsto (fun t ↦
          (solA4_A lamBar1 lamBar2 lamBar4 t + b_tr ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t +
            c ^ 2 * lamBar3 - solA4_A lam1 lam2 lam4 t) / solA4_A lam1 lam2 lam4 t)
          atTop (𝓝 ((lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3) - 1)) := by
        refine hq.congr' ?_
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        have hpos := solA4_pos h1 h2 h3 h4 ht
        field_simp [hpos.1.ne']; ring
      have hsq : ((lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3) - 1) ^ 2 =
          (1 - (lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
      simpa only [hsq] using hq'.pow 2
    have h2_part : Tendsto (fun t ↦
        ((solA4_B lam1 lam2 lam4 t - solA4_B lamBar1 lamBar2 lamBar4 t) /
          solA4_B lam1 lam2 lam4 t) ^ 2)
        atTop (𝓝 ((1 - (lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3)) ^ 2)) := by
      have hq := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio_B
      have hq' : Tendsto (fun t ↦
          (solA4_B lam1 lam2 lam4 t - solA4_B lamBar1 lamBar2 lamBar4 t) /
            solA4_B lam1 lam2 lam4 t)
          atTop (𝓝 (1 - (lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3))) := by
        refine hq.congr' ?_
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        have hpos := solA4_pos h1 h2 h3 h4 ht
        field_simp [hpos.2.1.ne']
      exact hq'.pow 2
    have h3_part : Tendsto (fun t ↦
        ((lam3 - lamBar3 - a ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t) / lam3) ^ 2)
        atTop (𝓝 (((lam3 - lamBar3) / lam3) ^ 2)) := by
      have hq : Tendsto (fun t ↦
          (lam3 - lamBar3 - a ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t) / lam3)
          atTop (𝓝 ((lam3 - lamBar3) / lam3)) := by
        simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hBBar_zero)).div_const lam3)
      exact hq.pow 2
    have h4_part : Tendsto (fun t ↦
        ((d ^ 2 * solA4_A lamBar1 lamBar2 lamBar4 t + e ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t +
          f ^ 2 * lamBar3 + solA4_D lamBar1 lamBar2 lamBar4 t - solA4_D lam1 lam2 lam4 t) /
          solA4_D lam1 lam2 lam4 t) ^ 2)
        atTop (𝓝 ((1 - (lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2)) := by
      have htail4 : Tendsto (fun t ↦
          (e ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t + f ^ 2 * lamBar3) /
            solA4_D lam1 lam2 lam4 t) atTop (𝓝 0) :=
        (((tendsto_const_nhds.mul hBBar_zero).add tendsto_const_nhds).div_atTop hD_top)
      have hq := (hratio_D.add htail4).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [add_zero] at hq
      have hq' : Tendsto (fun t ↦
          (d ^ 2 * solA4_A lamBar1 lamBar2 lamBar4 t + e ^ 2 * solA4_B lamBar1 lamBar2 lamBar4 t +
            f ^ 2 * lamBar3 + solA4_D lamBar1 lamBar2 lamBar4 t - solA4_D lam1 lam2 lam4 t) /
            solA4_D lam1 lam2 lam4 t)
          atTop (𝓝 ((lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3) - 1)) := by
        refine hq.congr' ?_
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        have hpos := solA4_pos h1 h2 h3 h4 ht
        rw [hd0]; field_simp [hpos.2.2.2.ne']; ring
      have hsq : ((lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3) - 1) ^ 2 =
          (1 - (lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
      simpa only [hsq] using hq'.pow 2
    have h5_part : Tendsto (fun t ↦
        2 * (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2 /
          (solA4_A lam1 lam2 lam4 t * solA4_B lam1 lam2 lam4 t)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun t ↦ 2 / (lam1 * lam2) *
          (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := b_tr)).mul hBBar_zero).pow 2).const_mul
          (2 / (lam1 * lam2))
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      have hb_pos := solA4_base_pos h1 h2 h4 ht
      have hab : solA4_A lam1 lam2 lam4 t * solA4_B lam1 lam2 lam4 t = lam1 * lam2 := by
        dsimp [solA4_A, solA4_B]
        rw [show lam1 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) *
            (lam2 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3)) =
            lam1 * lam2 * ((1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3) *
              (1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3)) by ring,
          ← Real.rpow_add hb_pos, show (1 : ℝ) / 3 + -(1 : ℝ) / 3 = 0 by norm_num,
          Real.rpow_zero, mul_one]
      rw [hab]; field_simp [h1.ne', h2.ne']
    have h6_part : Tendsto (fun t ↦
        2 * (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t * a + c * lamBar3) ^ 2 /
          (solA4_A lam1 lam2 lam4 t * lam3)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun t ↦
          2 * (b_tr * solA4_B lamBar1 lamBar2 lamBar4 t * a + c * lamBar3) ^ 2)
          atTop (𝓝 (2 * (b_tr * 0 * a + c * lamBar3) ^ 2)) :=
        tendsto_const_nhds.mul
          ((((tendsto_const_nhds.mul hBBar_zero).mul tendsto_const_nhds).add
            tendsto_const_nhds).pow 2)
      exact hnum.div_atTop (hA_top.atTop_mul_const h3)
    have h8_part : Tendsto (fun t ↦
        2 * (a * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2 /
          (solA4_B lam1 lam2 lam4 t * lam3)) atTop (𝓝 0) := by
      have hlim := ((hratio_B.mul hBBar_zero).const_mul (2 * a ^ 2 / lam3))
      rw [mul_zero, mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      have hpos := solA4_pos h1 h2 h3 h4 ht
      field_simp [hpos.2.1.ne', h3.ne']
    have h9_part : Tendsto (fun t ↦
        2 * (e * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2 /
          (solA4_B lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun t ↦ 2 / (lam2 * lam4) *
          (e * solA4_B lamBar1 lamBar2 lamBar4 t) ^ 2) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := e)).mul hBBar_zero).pow 2).const_mul
          (2 / (lam2 * lam4))
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      have hb_pos := solA4_base_pos h1 h2 h4 ht
      have hbd : solA4_B lam1 lam2 lam4 t * solA4_D lam1 lam2 lam4 t = lam2 * lam4 := by
        dsimp [solA4_B, solA4_D]
        rw [show lam2 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3) *
            (lam4 * (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)) =
            lam2 * lam4 * ((1 + 3 * lam2 / (lam1 * lam4) * t) ^ (-(1 : ℝ) / 3) *
              (1 + 3 * lam2 / (lam1 * lam4) * t) ^ ((1 : ℝ) / 3)) by ring,
          ← Real.rpow_add hb_pos, show -(1 : ℝ) / 3 + (1 : ℝ) / 3 = 0 by norm_num,
          Real.rpow_zero, mul_one]
      rw [hbd]; field_simp [h2.ne', h4.ne']
    have h10_part : Tendsto (fun t ↦
        2 * (a * solA4_B lamBar1 lamBar2 lamBar4 t * e + f * lamBar3) ^ 2 /
          (lam3 * solA4_D lam1 lam2 lam4 t)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun t ↦
          2 * (a * solA4_B lamBar1 lamBar2 lamBar4 t * e + f * lamBar3) ^ 2)
          atTop (𝓝 (2 * (a * 0 * e + f * lamBar3) ^ 2)) :=
        tendsto_const_nhds.mul
          ((((tendsto_const_nhds.mul hBBar_zero).mul tendsto_const_nhds).add
            tendsto_const_nhds).pow 2)
      exact hnum.div_atTop (hD_top.const_mul_atTop h3)
    simpa [rest] using
      ((((((((h1_part.add h2_part).add h3_part).add h4_part).add h5_part).add h6_part).add
        h8_part).add h9_part).add h10_part)
  constructor
  · intro hsum
    have hd0 : d = 0 := hd_zero_of_lim hsum
    have ha4_eq : a4' = a4 := by dsimp [d] at hd0; linarith
    have h7_zero : Tendsto term7 atTop (𝓝 0) := by
      have hlim := hterm7_lim; rw [hd0] at hlim; simpa using hlim
    have hrest_zero : Tendsto rest atTop (𝓝 0) := by
      simpa using hsum.sub h7_zero
    have heq0 : (1 - (lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2 +
        (1 - (lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3)) ^ 2 +
        ((lam3 - lamBar3) / lam3) ^ 2 +
        (1 - (lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2 = 0 :=
      tendsto_nhds_unique (hrest_lim_when_d0 hd0) hrest_zero
    have h1_nn := sq_nonneg (1 - (lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3))
    have h2_nn := sq_nonneg (1 - (lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3))
    have h3_nn := sq_nonneg ((lam3 - lamBar3) / lam3)
    have h4_nn := sq_nonneg (1 - (lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3))
    have hsq1 : (1 - (lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2 = 0 := by linarith
    have hsq2 : (1 - (lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3)) ^ 2 = 0 := by linarith
    have hsq3 : ((lam3 - lamBar3) / lam3) ^ 2 = 0 := by linarith
    have hsq4 : (1 - (lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3)) ^ 2 = 0 := by linarith
    have hr1 : (lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3) = 1 := by
      linarith [sq_eq_zero_iff.mp hsq1]
    have hr2 : (lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3) = 1 := by
      linarith [sq_eq_zero_iff.mp hsq2]
    have h3_eq : lamBar3 = lam3 := by
      have hd := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq3)).resolve_right h3.ne'
      linarith
    have hr4 : (lamBar4 / lam4) * (κBar / κ) ^ ((1 : ℝ) / 3) = 1 := by
      linarith [sq_eq_zero_iff.mp hsq4]
    have hp_inv : (κBar / κ) ^ ((1 : ℝ) / 3) * (κBar / κ) ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add (div_pos hκBar hκ),
        show (1 : ℝ) / 3 + -(1 : ℝ) / 3 = 0 by norm_num, Real.rpow_zero]
    have h2_rel : lamBar2 / lam2 = (lamBar1 / lam1)⁻¹ := by
      have hmul : (lamBar1 / lam1) * (lamBar2 / lam2) = 1 := by
        calc
          (lamBar1 / lam1) * (lamBar2 / lam2)
            = ((lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3)) *
                ((lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3)) := by
              rw [show ((lamBar1 / lam1) * (κBar / κ) ^ ((1 : ℝ) / 3)) *
                  ((lamBar2 / lam2) * (κBar / κ) ^ (-(1 : ℝ) / 3)) =
                  (lamBar1 / lam1) * (lamBar2 / lam2) *
                    ((κBar / κ) ^ ((1 : ℝ) / 3) * (κBar / κ) ^ (-(1 : ℝ) / 3)) by ring, hp_inv,
                mul_one]
          _ = 1 := by rw [hr1, hr2, mul_one]
      exact eq_inv_of_mul_eq_one_right hmul
    have h4_rel : lamBar4 / lam4 = lamBar1 / lam1 := by
      have hpow_ne : (κBar / κ) ^ ((1 : ℝ) / 3) ≠ 0 :=
        (Real.rpow_pos_of_pos (div_pos hκBar hκ) _).ne'
      exact mul_right_cancel₀ hpow_ne (hr4.trans hr1.symm)
    exact ⟨ha4_eq, h3_eq, h2_rel, h4_rel⟩
  · rintro ⟨ha4_eq, h3_eq, h2_rel, h4_rel⟩
    have hd0 : d = 0 := by dsimp [d]; linarith
    have hκ_ratio : κBar / κ = (lam1 / lamBar1) ^ 3 := by
      have h2_eq : lamBar2 = lam2 * (lam1 / lamBar1) := by
        have h1' : lamBar2 / lam2 = lam1 / lamBar1 := by
          rw [h2_rel, inv_div]
        calc
          lamBar2 = (lam1 / lamBar1) * lam2 := (div_eq_iff h2.ne').mp h1'
          _ = lam2 * (lam1 / lamBar1) := mul_comm _ _
      have h4_eq : lamBar4 = lam4 * (lamBar1 / lam1) := by
        calc
          lamBar4 = (lamBar1 / lam1) * lam4 := (div_eq_iff h4.ne').mp h4_rel
          _ = lam4 * (lamBar1 / lam1) := mul_comm _ _
      dsimp [κBar, κ]
      rw [h2_eq, h4_eq]
      field_simp [h1.ne', h2.ne', h4.ne', hb1.ne']
    have hrpow1 : (κBar / κ) ^ ((1 : ℝ) / 3) = lam1 / lamBar1 := by
      rw [hκ_ratio, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hrpow2 : (κBar / κ) ^ (-(1 : ℝ) / 3) = lamBar1 / lam1 := by
      have hneg : -(1 : ℝ) / 3 = -((1 : ℝ) / 3) := by ring
      rw [hneg, Real.rpow_neg (div_pos hκBar hκ).le, hrpow1, inv_div]
    have h7_zero : Tendsto term7 atTop (𝓝 0) := by
      have hlim := hterm7_lim; rw [hd0] at hlim; simpa using hlim
    have hrest_zero : Tendsto rest atTop (𝓝 0) := by
      have hlim := hrest_lim_when_d0 hd0
      rw [hrpow1, hrpow2, h2_rel, h4_rel, h3_eq] at hlim
      have hzero : (1 - (lamBar1 / lam1) * (lam1 / lamBar1)) ^ 2 +
          (1 - (lamBar1 / lam1)⁻¹ * (lamBar1 / lam1)) ^ 2 +
          ((lam3 - lam3) / lam3) ^ 2 +
          (1 - (lamBar1 / lam1) * (lam1 / lamBar1)) ^ 2 = 0 := by
        field_simp [h1.ne', hb1.ne']
        ring
      rwa [hzero] at hlim
    simpa using h7_zero.add hrest_zero

/-- **Lemma 5.1 (`A4`, `main.tex:358`)**: within a fixed frame `α = frameA4 a1 a2 a3 a4 a5 a6`,
`[g]_α` is a `1`-parameter family (`lamBar3 = lam3 ∧ lamBar2 / lam2 = (lamBar1 / lam1)⁻¹ ∧
lamBar4 / lam4 = lamBar1 / lam1` with `lamBar1 > 0` free). -/
theorem lemma_5_1_A4 (a1 a2 a3 a4 a5 a6 : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowA4 a1 a2 a3 a4 a5 a6 hb1 hb2 hb3 hb4)
        (ricciFlowA4 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4) ↔
      lamBar3 = lam3 ∧ lamBar2 / lam2 = (lamBar1 / lam1)⁻¹ ∧
        lamBar4 / lam4 = lamBar1 / lam1 := by
  simpa using theorem_5_1_A4 a1 a2 a3 a4 a5 a6 a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 hb1 hb2 hb3 hb4

/-- **Theorem 5.1 on the closed non-abelian 4-manifold `CompactManifoldA4`** (`main.tex:445`):
the exact `1`-parameter quasi-convergence classification descends to `LatticeA4 \ GroupA4`. -/
theorem theorem_5_1_A4_quotient (a1 a2 a3 a4 a5 a6 a1' a2' a3' a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowA4Quotient a1' a2' a3' a4' a5' a6' hb1 hb2 hb3 hb4)
        (ricciFlowA4Quotient a1 a2 a3 a4 a5 a6 h1 h2 h3 h4) ↔
      a4' = a4 ∧ lamBar3 = lam3 ∧
        lamBar2 / lam2 = (lamBar1 / lam1)⁻¹ ∧ lamBar4 / lam4 = lamBar1 / lam1 := by
  rw [ricciFlowA4Quotient_def, ricciFlowA4Quotient_def, quasiConvergesTo_quotient_iff]
  exact theorem_5_1_A4 a1 a2 a3 a4 a5 a6 a1' a2' a3' a4' a5' a6' h1 h2 h3 h4 hb1 hb2 hb3 hb4

end ClassA4

end Papers.arxiv_1501_00793

end
