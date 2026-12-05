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
public import Papers.arxiv_1501_00793.UnimodularLieGroups4D

/-!
# Quasi-Convergence of the Ricci Flow for Class A9 (`U3S1`, Section 10)

This module formalizes Section 10 of Songbo Hou, *"Quasi-convergence of the Ricci flow on locally
homogeneous closed 4-manifolds"* (`arXiv:1501.00793v2`), covering left-invariant Ricci flows on
`GroupA9` (`U3S1 = SL₂(ℝ)~ × ℝ`):

1. **Class A9i (`SL₂(ℝ)~ × ℝ` product flow)**: In `basisA9`, `diagBasisBilin basisA9 ![A, B, C, λ₄]`
   solves the 4D Ricci flow iff `(A, B, C)` solves the 3D `SL₂(ℝ)~` Ricci flow and `D(t) = λ₄` is
   constant (`isMetricFlowOn_diagBasisBilin_basisA9_iff`), lifting to smooth manifold Ricci flows
   on `[0, ∞)` (`isSmoothRicciFlowOn_ricciFlowA9i`).
2. **Class A9ii diagonal frame `frameA9ii a₃` and exact Ricci tensor**:
   With `Y = Λ X` (`Y₃ = a₃ X₂ + X₃`), the exact Koszul calculation gives
   `-2 Ric[Y₂, Y₃] = a₃ (A - B)² / (A B)` and `-2 Ric[Y₃, Y₃] = a₃² (A - B)² / (A B)`
   (`a9ii_ricci_23`, `a9ii_ricci_diag`, `isMetricFlowOn_diagBasisBilin_frameA9ii_iff`). Whenever
   `a₃ ≠ 0`, diagonality of the Ricci flow forces `A = B`, and for all `a₃ ∈ ℝ`, `A = B` yields
   `dD/dt = 0` (`D(t) = λ₄` constant). We establish the conserved invariant
   `c₁ = (A + C)/(A C²)`, explicit curve `C(A) = (1 + √(1 + 4 c₁ A²)) / (2 c₁ A) → 1 / √c₁ > 0`,
   canonical global smooth flow `ricciFlowMetricA9ii` (`isSmoothRicciFlowOn_ricciFlowMetricA9ii`),
   and ODE uniqueness on `[0, ∞)` (`eq_ricciFlowWeightsA9ii_of_ode`).
3. **True 1-parameter classifications (`a9ii_sameFrame_iff`, `a9ii_twoFrames_iff`)**:
   Under the exact smooth Ricci flow on `GroupA9` (`D(t) = λ₄`), for every `a₃ ∈ ℝ`,
   `ḡ ∈ [g]_α ↔ a9iiConst λ̄₁ λ̄₃ = a9iiConst λ₁ λ₃ ∧ λ̄₄ = λ₄` and
   `ḡ ∈ [g] ↔ a₃' = a₃ ∧ a9iiConst λ̄₁ λ̄₃ = a9iiConst λ₁ λ₃ ∧ λ̄₄ = λ₄`; both `[g]_α` and `[g]`
   are strictly 1-parameter families (`a9ii_sameFrame_unique_params`,
   `a9ii_twoFrames_unique_params`).
4. **Refutations of Section 10.2 claims and standing-hypothesis non-vacuity**:
   Public, zero-`sorry`, standard-Lean-axioms disproofs of the printed `dD/dt` formula
   (`disproof_a9ii_ricci_33_formula`, `disproof_a9ii_dD_dt_ode`, `main.tex:993,996`),
   Lemma 10.1 (`disproof_lemma_10_1_a9ii`, `main.tex:1004`), and Theorem 10.2
   (`disproof_theorem_10_2_a9ii`, `main.tex:1085`), plus standing-hypothesis non-vacuity
   (`a9ii_standing_hypotheses_nonvacuous`).

## Main declarations

* `Papers.arxiv_1501_00793.isMetricFlowOn_diagBasisBilin_basisA9_iff`,
  `Papers.arxiv_1501_00793.isSmoothRicciFlowOn_ricciFlowA9i`,
  `Papers.arxiv_1501_00793.matLambdaA9ii`,
  `Papers.arxiv_1501_00793.frameA9ii`,
  `Papers.arxiv_1501_00793.a9iiStructConst`,
  `Papers.arxiv_1501_00793.a9ii_ricci_23`,
  `Papers.arxiv_1501_00793.a9ii_ricci_diag`,
  `Papers.arxiv_1501_00793.isMetricFlowOn_diagBasisBilin_frameA9ii_iff`,
  `Papers.arxiv_1501_00793.a9ii_metricFlow_forces_eq_and_const_D`,
  `Papers.arxiv_1501_00793.a9ii_conserved_c1`,
  `Papers.arxiv_1501_00793.a9iiConst`,
  `Papers.arxiv_1501_00793.a9iiCOfA`,
  `Papers.arxiv_1501_00793.ricciFlowHorizonA9ii`,
  `Papers.arxiv_1501_00793.ricciFlowWeightsA9ii`,
  `Papers.arxiv_1501_00793.ricciFlowMetricA9ii`,
  `Papers.arxiv_1501_00793.isSmoothRicciFlowOn_ricciFlowMetricA9ii`,
  `Papers.arxiv_1501_00793.eq_ricciFlowWeightsA9ii_of_ode`,
  `Papers.arxiv_1501_00793.a9ii_sameFrame_iff`,
  `Papers.arxiv_1501_00793.a9ii_twoFrames_iff`,
  `Papers.arxiv_1501_00793.a9ii_sameFrame_unique_params`,
  `Papers.arxiv_1501_00793.a9ii_twoFrames_unique_params`,
  `Papers.arxiv_1501_00793.disproof_a9ii_ricci_33_formula`,
  `Papers.arxiv_1501_00793.disproof_a9ii_dD_dt_ode`,
  `Papers.arxiv_1501_00793.disproof_lemma_10_1_a9ii`,
  `Papers.arxiv_1501_00793.disproof_theorem_10_2_a9ii`,
  `Papers.arxiv_1501_00793.a9ii_standing_hypotheses_nonvacuous`

## Source correspondence

* `main.tex`, Section 10 (lines 983–1086): Class A9 (`U3S1`),
  Lemma 10.1 (`main.tex:1004`), and Theorem 10.2 (`main.tex:1085`).

## Formalization Notes

* In `main.tex` (`arXiv:1501.00793v2`, lines 993 and 996),
  `-2 Ric[Y₃, Y₃]` for Class A9ii is stated as `a₃² (A + B)² / (A B)`, giving `dD/dt = 4 a₃²`
  when `A = B` and leading to the 2-parameter claims in Lemma 10.1 (`main.tex:1004`) and
  Theorem 10.2 (`main.tex:1085`). Exact Koszul computation on `GroupA9` in `frameA9ii a₃`
  (`Y₀ = X₀, Y₁ = X₁, Y₂ = X₂, Y₃ = a₃ X₂ + X₃`) instead gives
  `-2 Ric[Y₂, Y₃] = a₃ (A - B)² / (A B)` and `-2 Ric[Y₃, Y₃] = a₃² (A - B)² / (A B)`. Hence
  `a₃ ≠ 0` forces `A = B` and `dD/dt = 0` (`D(t) = λ₄` constant) for every `a₃ ∈ ℝ`, refuting the
  `dD/dt` formula (`disproof_a9ii_ricci_33_formula`, `disproof_a9ii_dD_dt_ode`), Lemma 10.1
  (`disproof_lemma_10_1_a9ii`), and Theorem 10.2 (`disproof_theorem_10_2_a9ii`). Under the true
  Ricci flow, `[g]_α` and `[g]` are strictly 1-parameter families (`a9ii_sameFrame_iff`,
  `a9ii_twoFrames_iff`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

section ClassA9

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 10.1 & 10.2 Shared Frame, Structure Constants, and Exact Koszul / Ricci Calculations -/

/-- Frame transformation matrix `Λ` for Class A9ii (Section 10.2). -/
def matLambdaA9ii (a3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,  0, 0;
     0, 1,  0, 0;
     0, 0,  1, 0;
     0, 0, a3, 1]

/-- Definitional unfolding of `matLambdaA9ii`. -/
theorem matLambdaA9ii_def (a3 : ℝ) :
    matLambdaA9ii a3 =
      !![1, 0,  0, 0;
         0, 1,  0, 0;
         0, 0,  1, 0;
         0, 0, a3, 1] := by rfl

/-- `matLambdaA9ii a3` has determinant `1`. -/
@[simp] theorem det_matLambdaA9ii (a3 : ℝ) : (matLambdaA9ii a3).det = 1 := by
  simp [matLambdaA9ii, Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two]

/-- `matLambdaA9ii a3` has unit determinant. -/
theorem isUnit_det_matLambdaA9ii (a3 : ℝ) : IsUnit (matLambdaA9ii a3).det := by
  rw [det_matLambdaA9ii]; exact isUnit_one

/-- Diagonalizing frame `Y = matLambdaA9ii a3 · basisA9` for Class A9ii. -/
def frameA9ii (a3 : ℝ) : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4A9 GroupA9) :=
  frameTransform basisA9 (matLambdaA9ii a3) (isUnit_det_matLambdaA9ii a3)

/-- Definitional unfolding of `frameA9ii`. -/
theorem frameA9ii_def (a3 : ℝ) :
    frameA9ii a3 = frameTransform basisA9 (matLambdaA9ii a3) (isUnit_det_matLambdaA9ii a3) := by
  rfl

private lemma frameA9ii_zero_eq : frameA9ii 0 = basisA9 := by
  rw [frameA9ii_def]
  have h1 : matLambdaA9ii 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matLambdaA9ii]
  simp_rw [h1]
  exact frameTransform_one basisA9

/-- Structure constants of `GroupA9` in `frameA9ii a3`. -/
def a9iiStructConst (a3 : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0],
      ![0, 0, -1, 0],
      ![0, -1, 0, 0],
      ![0, -a3, 0, 0]],
    ![![0, 0, 1, 0],
      ![0, 0, 0, 0],
      ![1, 0, 0, 0],
      ![a3, 0, 0, 0]],
    ![![0, 1, 0, 0],
      ![-1, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, a3, 0, 0],
      ![-a3, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]]]

/-- Definitional unfolding of `a9iiStructConst`. -/
theorem a9iiStructConst_def (a3 : ℝ) :
    a9iiStructConst a3 =
      ![![![0, 0, 0, 0],
          ![0, 0, -1, 0],
          ![0, -1, 0, 0],
          ![0, -a3, 0, 0]],
        ![![0, 0, 1, 0],
          ![0, 0, 0, 0],
          ![1, 0, 0, 0],
          ![a3, 0, 0, 0]],
        ![![0, 1, 0, 0],
          ![-1, 0, 0, 0],
          ![0, 0, 0, 0],
          ![0, 0, 0, 0]],
        ![![0, a3, 0, 0],
          ![-a3, 0, 0, 0],
          ![0, 0, 0, 0],
          ![0, 0, 0, 0]]] := by rfl

/-- Lie bracket expansion in `frameA9ii a3`. -/
theorem bracket_frameA9ii_eq_sum (a3 : ℝ) (i j : Fin 4) :
    ⁅frameA9ii a3 i, frameA9ii a3 j⁆ = ∑ k : Fin 4, a9iiStructConst a3 i j k • frameA9ii a3 k := by
  have h0 : frameA9ii a3 0 = basisA9 0 := by
    rw [frameA9ii_def, frameTransform_apply, Fin.sum_univ_four]; simp [matLambdaA9ii]
  have h1 : frameA9ii a3 1 = basisA9 1 := by
    rw [frameA9ii_def, frameTransform_apply, Fin.sum_univ_four]; simp [matLambdaA9ii]
  have h2 : frameA9ii a3 2 = basisA9 2 := by
    rw [frameA9ii_def, frameTransform_apply, Fin.sum_univ_four]; simp [matLambdaA9ii]
  have h3 : frameA9ii a3 3 = a3 • basisA9 2 + basisA9 3 := by
    rw [frameA9ii_def, frameTransform_apply, Fin.sum_univ_four]; simp [matLambdaA9ii]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3, Fin.sum_univ_four, a9iiStructConst,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_smul, one_smul, neg_smul,
      zero_add, add_zero, lie_add, add_lie, smul_lie, lie_smul, lie_self,
      bracket_basisA9_zero_one, bracket_basisA9_one_zero,
      bracket_basisA9_one_two, bracket_basisA9_two_one,
      bracket_basisA9_two_zero, bracket_basisA9_zero_two,
      bracket_basisA9_three_right, bracket_basisA9_three_left] <;>
    module

private lemma a9ii_ricci_offdiag_lt (a3 : ℝ) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {a b : Fin 4} (hab : a < b) (_hne23 : ¬ (a = 2 ∧ b = 3)) :
    LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii a3) w)
      (isInnerProductForm_diagBasisBilin (frameA9ii a3) hw)
      (frameA9ii a3 a) (frameA9ii a3 b) = 0 := by
  have htac : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 0 ∧ b = 3 ∨
      a = 1 ∧ b = 2 ∨ a = 1 ∧ b = 3 := by omega
  rcases htac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [ricciOfForm_diagBasisBilin_apply (frameA9ii a3) (a9iiStructConst a3)
      (bracket_frameA9ii_eq_sum a3) hw]
    simp only [Fin.sum_univ_four, koszulChristoffel_def, a9iiStructConst, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, neg_zero, zero_div]

/-- Exact `(2, 3)` Ricci component in `frameA9ii a3`:
`-2 Ric[Y₂, Y₃] = a₃ (A - B)² / (A B)`, vanishing iff `a₃ = 0` or `A = B`. -/
theorem a9ii_ricci_23 (a3 : ℝ) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii a3) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii a3) hw)
        (frameA9ii a3 2) (frameA9ii a3 3) =
      a3 * (w 0 - w 1) ^ 2 / (w 0 * w 1) := by
  have h0 := (hw 0).ne'; have h1 := (hw 1).ne'
  rw [ricciOfForm_diagBasisBilin_apply (frameA9ii a3) (a9iiStructConst a3)
    (bracket_frameA9ii_eq_sum a3) hw]
  simp only [Fin.sum_univ_four, koszulChristoffel_def, a9iiStructConst, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero,
    zero_div]
  field_simp [h0, h1]; ring

/-- Exact diagonal Ricci components of `diagBasisBilin (frameA9ii a3) w` on `GroupA9` (`U3S1`).
In particular, `-2 Ric[Y₃, Y₃] = a₃² (A - B)² / (A B)`. -/
theorem a9ii_ricci_diag (a3 : ℝ) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii a3) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii a3) hw)
        (frameA9ii a3 0) (frameA9ii a3 0) =
      ((w 1 + w 2) ^ 2 - (w 0) ^ 2) / (w 1 * w 2) +
        (-(w 0) ^ 2 + (w 1) ^ 2) / (w 1 * w 3) * a3 ^ 2 ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii a3) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii a3) hw)
        (frameA9ii a3 1) (frameA9ii a3 1) =
      ((w 0 + w 2) ^ 2 - (w 1) ^ 2) / (w 0 * w 2) +
        ((w 0) ^ 2 - (w 1) ^ 2) / (w 0 * w 3) * a3 ^ 2 ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii a3) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii a3) hw)
        (frameA9ii a3 2) (frameA9ii a3 2) =
      ((w 0 - w 1) ^ 2 - (w 2) ^ 2) / (w 0 * w 1) ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii a3) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii a3) hw)
        (frameA9ii a3 3) (frameA9ii a3 3) =
      a3 ^ 2 * (w 0 - w 1) ^ 2 / (w 0 * w 1) := by
  have h0 := (hw 0).ne'; have h1 := (hw 1).ne'
  have h2 := (hw 2).ne'; have h3 := (hw 3).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [ricciOfForm_diagBasisBilin_apply (frameA9ii a3) (a9iiStructConst a3)
      (bracket_frameA9ii_eq_sum a3) hw]
    simp only [Fin.sum_univ_four, koszulChristoffel_def, a9iiStructConst, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero,
      zero_div]
    field_simp [h0, h1, h2, h3]; ring

/-! ### 10.1. Class A9i: Product Ricci Flow on `SL₂(ℝ)~ × ℝ` -/

private lemma a9_ricci_offdiag {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    (i j : Fin 4) (hij : i ≠ j) :
    LieAlgebra.ricciOfForm (diagBasisBilin basisA9 w)
      (isInnerProductForm_diagBasisBilin basisA9 hw) (basisA9 i) (basisA9 j) = 0 := by
  have hlt (a b : Fin 4) (hab : a < b) :
      LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii 0) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii 0) hw)
        (frameA9ii 0 a) (frameA9ii 0 b) = 0 := by
    by_cases h23 : a = 2 ∧ b = 3
    · rcases h23 with ⟨rfl, rfl⟩
      have h := a9ii_ricci_23 0 hw
      simp only [zero_mul, zero_div] at h; linarith
    · exact a9ii_ricci_offdiag_lt 0 hw hab h23
  have hsym : ∀ a b : Fin 4, a ≠ b →
      LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii 0) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii 0) hw)
        (frameA9ii 0 a) (frameA9ii 0 b) = 0 := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt a b h
    · rw [LieAlgebra.ricciOfForm_symm]; exact hlt b a h
  simpa [frameA9ii_zero_eq] using hsym i j hij

private lemma a9_ricci_diag {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA9 w)
        (isInnerProductForm_diagBasisBilin basisA9 hw) (basisA9 0) (basisA9 0) =
      ((w 1 + w 2) ^ 2 - (w 0) ^ 2) / (w 1 * w 2) ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA9 w)
        (isInnerProductForm_diagBasisBilin basisA9 hw) (basisA9 1) (basisA9 1) =
      ((w 0 + w 2) ^ 2 - (w 1) ^ 2) / (w 0 * w 2) ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA9 w)
        (isInnerProductForm_diagBasisBilin basisA9 hw) (basisA9 2) (basisA9 2) =
      ((w 0 - w 1) ^ 2 - (w 2) ^ 2) / (w 0 * w 1) ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA9 w)
        (isInnerProductForm_diagBasisBilin basisA9 hw) (basisA9 3) (basisA9 3) = 0 := by
  have h := a9ii_ricci_diag 0 hw
  simp only [frameA9ii_zero_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, add_zero, zero_div] at h
  exact h

/-- Exact product Ricci flow ODE equivalence on `GroupA9` (`U3S1`) in `basisA9` (Class A9i). -/
theorem isMetricFlowOn_diagBasisBilin_basisA9_iff
    (A B C : ℝ → ℝ) (lam4 : ℝ) (s : Set ℝ)
    (hA : ∀ t ∈ s, 0 < A t) (hB : ∀ t ∈ s, 0 < B t)
    (hC : ∀ t ∈ s, 0 < C t) (h4 : 0 < lam4) :
    let hw : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, lam4] : Fin 4 → ℝ) i :=
      fun t ht i ↦ by fin_cases i <;> simp [hA t ht, hB t ht, hC t ht, h4]
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin basisA9 ![A t, B t, C t, lam4]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin basisA9 (hw t ht)) ↔
      ∀ t ∈ s,
        HasDerivAt A (((B t + C t) ^ 2 - (A t) ^ 2) / (B t * C t)) t ∧
        HasDerivAt B (((A t + C t) ^ 2 - (B t) ^ 2) / (A t * C t)) t ∧
        HasDerivAt C (((A t - B t) ^ 2 - (C t) ^ 2) / (A t * B t)) t := by
  intro hw
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff basisA9 (fun t ↦ ![A t, B t, C t, lam4]) s hw]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hd0, hd1, hd2, hd3⟩ := a9_ricci_diag (hw t ht)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hd0 hd1 hd2 hd3
  refine ⟨fun ⟨_, hdiag⟩ ↦ ⟨?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j hij ↦ a9_ricci_offdiag (hw t ht) i j hij, fun i ↦ ?_⟩⟩
  · have h0 := hdiag 0; rw [hd0] at h0; exact h0
  · have h1 := hdiag 1; rw [hd1] at h1; exact h1
  · have h2 := hdiag 2; rw [hd2] at h2; exact h2
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hd0]; exact h1
    · rw [hd1]; exact h2
    · rw [hd2]; exact h3
    · rw [hd3]; exact hasDerivAt_const t lam4

/-- Any smooth positive 3D `SL₂(ℝ)~` Ricci flow `(A, B, C)` on `(-δ, ∞)` (`δ > 0`) paired with a
constant Euclidean factor `λ₄ > 0` defines a smooth product Ricci flow on `GroupA9` (`U3S1`) on
`[0, ∞)` (Class A9i). -/
theorem isSmoothRicciFlowOn_ricciFlowA9i
    {δ lam4 : ℝ} (hδ : 0 < δ) (h4 : 0 < lam4) {A B C : ℝ → ℝ}
    (hpos : ∀ t ∈ Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t)
    (hAs : ContDiffOn ℝ ∞ A (Ioi (-δ))) (hBs : ContDiffOn ℝ ∞ B (Ioi (-δ)))
    (hCs : ContDiffOn ℝ ∞ C (Ioi (-δ)))
    (hode : ∀ t ∈ Ioi (-δ),
      HasDerivAt A (((B t + C t) ^ 2 - (A t) ^ 2) / (B t * C t)) t ∧
      HasDerivAt B (((A t + C t) ^ 2 - (B t) ^ 2) / (A t * C t)) t ∧
      HasDerivAt C (((A t - B t) ^ 2 - (C t) ^ 2) / (A t * B t)) t) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (diagLieMetricFamilyOnFour basisA9 hδ
        (fun t ht ↦ ⟨(hpos t ht).1, (hpos t ht).2.1, (hpos t ht).2.2, h4⟩))
      (Ici 0) := by
  have hpos4 : ∀ t ∈ Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < lam4 :=
    fun t ht ↦ ⟨(hpos t ht).1, (hpos t ht).2.1, (hpos t ht).2.2, h4⟩
  have hmf := (isMetricFlowOn_diagBasisBilin_basisA9_iff A B C lam4 (Ioi (-δ))
    (fun t ht ↦ (hpos t ht).1) (fun t ht ↦ (hpos t ht).2.1)
    (fun t ht ↦ (hpos t ht).2.2) h4).mpr hode
  rw [diagLieMetricFamilyOnFour_def]
  exact isSmoothRicciFlowOn_Ici_of_lieMetricFlow hδ _
    (isInnerProductForm_diagBasisBilin_four basisA9 hpos4)
    (contDiffOn_diagBasisBilin_four basisA9 hAs hBs hCs contDiffOn_const) hmf

/-! ### 10.2. Class A9ii: Exact Diagonal Ricci Flow, Global Solution, and 1-Parameter Class -/

/-- Exact diagonal Ricci flow ODE system on `GroupA9` in `frameA9ii a3` (Section 10, A9ii).
Off-diagonality of `Ric[Y₂, Y₃]` forces `a3 = 0 ∨ A t = B t`, and `D' = a3² (A - B)² / (A B)`. -/
theorem isMetricFlowOn_diagBasisBilin_frameA9ii_iff
    (a3 : ℝ) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hA : ∀ t ∈ s, 0 < A t) (hB : ∀ t ∈ s, 0 < B t)
    (hC : ∀ t ∈ s, 0 < C t) (hD : ∀ t ∈ s, 0 < D t) :
    let Y := frameA9ii a3
    let hw : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, D t] : Fin 4 → ℝ) i :=
      fun t ht i ↦ by fin_cases i <;> simp [hA t ht, hB t ht, hC t ht, hD t ht]
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin Y ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin Y (hw t ht)) ↔
      ∀ t ∈ s,
        (a3 = 0 ∨ A t = B t) ∧
        HasDerivAt A
          (((B t + C t) ^ 2 - (A t) ^ 2) / (B t * C t) +
            (-(A t) ^ 2 + (B t) ^ 2) / (B t * D t) * a3 ^ 2) t ∧
        HasDerivAt B
          (((A t + C t) ^ 2 - (B t) ^ 2) / (A t * C t) +
            ((A t) ^ 2 - (B t) ^ 2) / (A t * D t) * a3 ^ 2) t ∧
        HasDerivAt C (((A t - B t) ^ 2 - (C t) ^ 2) / (A t * B t)) t ∧
        HasDerivAt D (a3 ^ 2 * (A t - B t) ^ 2 / (A t * B t)) t := by
  intro Y hw
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff Y (fun t ↦ ![A t, B t, C t, D t]) s hw]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hd0, hd1, hd2, hd3⟩ := a9ii_ricci_diag a3 (hw t ht)
  have h23 := a9ii_ricci_23 a3 (hw t ht)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hd0 hd1 hd2 hd3 h23
  have hA0 := (hA t ht).ne'; have hB0 := (hB t ht).ne'
  have hoff_iff : (∀ i j : Fin 4, i ≠ j →
      LieAlgebra.ricciOfForm (diagBasisBilin Y ![A t, B t, C t, D t])
        (isInnerProductForm_diagBasisBilin Y (hw t ht)) (Y i) (Y j) = 0) ↔
      (a3 = 0 ∨ A t = B t) := by
    constructor
    · intro hoff
      have hz := hoff 2 3 (by decide)
      rw [hz, mul_zero, eq_comm, div_eq_zero_iff] at h23
      rcases h23 with hm | hden
      · rcases mul_eq_zero.mp hm with ha | hsq
        · exact Or.inl ha
        · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      · exact False.elim (mul_ne_zero hA0 hB0 hden)
    · intro hcond i j hij
      have hlt (a b : Fin 4) (hab : a < b) :
          LieAlgebra.ricciOfForm (diagBasisBilin Y ![A t, B t, C t, D t])
            (isInnerProductForm_diagBasisBilin Y (hw t ht)) (Y a) (Y b) = 0 := by
        by_cases h23 : a = 2 ∧ b = 3
        · rcases h23 with ⟨rfl, rfl⟩
          have hzero : a3 * (A t - B t) ^ 2 / (A t * B t) = 0 := by
            rcases hcond with rfl | hAB
            · simp
            · simp [hAB]
          rw [hzero] at h23; linarith
        · exact a9ii_ricci_offdiag_lt a3 (hw t ht) hab h23
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt i j h
      · rw [LieAlgebra.ricciOfForm_symm]; exact hlt j i h
  constructor
  · rintro ⟨hoff, hdiag⟩
    refine ⟨hoff_iff.mp hoff, ?_, ?_, ?_, ?_⟩
    · have h0 := hdiag 0; rw [hd0] at h0; exact h0
    · have h1 := hdiag 1; rw [hd1] at h1; exact h1
    · have h2 := hdiag 2; rw [hd2] at h2; exact h2
    · have h3 := hdiag 3; rw [hd3] at h3; exact h3
  · rintro ⟨hcond, h1, h2, h3, h4⟩
    refine ⟨hoff_iff.mpr hcond, fun i ↦ ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hd0]; exact h1
    · rw [hd1]; exact h2
    · rw [hd2]; exact h3
    · rw [hd3]; exact h4

/-- For `a3 ≠ 0`, any positive diagonal Ricci flow on `GroupA9` in `frameA9ii a3` automatically
satisfies `A t = B t` and `HasDerivAt D 0 t` (hence constant `D`). -/
theorem a9ii_metricFlow_forces_eq_and_const_D
    {a3 : ℝ} (ha3 : a3 ≠ 0) {A B C D : ℝ → ℝ} {s : Set ℝ}
    (hA : ∀ t ∈ s, 0 < A t) (hB : ∀ t ∈ s, 0 < B t)
    (hC : ∀ t ∈ s, 0 < C t) (hD : ∀ t ∈ s, 0 < D t)
    (hmf : LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin (frameA9ii a3) ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin (frameA9ii a3)
          (fun i ↦ by fin_cases i <;> simp [hA t ht, hB t ht, hC t ht, hD t ht]))) :
    ∀ t ∈ s,
      A t = B t ∧
      HasDerivAt A (C t / A t + 2) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t) ^ 2) t ∧
      HasDerivAt D 0 t := by
  have hode := (isMetricFlowOn_diagBasisBilin_frameA9ii_iff a3 A B C D s hA hB hC hD).mp hmf
  intro t ht
  obtain ⟨hcond, hAd, _, hCd, hDd⟩ := hode t ht
  have hAB : A t = B t := hcond.resolve_left ha3
  have hB0 := (hB t ht).ne'; have hC0 := (hC t ht).ne'
  refine ⟨hAB, ?_, ?_, ?_⟩
  · refine hAd.congr_deriv ?_; rw [hAB]; field_simp [hB0, hC0]; ring
  · refine hCd.congr_deriv ?_; rw [hAB]; field_simp [hB0]; ring
  · refine hDd.congr_deriv ?_; rw [hAB]; simp

/-- Conservation of `c₁ = (A + C) / (A C²)` along the `A = B` Class A9ii Ricci flow ODEs. -/
theorem a9ii_conserved_c1 {A C : ℝ → ℝ} {s : Set ℝ} (hopen : IsOpen s) (hs : Convex ℝ s)
    (hA : ∀ t ∈ s, A t ≠ 0) (hC : ∀ t ∈ s, C t ≠ 0)
    (hode : ∀ t ∈ s,
      HasDerivAt A (C t / A t + 2) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t) ^ 2) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    (A t + C t) / (A t * (C t) ^ 2) = (A t₀ + C t₀) / (A t₀ * (C t₀) ^ 2) := by
  have hd0 : ∀ τ ∈ s, HasDerivAt (fun x ↦ (A x + C x) / (A x * (C x) ^ 2)) 0 τ := fun τ hτ ↦ by
    obtain ⟨hAd, hCd⟩ := hode τ hτ
    have hA0 := hA τ hτ; have hC0 := hC τ hτ
    refine ((hAd.fun_add hCd).fun_div (hAd.fun_mul (hCd.fun_pow 2))
      (mul_ne_zero hA0 (pow_ne_zero 2 hC0))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hA0, hC0]; ring
  exact hs.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [fderivWithin_of_isOpen hopen hx, (hd0 x hx).hasFDerivAt.fderiv]; simp)
    ht ht₀

/-- Conserved Class A9ii invariant `c₁(λ₁, λ₃) = (λ₁ + λ₃) / (λ₁ λ₃²)`. -/
def a9iiConst (lam1 lam3 : ℝ) : ℝ := (lam1 + lam3) / (lam1 * lam3 ^ 2)

/-- Definitional unfolding of `a9iiConst`. -/
theorem a9iiConst_def (lam1 lam3 : ℝ) :
    a9iiConst lam1 lam3 = (lam1 + lam3) / (lam1 * lam3 ^ 2) := by rfl

/-- Positivity of `a9iiConst` for positive `(lam1, lam3)`. -/
theorem a9iiConst_pos {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    0 < a9iiConst lam1 lam3 := by
  rw [a9iiConst_def]; positivity

/-- Explicit curve `C(a) = (1 + √(1 + 4 c₁ a²)) / (2 c₁ a)` expressing `C` in terms of `A = a`. -/
def a9iiCOfA (c1 a : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * c1 * a ^ 2)) / (2 * c1 * a)

/-- Definitional unfolding of `a9iiCOfA`. -/
theorem a9iiCOfA_def (c1 a : ℝ) :
    a9iiCOfA c1 a = (1 + Real.sqrt (1 + 4 * c1 * a ^ 2)) / (2 * c1 * a) := by rfl

/-- Equivalence `a9iiConst A C = c1 ↔ C = a9iiCOfA c1 A` for positive `A, C, c1`. -/
theorem a9iiConst_eq_iff {c1 A C : ℝ} (hc1 : 0 < c1) (hA : 0 < A) (hC : 0 < C) :
    a9iiConst A C = c1 ↔ C = a9iiCOfA c1 A := by
  have h1u : 0 < 1 + 4 * c1 * A ^ 2 := by positivity
  have hsq_eq : Real.sqrt (1 + 4 * c1 * A ^ 2) ^ 2 = 1 + 4 * c1 * A ^ 2 := Real.sq_sqrt h1u.le
  constructor
  · intro hq
    rw [a9iiConst_def, div_eq_iff (mul_ne_zero hA.ne' (pow_ne_zero 2 hC.ne'))] at hq
    have hsq_id : (2 * c1 * A * C - 1) ^ 2 = 1 + 4 * c1 * A ^ 2 := by
      linear_combination -4 * c1 * A * hq
    have hprod_sq : (2 * c1 * A * C - 1 - Real.sqrt (1 + 4 * c1 * A ^ 2)) *
        (2 * c1 * A * C - 1 + Real.sqrt (1 + 4 * c1 * A ^ 2)) = 0 := by
      linear_combination hsq_id - hsq_eq
    have hgt1 : 1 < Real.sqrt (1 + 4 * c1 * A ^ 2) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith [mul_pos hc1 (sq_pos_of_ne_zero hA.ne')])
    have hpos_sum : 0 < 2 * c1 * A * C - 1 + Real.sqrt (1 + 4 * c1 * A ^ 2) := by
      nlinarith [mul_pos (mul_pos hc1 hA) hC]
    have hlin : 2 * c1 * A * C - 1 = Real.sqrt (1 + 4 * c1 * A ^ 2) := by
      linarith [(mul_eq_zero.mp hprod_sq).resolve_right hpos_sum.ne']
    rw [a9iiCOfA_def, eq_div_iff (by positivity)]; linear_combination hlin
  · intro hCeq
    have hs : 2 * c1 * A * C - 1 = Real.sqrt (1 + 4 * c1 * A ^ 2) := by
      rw [hCeq, a9iiCOfA_def]; field_simp [hc1.ne', hA.ne']; ring
    have hq_sq : (2 * c1 * A * C - 1) ^ 2 = 1 + 4 * c1 * A ^ 2 := by rw [hs, hsq_eq]
    rw [a9iiConst_def, div_eq_iff (mul_ne_zero hA.ne' (pow_ne_zero 2 hC.ne'))]
    have hdiff : (A + C - c1 * (A * C ^ 2)) * (-4 * c1 * A) = 0 := by
      linear_combination hq_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by positivity))

private lemma a9iiCOfA_props {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    let c1 := a9iiConst lam1 lam3
    a9iiCOfA c1 lam1 = lam3 ∧
    (∀ a > 0, 0 < a9iiCOfA c1 a) ∧
    ContDiffOn ℝ ∞ (a9iiCOfA c1) (Ioi 0) ∧
    (∀ a > 0, HasDerivAt (a9iiCOfA c1)
      (-(a9iiCOfA c1 a) ^ 2 / (a ^ 2 * (a9iiCOfA c1 a / a + 2))) a) ∧
    Tendsto (a9iiCOfA c1) atTop (𝓝 (1 / Real.sqrt c1)) ∧
    (∀ a ≥ lam1, a9iiCOfA c1 a ≤ 1 / (c1 * lam1) + 1 / Real.sqrt c1) := by
  intro c1
  have hc1 : 0 < c1 := a9iiConst_pos h1 h3
  have h1u : ∀ a : ℝ, 0 < 1 + 4 * c1 * a ^ 2 := fun a ↦ by nlinarith [sq_nonneg a]
  have hsq_pos : ∀ a : ℝ, 0 < Real.sqrt (1 + 4 * c1 * a ^ 2) :=
    fun a ↦ Real.sqrt_pos.mpr (h1u a)
  have hsq_sq : ∀ a : ℝ, Real.sqrt (1 + 4 * c1 * a ^ 2) ^ 2 = 1 + 4 * c1 * a ^ 2 := fun a ↦ by
    have := Real.sq_sqrt (h1u a).le; linear_combination this
  refine ⟨((a9iiConst_eq_iff hc1 h1 h3).mp rfl).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rw [a9iiCOfA_def]; exact div_pos (by linarith [hsq_pos a]) (by positivity)
  · have hrad : ContDiff ℝ ∞ (fun a : ℝ ↦ 1 + 4 * c1 * a ^ 2) :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
    exact (contDiff_const.add (hrad.sqrt fun a ↦ (h1u a).ne')).contDiffOn.div
      (contDiff_const.mul contDiff_id).contDiffOn fun a ha ↦ by
        have : 0 < a := ha; positivity
  · intro a ha
    have hs_pos := hsq_pos a; have hs := hsq_sq a
    have hrad_d : HasDerivAt (fun x : ℝ ↦ 1 + 4 * c1 * x ^ 2) (8 * c1 * a) a := by
      refine ((((hasDerivAt_id a).pow 2).const_mul (4 * c1)).const_add 1).congr_deriv ?_
      simp; ring
    have hsq_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 4 * c1 * x ^ 2))
        (4 * c1 * a / Real.sqrt (1 + 4 * c1 * a ^ 2)) a := by
      refine (hrad_d.sqrt (h1u a).ne').congr_deriv ?_; field_simp [hs_pos.ne']; ring
    have hnum_d : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt (1 + 4 * c1 * x ^ 2))
        (4 * c1 * a / Real.sqrt (1 + 4 * c1 * a ^ 2)) a := by
      simpa using hsq_d.const_add 1
    have hden_d : HasDerivAt (fun x : ℝ ↦ 2 * c1 * x) (2 * c1) a := by
      simpa using (hasDerivAt_id a).const_mul (2 * c1)
    refine (hnum_d.div hden_d (by positivity)).congr_deriv ?_
    rw [a9iiCOfA_def]
    set s : ℝ := Real.sqrt (1 + 4 * c1 * a ^ 2)
    have hs' : s ^ 2 = 1 + 4 * c1 * a ^ 2 := hs
    clear_value s
    have hden_ne : (1 + s) / (2 * c1 * a) / a + 2 ≠ 0 := by positivity
    field_simp [ha.ne', hc1.ne', hs_pos.ne', hden_ne]
    linear_combination (-4 * c1 * a ^ 2) * hs'
  · have h1_lim : Tendsto (fun a : ℝ ↦ 1 / (2 * c1 * a)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    have hsq_lim : Tendsto (fun a : ℝ ↦ Real.sqrt (1 + 4 * c1 * a ^ 2) / (2 * c1 * a))
        atTop (𝓝 (1 / Real.sqrt c1)) := by
      have hsq_pos_lim : Tendsto (fun a : ℝ ↦ (Real.sqrt (1 + 4 * c1 * a ^ 2) / (2 * c1 * a)) ^ 2)
          atTop (𝓝 (1 / c1)) := by
        have hq := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
            (by positivity : 0 < 4 * c1 ^ 2))).add_const (1 / c1)
        rw [zero_add] at hq
        refine hq.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
        rw [div_pow, hsq_sq a]; field_simp [hc1.ne', ha.ne']; ring
      have hsqrt_eq : Real.sqrt (1 / c1) = 1 / Real.sqrt c1 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [← hsqrt_eq]
      simpa using (hsq_pos_lim.sqrt).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
        exact Real.sqrt_sq (by positivity))
    simpa using (h1_lim.add hsq_lim).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a _
      rw [a9iiCOfA_def]; ring)
  · intro a ha
    have ha0 : 0 < a := h1.trans_le ha
    have hsc1 : 0 < Real.sqrt c1 := Real.sqrt_pos.mpr hc1
    have hsq_le : Real.sqrt (1 + 4 * c1 * a ^ 2) ≤ 1 + 2 * Real.sqrt c1 * a := by
      rw [Real.sqrt_le_left (by positivity)]
      have hcsq : Real.sqrt c1 ^ 2 = c1 := Real.sq_sqrt hc1.le
      nlinarith [mul_nonneg hsc1.le ha0.le]
    have h1_le : 1 / (2 * c1 * a) ≤ 1 / (c1 * lam1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [a9iiCOfA_def]
    calc (1 + Real.sqrt (1 + 4 * c1 * a ^ 2)) / (2 * c1 * a)
        ≤ (1 + (1 + 2 * Real.sqrt c1 * a)) / (2 * c1 * a) := by gcongr
      _ = 1 / (c1 * a) + 1 / Real.sqrt c1 := by
          have hcsq : Real.sqrt c1 ^ 2 = c1 := Real.sq_sqrt hc1.le
          field_simp [hc1.ne', ha0.ne', hsc1.ne']
          linear_combination 2 * a * hcsq
      _ ≤ 1 / (c1 * lam1) + 1 / Real.sqrt c1 := by gcongr

/-- Global smooth forward solution `(A, C)` of the `A = B` Class A9ii Ricci flow ODEs (`D' = 0`)
for positive initial data `(lam1, lam3)`. -/
theorem exists_ricciFlowWeightsA9ii {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    ∃ δ > 0, ∃ w : ℝ → ℝ × ℝ,
      (∀ t ∈ Ioi (-δ), 0 < (w t).1 ∧ 0 < (w t).2) ∧
      ((w 0).1 = lam1 ∧ (w 0).2 = lam3) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2) (Ioi (-δ))) ∧
      (∀ t ∈ Ioi (-δ),
        HasDerivAt (fun s ↦ (w s).1) ((w t).2 / (w t).1 + 2) t ∧
        HasDerivAt (fun s ↦ (w s).2) (-(w t).2 ^ 2 / (w t).1 ^ 2) t) ∧
      (∀ t ∈ Ioi (-δ), ((w t).1 + (w t).2) / ((w t).1 * (w t).2 ^ 2) = a9iiConst lam1 lam3) ∧
      Tendsto (fun t ↦ (w t).1) atTop atTop ∧
      Tendsto (fun t ↦ (w t).2) atTop (𝓝 (1 / Real.sqrt (a9iiConst lam1 lam3))) := by
  set c1 : ℝ := a9iiConst lam1 lam3
  have hc1 : 0 < c1 := a9iiConst_pos h1 h3
  obtain ⟨hC0, hC_pos, hC_smooth, hC_deriv, hC_tendsto, hC_bound⟩ := a9iiCOfA_props h1 h3
  set f : ℝ → ℝ := fun a ↦ a9iiCOfA c1 a / a + 2
  have hf_smooth : ContDiffOn ℝ ∞ f (Ioi 0) :=
    (hC_smooth.div contDiffOn_id fun a ha ↦ (ha : 0 < a).ne').add contDiffOn_const
  have hf_pos : ∀ a ∈ Ioi (0 : ℝ), 0 < f a := fun a ha ↦ by
    have := hC_pos a ha; have : 0 < a := ha; positivity
  set M : ℝ := (1 / (c1 * lam1) + 1 / Real.sqrt c1) / lam1 + 2
  have hM : 0 < M := by positivity
  have hf_le : ∀ a ≥ lam1, f a ≤ M := fun a ha ↦ by
    have hnum : a9iiCOfA c1 a ≤ 1 / (c1 * lam1) + 1 / Real.sqrt c1 := hC_bound a ha
    have hpos_num : 0 ≤ 1 / (c1 * lam1) + 1 / Real.sqrt c1 := by positivity
    have hdiv : a9iiCOfA c1 a / a ≤ (1 / (c1 * lam1) + 1 / Real.sqrt c1) / lam1 :=
      div_le_div₀ hpos_num hnum h1 ha
    dsimp only [f, M]; linarith
  have hdiv : Tendsto (fun u ↦ ∫ s in lam1..u, (f s)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -lam1))).atTop_mul_const (inv_pos.mpr hM))
    filter_upwards [eventually_ge_atTop lam1] with u hu
    have hIcc : Icc lam1 u ⊆ Ioi 0 := fun x hx ↦ h1.trans_le hx.1
    have h2_int : IntervalIntegrable (fun s ↦ (f s)⁻¹) volume lam1 u :=
      (hf_smooth.continuousOn.mono hIcc).inv₀ (fun x hx ↦ (hf_pos x (hIcc hx)).ne')
        |>.intervalIntegrable_of_Icc hu
    have hmono := intervalIntegral.integral_mono_on hu intervalIntegrable_const h2_int fun x hx ↦
      inv_anti₀ (hf_pos x (hIcc hx)) (hf_le x hx.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, sub_eq_add_neg] using hmono
  obtain ⟨δ, hδ, A, hA_pos, hA0, hA_smooth, hA_deriv, _, hA_tendsto, _⟩ :=
    exists_contDiffOn_ode_of_pos_rate h1 hf_smooth hf_pos hdiv
  let C : ℝ → ℝ := fun t ↦ a9iiCOfA c1 (A t)
  have hC_t_pos : ∀ t ∈ Ioi (-δ), 0 < C t := fun t ht ↦ hC_pos (A t) (hA_pos t ht)
  have hC_t_smooth : ContDiffOn ℝ ∞ C (Ioi (-δ)) :=
    hC_smooth.comp hA_smooth fun t ht ↦ hA_pos t ht
  have hode_all : ∀ t ∈ Ioi (-δ),
      HasDerivAt A (C t / A t + 2) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t) ^ 2) t := fun t ht ↦ by
    refine ⟨hA_deriv t ht, ?_⟩
    refine ((hC_deriv (A t) (hA_pos t ht)).comp t (hA_deriv t ht)).congr_deriv ?_
    dsimp only [Function.comp_def, C, f, c1]
    have hCt := hC_t_pos t ht; have hAt := hA_pos t ht
    have hnum : a9iiCOfA (a9iiConst lam1 lam3) (A t) + A t * 2 ≠ 0 := by
      dsimp only [C, c1] at hCt; positivity
    field_simp [hAt.ne', hnum]
  have h0_mem : (0 : ℝ) ∈ Ioi (-δ) := neg_lt_zero.mpr hδ
  have hC0' : C 0 = lam3 := by dsimp only [C, c1]; rw [hA0, hC0]
  have hc1_cons : ∀ t ∈ Ioi (-δ), (A t + C t) / (A t * (C t) ^ 2) = a9iiConst lam1 lam3 := by
    intro t ht
    rw [a9ii_conserved_c1 isOpen_Ioi (convex_Ioi (-δ)) (fun τ hτ ↦ (hA_pos τ hτ).ne')
      (fun τ hτ ↦ (hC_t_pos τ hτ).ne') hode_all h0_mem ht, hA0, hC0']
    rfl
  exact ⟨δ, hδ, fun t ↦ (A t, C t),
    fun t ht ↦ ⟨hA_pos t ht, hC_t_pos t ht⟩,
    ⟨hA0, hC0'⟩, ⟨hA_smooth, hC_t_smooth⟩,
    hode_all, hc1_cons, hA_tendsto, hC_tendsto.comp hA_tendsto⟩

/-- Canonical backward extension radius `δ > 0` for Class A9ii Ricci flow weights. -/
def ricciFlowHorizonA9ii (lam1 lam3 : ℝ) (h1 : 0 < lam1) (h3 : 0 < lam3) : ℝ :=
  (exists_ricciFlowWeightsA9ii h1 h3).choose

/-- Definitional unfolding of `ricciFlowHorizonA9ii`. -/
theorem ricciFlowHorizonA9ii_def (lam1 lam3 : ℝ) (h1 : 0 < lam1) (h3 : 0 < lam3) :
    ricciFlowHorizonA9ii lam1 lam3 h1 h3 = (exists_ricciFlowWeightsA9ii h1 h3).choose := by rfl

/-- Positivity of `ricciFlowHorizonA9ii`. -/
theorem ricciFlowHorizonA9ii_pos {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    0 < ricciFlowHorizonA9ii lam1 lam3 h1 h3 := by
  rw [ricciFlowHorizonA9ii_def]; exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.1

/-- Canonical global forward Ricci flow weights `(A(t), C(t))` (`B = A`, `D = λ₄`) for
Class A9ii. -/
def ricciFlowWeightsA9ii (lam1 lam3 : ℝ) (h1 : 0 < lam1) (h3 : 0 < lam3) : ℝ → ℝ × ℝ :=
  (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose

/-- Definitional unfolding of `ricciFlowWeightsA9ii`. -/
theorem ricciFlowWeightsA9ii_def (lam1 lam3 : ℝ) (h1 : 0 < lam1) (h3 : 0 < lam3) :
    ricciFlowWeightsA9ii lam1 lam3 h1 h3 =
      (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose := by rfl

/-- Strict positivity of `ricciFlowWeightsA9ii` on `(-ricciFlowHorizonA9ii, ∞)`. -/
theorem ricciFlowWeightsA9ii_pos {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA9ii lam1 lam3 h1 h3)) :
    let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
    0 < (w t).1 ∧ 0 < (w t).2 := by
  rw [ricciFlowWeightsA9ii_def]; rw [ricciFlowHorizonA9ii_def] at ht
  exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose_spec.1 t ht

/-- Initial values of `ricciFlowWeightsA9ii` at `t = 0`. -/
theorem ricciFlowWeightsA9ii_init {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
    (w 0).1 = lam1 ∧ (w 0).2 = lam3 := by
  rw [ricciFlowWeightsA9ii_def]
  exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose_spec.2.1

/-- Smoothness of `ricciFlowWeightsA9ii` on `(-ricciFlowHorizonA9ii, ∞)`. -/
theorem ricciFlowWeightsA9ii_smooth {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    let δ := ricciFlowHorizonA9ii lam1 lam3 h1 h3
    let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
    ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ (w t).2) (Ioi (-δ)) := by
  rw [ricciFlowWeightsA9ii_def, ricciFlowHorizonA9ii_def]
  exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose_spec.2.2.1

/-- `ricciFlowWeightsA9ii` solves the `A = B` Class A9ii `(A, C)` Ricci flow ODEs on
`(-ricciFlowHorizonA9ii, ∞)`. -/
theorem ricciFlowWeightsA9ii_ode {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA9ii lam1 lam3 h1 h3)) :
    let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
    HasDerivAt (fun s ↦ (w s).1) ((w t).2 / (w t).1 + 2) t ∧
    HasDerivAt (fun s ↦ (w s).2) (-(w t).2 ^ 2 / (w t).1 ^ 2) t := by
  rw [ricciFlowWeightsA9ii_def]; rw [ricciFlowHorizonA9ii_def] at ht
  exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose_spec.2.2.2.1 t ht

/-- Conserved invariant `c₁` along `ricciFlowWeightsA9ii`. -/
theorem ricciFlowWeightsA9ii_cons {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA9ii lam1 lam3 h1 h3)) :
    let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
    ((w t).1 + (w t).2) / ((w t).1 * (w t).2 ^ 2) = a9iiConst lam1 lam3 := by
  rw [ricciFlowWeightsA9ii_def]; rw [ricciFlowHorizonA9ii_def] at ht
  exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose_spec.2.2.2.2.1 t ht

/-- Unbounded growth `A(t) → +∞` for `ricciFlowWeightsA9ii`. -/
theorem ricciFlowWeightsA9ii_A_lim {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    Tendsto (fun t ↦ (ricciFlowWeightsA9ii lam1 lam3 h1 h3 t).1) atTop atTop := by
  rw [ricciFlowWeightsA9ii_def]
  exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose_spec.2.2.2.2.2.1

/-- Asymptotic convergence `C(t) → 1 / √c₁` for `ricciFlowWeightsA9ii`. -/
theorem ricciFlowWeightsA9ii_C_lim {lam1 lam3 : ℝ} (h1 : 0 < lam1) (h3 : 0 < lam3) :
    Tendsto (fun t ↦ (ricciFlowWeightsA9ii lam1 lam3 h1 h3 t).2) atTop
      (𝓝 (1 / Real.sqrt (a9iiConst lam1 lam3))) := by
  rw [ricciFlowWeightsA9ii_def]
  exact (exists_ricciFlowWeightsA9ii h1 h3).choose_spec.2.choose_spec.2.2.2.2.2.2

/-- Canonical global forward smooth Ricci flow metric family on `GroupA9` (`U3S1`) for Class A9ii
in `frameA9ii a3` with initial weights `(λ₁, λ₁, λ₃, λ₄)` (`D(t) = λ₄` constant). -/
def ricciFlowMetricA9ii (a3 lam1 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4A9 ∞ (((ℝ × ℝ) × ℝ) × ℝ)
      (fun x : GroupA9 ↦ TangentSpace I4A9 x) :=
  let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
  diagLieMetricFamilyOnFour (frameA9ii a3) (ricciFlowHorizonA9ii_pos h1 h3)
    (A := fun t ↦ (w t).1) (B := fun t ↦ (w t).1)
    (C := fun t ↦ (w t).2) (D := fun _ ↦ lam4)
    (fun _ ht ↦
      ⟨(ricciFlowWeightsA9ii_pos h1 h3 ht).1, (ricciFlowWeightsA9ii_pos h1 h3 ht).1,
       (ricciFlowWeightsA9ii_pos h1 h3 ht).2, h4⟩)

/-- Definitional unfolding of `ricciFlowMetricA9ii`. -/
theorem ricciFlowMetricA9ii_def (a3 lam1 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4 =
      let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
      diagLieMetricFamilyOnFour (frameA9ii a3) (ricciFlowHorizonA9ii_pos h1 h3)
        (A := fun t ↦ (w t).1) (B := fun t ↦ (w t).1)
        (C := fun t ↦ (w t).2) (D := fun _ ↦ lam4)
        (fun _ ht ↦
          ⟨(ricciFlowWeightsA9ii_pos h1 h3 ht).1, (ricciFlowWeightsA9ii_pos h1 h3 ht).1,
           (ricciFlowWeightsA9ii_pos h1 h3 ht).2, h4⟩) := by rfl

/-- `ricciFlowMetricA9ii` is a smooth Ricci flow on `GroupA9` (`U3S1`) on `[0, ∞)` in
`frameA9ii a3` for every `a3 : ℝ` (Section 10, Class A9ii). -/
theorem isSmoothRicciFlowOn_ricciFlowMetricA9ii (a3 lam1 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4) (Ici 0) := by
  let δ := ricciFlowHorizonA9ii lam1 lam3 h1 h3
  let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
  have hpos4 : ∀ t ∈ Ioi (-δ),
      0 < (w t).1 ∧ 0 < (w t).1 ∧ 0 < (w t).2 ∧ 0 < lam4 := fun _ ht ↦
    ⟨(ricciFlowWeightsA9ii_pos h1 h3 ht).1, (ricciFlowWeightsA9ii_pos h1 h3 ht).1,
     (ricciFlowWeightsA9ii_pos h1 h3 ht).2, h4⟩
  have hmf : LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
      (fun t ↦ diagBasisBilin (frameA9ii a3) ![(w t).1, (w t).1, (w t).2, lam4])
      (Ioi (-δ)) (isInnerProductForm_diagBasisBilin_four (frameA9ii a3) hpos4) :=
    (isMetricFlowOn_diagBasisBilin_frameA9ii_iff a3 (fun t ↦ (w t).1) (fun t ↦ (w t).1)
      (fun t ↦ (w t).2) (fun _ ↦ lam4) (Ioi (-δ))
      (fun _ ht ↦ (hpos4 _ ht).1) (fun _ ht ↦ (hpos4 _ ht).1)
      (fun _ ht ↦ (hpos4 _ ht).2.2.1) (fun _ ht ↦ (hpos4 _ ht).2.2.2)).mpr fun t ht ↦ by
      obtain ⟨hAd, hCd⟩ := ricciFlowWeightsA9ii_ode h1 h3 ht
      have hA0 := (hpos4 t ht).1.ne'; have hC0 := (hpos4 t ht).2.2.1.ne'
      dsimp only [w] at hA0 hC0
      refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · refine hAd.congr_deriv ?_; dsimp only [w]; field_simp [hA0, hC0]; ring
      · refine hAd.congr_deriv ?_; dsimp only [w]; field_simp [hA0, hC0]; ring
      · refine hCd.congr_deriv ?_; dsimp only [w]; field_simp [hA0]; ring
      · simpa using hasDerivAt_const t lam4
  obtain ⟨hAs, hCs⟩ := ricciFlowWeightsA9ii_smooth h1 h3
  rw [ricciFlowMetricA9ii_def, diagLieMetricFamilyOnFour_def]
  exact isSmoothRicciFlowOn_Ici_of_lieMetricFlow (ricciFlowHorizonA9ii_pos h1 h3) _
    (isInnerProductForm_diagBasisBilin_four (frameA9ii a3) hpos4)
    (contDiffOn_diagBasisBilin_four (frameA9ii a3) hAs hAs hCs contDiffOn_const) hmf

/-- Uniqueness on `[0, ∞)`: any positive solution `(A, C, D)` of the `A = B` Class A9ii Ricci
flow ODEs (`D' = 0`) on `[0, ∞)` with initial values `(λ₁, λ₃, λ₄)` agrees on `[0, ∞)` with
`(ricciFlowWeightsA9ii, λ₄)`. -/
theorem eq_ricciFlowWeightsA9ii_of_ode {lam1 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h3 : 0 < lam3) (_h4 : 0 < lam4)
    {A C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < A t ∧ 0 < C t)
    (h0 : A 0 = lam1 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt A (C t / A t + 2) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t) ^ 2) t ∧
      HasDerivAt D 0 t) :
    ∀ t ∈ Ici (0 : ℝ),
      (A t, C t) = ricciFlowWeightsA9ii lam1 lam3 h1 h3 t ∧ D t = lam4 := by
  set c1 : ℝ := a9iiConst lam1 lam3
  have hc1 : 0 < c1 := a9iiConst_pos h1 h3
  have hmem : ∀ {s : ℝ},
      s ∈ Ici (0 : ℝ) → s ∈ Ioi (-ricciFlowHorizonA9ii lam1 lam3 h1 h3) :=
    fun hs ↦ lt_of_lt_of_le (neg_lt_zero.mpr (ricciFlowHorizonA9ii_pos h1 h3)) hs
  let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
  have h0_w := ricciFlowWeightsA9ii_init h1 h3
  have hD_eq : ∀ t ∈ Ici (0 : ℝ), D t = lam4 := fun t ht ↦ by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := D)
      (fun s hs ↦ (hode s hs.1).2.2) ht
    rw [hc, h0.2.2]
  have hc1_eq : ∀ t ∈ Ici (0 : ℝ), (A t + C t) / (A t * (C t) ^ 2) = c1 := fun t ht ↦ by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t)
      (f := fun s ↦ (A s + C s) / (A s * (C s) ^ 2)) (fun s hs ↦ by
        obtain ⟨hAs, hCs⟩ := hpos s hs.1
        obtain ⟨hAd, hCd, _⟩ := hode s hs.1
        refine ((hAd.fun_add hCd).fun_div (hAd.fun_mul (hCd.fun_pow 2))
          (mul_ne_zero hAs.ne' (pow_ne_zero 2 hCs.ne'))).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hAs.ne', hCs.ne']; ring) ht
    simpa [h0.1, h0.2.1, c1, a9iiConst_def] using hc
  have hC1 : ∀ s ∈ Ici (0 : ℝ), C s = a9iiCOfA c1 (A s) := fun s hs ↦
    (a9iiConst_eq_iff hc1 (hpos s hs).1 (hpos s hs).2).mp (hc1_eq s hs)
  have hC2 : ∀ s ∈ Ici (0 : ℝ), (w s).2 = a9iiCOfA c1 (w s).1 := fun s hs ↦
    (a9iiConst_eq_iff hc1 (ricciFlowWeightsA9ii_pos h1 h3 (hmem hs)).1
      (ricciFlowWeightsA9ii_pos h1 h3 (hmem hs)).2).mp (ricciFlowWeightsA9ii_cons h1 h3 (hmem hs))
  obtain ⟨_, hC_pos, hC_smooth, _, _, _⟩ := a9iiCOfA_props h1 h3
  set f : ℝ → ℝ := fun a ↦ a9iiCOfA c1 a / a + 2
  have hf_smooth : ContDiffOn ℝ ∞ f (Ioi 0) :=
    (hC_smooth.div contDiffOn_id fun a ha ↦ (ha : 0 < a).ne').add contDiffOn_const
  have hf_pos : ∀ a ∈ Ioi (0 : ℝ), 0 < f a := fun a ha ↦ by
    have := hC_pos a ha; have : 0 < a := ha; positivity
  intro t ht
  have hw_pos := ricciFlowWeightsA9ii_pos h1 h3 (hmem ht)
  let F : ℝ → ℝ := fun u ↦ ∫ s in lam1..u, (f s)⁻¹
  have hF_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f u)⁻¹ u := fun u hu ↦ by
    have hcont : ContinuousOn (fun s ↦ (f s)⁻¹) (Ioi 0) :=
      hf_smooth.continuousOn.inv₀ fun s hs ↦ (hf_pos s hs).ne'
    have hIcc : uIcc lam1 u ⊆ Ioi 0 := by
      rcases le_total lam1 u with hle | hle
      · rw [uIcc_of_le hle]; exact fun x hx ↦ h1.trans_le hx.1
      · rw [uIcc_of_ge hle]; exact fun x hx ↦ hu.trans_le hx.1
    exact (intervalIntegral.integral_hasStrictDerivAt_right
      ((hcont.mono hIcc).intervalIntegrable)
      ⟨Ioi 0, isOpen_Ioi.mem_nhds hu, hcont.aestronglyMeasurable isOpen_Ioi.measurableSet⟩
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hu))).hasDerivAt
  have hF_strict : StrictMonoOn F (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
        rw [(hF_deriv u (interior_subset hu)).deriv]
        exact inv_pos.mpr (hf_pos u (interior_subset hu))
  have hF_of : ∀ {A' : ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) t, 0 < A' s) → A' 0 = lam1 →
      (∀ s ∈ Icc (0 : ℝ) t, HasDerivAt A' (f (A' s)) s) → F (A' t) = t :=
    fun {A'} hposA h0A hdA ↦ by
      have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ F (A' s) - s) (fun s hs ↦
        (((hF_deriv (A' s) (hposA s hs)).comp s (hdA s hs)).sub (hasDerivAt_id s)).congr_deriv
          (by rw [inv_mul_cancel₀ (hf_pos (A' s) (hposA s hs)).ne', sub_self])) ht
      dsimp only [F] at hc
      rw [h0A, intervalIntegral.integral_same, sub_zero, sub_eq_zero] at hc; exact hc
  have hF1 : F (A t) = t := hF_of (fun s hs ↦ (hpos s hs.1).1) h0.1 fun s hs ↦
    (hode s hs.1).1.congr_deriv (by dsimp only [f]; rw [hC1 s hs.1])
  have hF2 : F ((w t).1) = t := hF_of
    (fun s hs ↦ (ricciFlowWeightsA9ii_pos h1 h3 (hmem hs.1)).1) h0_w.1 fun s hs ↦
      (ricciFlowWeightsA9ii_ode h1 h3 (hmem hs.1)).1.congr_deriv
        (by dsimp only [f]; rw [hC2 s hs.1])
  have hAt_eq : A t = (w t).1 := hF_strict.injOn (hpos t ht).1 hw_pos.1 (hF1.trans hF2.symm)
  have hCt_eq : C t = (w t).2 := by rw [hC1 t ht, hC2 t ht, hAt_eq]
  exact ⟨Prod.ext hAt_eq hCt_eq, hD_eq t ht⟩

private theorem a9ii_asymptotics_iff {lam1 lam3 lamBar1 lamBar3 : ℝ}
    (h1 : 0 < lam1) (h3 : 0 < lam3) (hb1 : 0 < lamBar1) (hb3 : 0 < lamBar3) :
    let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
    let wBar := ricciFlowWeightsA9ii lamBar1 lamBar3 hb1 hb3
    Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) ∧
    (Tendsto (fun t ↦ (wBar t).2 / (w t).2) atTop (𝓝 1) ↔
      a9iiConst lamBar1 lamBar3 = a9iiConst lam1 lam3) := by
  intro w wBar
  let δ := ricciFlowHorizonA9ii lam1 lam3 h1 h3
  set c1 := a9iiConst lam1 lam3
  set cBar1 := a9iiConst lamBar1 lamBar3
  have hc1 : 0 < c1 := a9iiConst_pos h1 h3
  have hcBar1 : 0 < cBar1 := a9iiConst_pos hb1 hb3
  have hA_lim := ricciFlowWeightsA9ii_A_lim h1 h3
  have hABar_lim := ricciFlowWeightsA9ii_A_lim hb1 hb3
  have hC_lim := ricciFlowWeightsA9ii_C_lim h1 h3
  have hCBar_lim := ricciFlowWeightsA9ii_C_lim hb1 hb3
  have hA_div2 : Tendsto (fun t ↦ (w t).1 / (2 * t)) atTop (𝓝 1) := by
    have hAd_lim : Tendsto (fun t ↦ (w t).2 / (w t).1 + 2) atTop (𝓝 2) := by
      simpa using (hC_lim.div_atTop hA_lim).add_const 2
    have h1_lim := tendsto_div_id_of_hasDerivAt_tendsto
      (fun t ht ↦ (ricciFlowWeightsA9ii_ode h1 h3 ht).1) hAd_lim
    have h2_lim : Tendsto (fun t : ℝ ↦ ((w t).1 / t) / 2) atTop (𝓝 (2 / 2)) := h1_lim.div_const 2
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at h2_lim
    refine h2_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [div_div, mul_comm t 2]
  have hABar_div2 : Tendsto (fun t ↦ (wBar t).1 / (2 * t)) atTop (𝓝 1) := by
    have hAd_lim : Tendsto (fun t ↦ (wBar t).2 / (wBar t).1 + 2) atTop (𝓝 2) := by
      simpa using (hCBar_lim.div_atTop hABar_lim).add_const 2
    have h1_lim := tendsto_div_id_of_hasDerivAt_tendsto
      (fun t ht ↦ (ricciFlowWeightsA9ii_ode hb1 hb3 ht).1) hAd_lim
    have h2_lim : Tendsto (fun t : ℝ ↦ ((wBar t).1 / t) / 2) atTop (𝓝 (2 / 2)) :=
      h1_lim.div_const 2
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at h2_lim
    refine h2_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [div_div, mul_comm t 2]
  have hABar_div_A : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) := by
    have hq := hABar_div2.div hA_div2 one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-δ))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hAt0 := (ricciFlowWeightsA9ii_pos h1 h3 (lt_of_le_of_lt (le_max_right _ _) ht)).1.ne'
    change (wBar t).1 / (2 * t) / ((w t).1 / (2 * t)) = (wBar t).1 / (w t).1
    dsimp only [w, wBar]
    field_simp [ht0.ne', hAt0]
  have hsc1 : 0 < Real.sqrt c1 := Real.sqrt_pos.mpr hc1
  have hscBar1 : 0 < Real.sqrt cBar1 := Real.sqrt_pos.mpr hcBar1
  have hCBar_div_C : Tendsto (fun t ↦ (wBar t).2 / (w t).2) atTop
      (𝓝 ((1 / Real.sqrt cBar1) / (1 / Real.sqrt c1))) :=
    hCBar_lim.div hC_lim (one_div_ne_zero hsc1.ne')
  have hC_iff : Tendsto (fun t ↦ (wBar t).2 / (w t).2) atTop (𝓝 1) ↔ cBar1 = c1 := by
    have hlim_iff : (1 / Real.sqrt cBar1) / (1 / Real.sqrt c1) = 1 ↔ cBar1 = c1 := by
      rw [div_eq_one_iff_eq (one_div_ne_zero hsc1.ne'), one_div, one_div, _root_.inv_inj]
      constructor
      · intro h; calc cBar1 = Real.sqrt cBar1 ^ 2 := (Real.sq_sqrt hcBar1.le).symm
          _ = Real.sqrt c1 ^ 2 := by rw [h]
          _ = c1 := Real.sq_sqrt hc1.le
      · intro h; rw [h]
    rw [← hlim_iff]
    exact ⟨fun h1eq ↦ tendsto_nhds_unique hCBar_div_C h1eq, fun h1eq ↦ h1eq ▸ hCBar_div_C⟩
  exact ⟨hABar_div_A, hC_iff⟩

private lemma quasiConvergesTo_a9ii_iff_tendsto
    {a3 a3' lam1 lam3 lam4 lamBar1 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4)
    (S : ℝ → ℝ)
    (hS_nn : ∀ t ∈ Ioi (-ricciFlowHorizonA9ii lam1 lam3 h1 h3), 0 ≤ S t)
    (hS : ∀ t,
      let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3 t
      let wBar := ricciFlowWeightsA9ii lamBar1 lamBar3 hb1 hb3 t
      ∀ hb : IsInnerProductForm (diagBasisBilin (frameA9ii a3) ![w.1, w.1, w.2, lam4]),
      lieBilinDiffNormSq (diagBasisBilin (frameA9ii a3') ![wBar.1, wBar.1, wBar.2, lamBar4])
        (diagBasisBilin (frameA9ii a3) ![w.1, w.1, w.2, lam4]) hb = S t) :
    QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii a3' lamBar1 lamBar3 lamBar4 hb1 hb3 hb4)
        (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4) ↔
      Tendsto S atTop (𝓝 0) := by
  let δ := ricciFlowHorizonA9ii lam1 lam3 h1 h3
  let δBar := ricciFlowHorizonA9ii lamBar1 lamBar3 hb1 hb3
  let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
  let wBar := ricciFlowWeightsA9ii lamBar1 lamBar3 hb1 hb3
  let d := min δ δBar
  have hd : 0 < d := lt_min (ricciFlowHorizonA9ii_pos h1 h3) (ricciFlowHorizonA9ii_pos hb1 hb3)
  have hsub1 : Ioi (-d) ⊆ Ioi (-δ) := Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsub2 : Ioi (-d) ⊆ Ioi (-δBar) := Ioi_subset_Ioi (neg_le_neg (min_le_right _ _))
  have hp1 : ∀ t ∈ Ioi (-d), 0 < (w t).1 ∧ 0 < (w t).1 ∧ 0 < (w t).2 ∧ 0 < lam4 :=
    fun _ ht ↦
      ⟨(ricciFlowWeightsA9ii_pos h1 h3 (hsub1 ht)).1,
       (ricciFlowWeightsA9ii_pos h1 h3 (hsub1 ht)).1,
       (ricciFlowWeightsA9ii_pos h1 h3 (hsub1 ht)).2, h4⟩
  have hp2 : ∀ t ∈ Ioi (-d), 0 < (wBar t).1 ∧ 0 < (wBar t).1 ∧ 0 < (wBar t).2 ∧ 0 < lamBar4 :=
    fun _ ht ↦
      ⟨(ricciFlowWeightsA9ii_pos hb1 hb3 (hsub2 ht)).1,
       (ricciFlowWeightsA9ii_pos hb1 hb3 (hsub2 ht)).1,
       (ricciFlowWeightsA9ii_pos hb1 hb3 (hsub2 ht)).2, hb4⟩
  have hc1 : ∀ᶠ t in atTop,
      ricciFlowMetricA9ii a3' lamBar1 lamBar3 lamBar4 hb1 hb3 hb4 t =
      diagLieMetricFamilyOnFour (frameA9ii a3') hd hp2 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA9ii_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub2 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  have hc2 : ∀ᶠ t in atTop,
      ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4 t =
      diagLieMetricFamilyOnFour (frameA9ii a3) hd hp1 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA9ii_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub1 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  rw [quasiConvergesTo_congr_atTop hc1 hc2, diagLieMetricFamilyOnFour_def,
    diagLieMetricFamilyOnFour_def]
  exact quasiConvergesTo_lieMetricFamilyOn_iff hd _ _ _ _ S
    (fun t ht ↦ hS_nn t (hsub1 ht)) (fun t _ ↦ hS t _)

/-- Relative transition matrix `A = Λ Λ'⁻¹` for Class A9ii (Section 10.2). -/
def matA9iiTransition (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, a, 1]

/-- Definitional unfolding of `matA9iiTransition`. -/
theorem matA9iiTransition_def (a : ℝ) :
    matA9iiTransition a =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, 1, 0;
         0, 0, a, 1] := by rfl

/-- Exact formula `Λ * Λ'⁻¹ = matA9iiTransition (a3 - a3')` for Class A9ii (Section 10.2). -/
theorem matLambdaA9ii_mul_inv_eq (a3 a3' : ℝ) :
    matLambdaA9ii a3 * (matLambdaA9ii a3')⁻¹ = matA9iiTransition (a3 - a3') := by
  have hmul : matLambdaA9ii a3 = matA9iiTransition (a3 - a3') * matLambdaA9ii a3' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matLambdaA9ii, matA9iiTransition, Matrix.mul_apply, Fin.sum_univ_four]
  calc matLambdaA9ii a3 * (matLambdaA9ii a3')⁻¹
      = (matA9iiTransition (a3 - a3') * matLambdaA9ii a3') * (matLambdaA9ii a3')⁻¹ := by
          rw [← hmul]
    _ = matA9iiTransition (a3 - a3') * (matLambdaA9ii a3' * (matLambdaA9ii a3')⁻¹) :=
          Matrix.mul_assoc _ _ _
    _ = matA9iiTransition (a3 - a3') := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_det_matLambdaA9ii a3'), Matrix.mul_one]

/-- Exact 5-term Frobenius norm expansion `|ḡ - g|²_g` across two Class A9ii frames
(Section 10.2). -/
theorem lieBilinDiffNormSq_a9ii_twoFrames
    (a3 a3' A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm (diagBasisBilin (frameA9ii a3) ![A, B, C, D])) :
    let a := a3 - a3'
    lieBilinDiffNormSq (diagBasisBilin (frameA9ii a3') ![ABar, BBar, CBar, DBar])
        (diagBasisBilin (frameA9ii a3) ![A, B, C, D]) hb =
      ((A - ABar) / A) ^ 2 +
      ((B - BBar) / B) ^ 2 +
      ((C - CBar) / C) ^ 2 +
      ((D - DBar - a ^ 2 * CBar) / D) ^ 2 +
      2 * (a * CBar) ^ 2 / (C * D) := by
  intro a
  have hrel : ∀ i, frameA9ii a3 i = ∑ k, matA9iiTransition a i k • frameA9ii a3' k := by
    have hff := (frameTransform_frameTransform basisA9 (matLambdaA9ii a3) (matLambdaA9ii a3')
      (isUnit_det_matLambdaA9ii a3) (isUnit_det_matLambdaA9ii a3')).2
    rw [matLambdaA9ii_mul_inv_eq] at hff; exact hff
  clear_value a
  rw [lieBilinDiffNormSq_frameTransform_four (frameA9ii a3) (frameA9ii a3')
    (matA9iiTransition a) hrel A B C D ABar BBar CBar DBar hb, sum_four_four_eq]
  simp only [matrix_mul_diag_mul_transpose_four]; simp [matA9iiTransition]
  ring

/-- **True two-frame classification `[g]` for Class A9ii (all `a3 : ℝ`)**:
Under the true smooth Ricci flow (`D(t) = λ₄` constant), `gBar ∈ [g]` if and only if
`a3' = a3 ∧ a9iiConst lamBar1 lamBar3 = a9iiConst lam1 lam3 ∧ lamBar4 = lam4`
(a **1-parameter** family with only `lamBar1 > 0` free). -/
theorem a9ii_twoFrames_iff {a3 a3' lam1 lam3 lam4 lamBar1 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii a3' lamBar1 lamBar3 lamBar4 hb1 hb3 hb4)
        (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4) ↔
      a3' = a3 ∧ a9iiConst lamBar1 lamBar3 = a9iiConst lam1 lam3 ∧ lamBar4 = lam4 := by
  let δ := ricciFlowHorizonA9ii lam1 lam3 h1 h3
  let w := ricciFlowWeightsA9ii lam1 lam3 h1 h3
  let wBar := ricciFlowWeightsA9ii lamBar1 lamBar3 hb1 hb3
  obtain ⟨hABar_A, hC_iff⟩ := a9ii_asymptotics_iff h1 h3 hb1 hb3
  set c1 := a9iiConst lam1 lam3
  set cBar1 := a9iiConst lamBar1 lamBar3
  have hc1 : 0 < c1 := a9iiConst_pos h1 h3
  have hcBar1 : 0 < cBar1 := a9iiConst_pos hb1 hb3
  let a := a3 - a3'
  let S : ℝ → ℝ := fun t ↦
    ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 +
    ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 +
    (((w t).2 - (wBar t).2) / (w t).2) ^ 2 +
    ((lam4 - lamBar4 - a ^ 2 * (wBar t).2) / lam4) ^ 2 +
    2 * (a * (wBar t).2) ^ 2 / ((w t).2 * lam4)
  refine (quasiConvergesTo_a9ii_iff_tendsto h1 h3 h4 hb1 hb3 hb4 S
    (fun t ht ↦ by
      obtain ⟨_, hC⟩ := ricciFlowWeightsA9ii_pos h1 h3 ht
      dsimp only [S]; positivity)
    (fun t hb ↦ by
      rw [lieBilinDiffNormSq_a9ii_twoFrames a3 a3'
        (w t).1 (w t).1 (w t).2 lam4
        (wBar t).1 (wBar t).1 (wBar t).2 lamBar4 hb]
      dsimp only [S]; ring)).trans ⟨?_, ?_⟩
  · intro hsum
    have hC_sq : Tendsto (fun t ↦ (((w t).2 - (wBar t).2) / (w t).2) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hsum
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨_, hC⟩ := ricciFlowWeightsA9ii_pos h1 h3 ht
      dsimp only [S]
      have : 0 ≤ ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 +
          ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 := by positivity
      have : 0 ≤ ((lam4 - lamBar4 - a ^ 2 * (wBar t).2) / lam4) ^ 2 +
          2 * (a * (wBar t).2) ^ 2 / ((w t).2 * lam4) := by positivity
      linarith
    have hD_sq : Tendsto (fun t ↦ ((lam4 - lamBar4 - a ^ 2 * (wBar t).2) / lam4) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hsum
      filter_upwards [eventually_gt_atTop (-δ)] with t ht
      obtain ⟨_, hC⟩ := ricciFlowWeightsA9ii_pos h1 h3 ht
      dsimp only [S]
      have : 0 ≤ ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 +
          ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 +
          (((w t).2 - (wBar t).2) / (w t).2) ^ 2 := by positivity
      have : 0 ≤ 2 * (a * (wBar t).2) ^ 2 / ((w t).2 * lam4) := by positivity
      linarith
    have h5_lim0 : Tendsto (fun t ↦ 2 * (a * (wBar t).2) ^ 2 / ((w t).2 * lam4))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hsum
      · filter_upwards [eventually_gt_atTop (-δ)] with t ht
        have hC := (ricciFlowWeightsA9ii_pos h1 h3 ht).2
        positivity
      · filter_upwards [eventually_gt_atTop (-δ)] with t ht
        dsimp only [S]
        have : 0 ≤ ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 +
            ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2 +
            (((w t).2 - (wBar t).2) / (w t).2) ^ 2 +
            ((lam4 - lamBar4 - a ^ 2 * (wBar t).2) / lam4) ^ 2 := by positivity
        linarith
    have h5_limL : Tendsto (fun t ↦ 2 * (a * (wBar t).2) ^ 2 / ((w t).2 * lam4)) atTop
        (𝓝 (2 * (a * (1 / Real.sqrt cBar1)) ^ 2 / ((1 / Real.sqrt c1) * lam4))) := by
      have hC_lim := ricciFlowWeightsA9ii_C_lim h1 h3
      have hCBar_lim := ricciFlowWeightsA9ii_C_lim hb1 hb3
      have hden_ne : (1 / Real.sqrt c1) * lam4 ≠ 0 :=
        mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr hc1).ne') h4.ne'
      exact ((tendsto_const_nhds.mul (hCBar_lim.const_mul a |>.pow 2)).div
        (hC_lim.mul_const lam4) hden_ne).congr fun t ↦ rfl
    have ha_eq0 : a = 0 := by
      have heq := tendsto_nhds_unique h5_limL h5_lim0
      rw [div_eq_zero_iff] at heq
      have hnum0 : 2 * (a * (1 / Real.sqrt cBar1)) ^ 2 = 0 :=
        heq.resolve_right (mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr hc1).ne') h4.ne')
      have hsq0 : a * (1 / Real.sqrt cBar1) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum0).resolve_left (by norm_num))
      exact (mul_eq_zero.mp hsq0).resolve_right
        (one_div_ne_zero (Real.sqrt_pos.mpr hcBar1).ne')
    have ha3'_eq : a3' = a3 := by dsimp only [a] at ha_eq0; linarith
    have hD_lim : Tendsto (fun t ↦ (lam4 - lamBar4 - a ^ 2 * (wBar t).2) / lam4) atTop (𝓝 0) :=
      tendsto_zero_of_sq_tendsto_zero hD_sq
    simp only [ha_eq0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      sub_zero] at hD_lim
    have hlam4_eq : lamBar4 = lam4 := by
      have heq := tendsto_nhds_unique hD_lim tendsto_const_nhds
      rw [eq_comm, div_eq_zero_iff] at heq
      have hsub0 : lam4 - lamBar4 = 0 := heq.resolve_right h4.ne'
      linarith
    exact ⟨ha3'_eq, hC_iff.mp (tendsto_div_eq_one_of_sq_rel_zero
      (by
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        exact (ricciFlowWeightsA9ii_pos h1 h3 ht).2)
      hC_sq), hlam4_eq⟩
  · rintro ⟨ha3_eq, hceq, hlam4_eq⟩
    have ha0 : a = 0 := by dsimp only [a]; linarith
    have h1t : Tendsto (fun t ↦ ((w t).1 - (wBar t).1) ^ 2 / (w t).1 ^ 2) atTop (𝓝 0) := by
      have hq := tendsto_sq_rel_zero_of_div_eq_one
        (by
          filter_upwards [eventually_gt_atTop (-δ)] with t ht
          exact (ricciFlowWeightsA9ii_pos h1 h3 ht).1)
        hABar_A
      refine hq.congr' (Eventually.of_forall fun t ↦ ?_); ring
    have h3t := tendsto_sq_rel_zero_of_div_eq_one
      (by
        filter_upwards [eventually_gt_atTop (-δ)] with t ht
        exact (ricciFlowWeightsA9ii_pos h1 h3 ht).2)
      (hC_iff.mpr hceq)
    have h4t : Tendsto (fun t ↦ ((lam4 - lamBar4 - a ^ 2 * (wBar t).2) / lam4) ^ 2)
        atTop (𝓝 0) := by
      simp [ha0, hlam4_eq]
    have h5t : Tendsto (fun t ↦ 2 * (a * (wBar t).2) ^ 2 / ((w t).2 * lam4)) atTop (𝓝 0) := by
      simp [ha0]
    dsimp only [S]
    simpa using (((h1t.add h1t).add h3t).add h4t).add h5t

/-- **True within-frame classification `[g]_α` for Class A9ii (all `a3 : ℝ`)**:
In a common diagonalizing frame `frameA9ii a3`, `gBar ∈ [g]_α` if and only if
`a9iiConst lamBar1 lamBar3 = a9iiConst lam1 lam3 ∧ lamBar4 = lam4`
(a **1-parameter** family with only `lamBar1 > 0` free). -/
theorem a9ii_sameFrame_iff {a3 lam1 lam3 lam4 lamBar1 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii a3 lamBar1 lamBar3 lamBar4 hb1 hb3 hb4)
        (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4) ↔
      a9iiConst lamBar1 lamBar3 = a9iiConst lam1 lam3 ∧ lamBar4 = lam4 := by
  simpa using a9ii_twoFrames_iff (a3 := a3) (a3' := a3) h1 h3 h4 hb1 hb3 hb4

/-- **1-parameter rigidity of `[g]_α`**: For every `a3 : ℝ`, positive `(lam1, lam3, lam4)`,
and every `lamBar1 > 0`, there is a unique pair `(lamBar3, lamBar4)` with `0 < lamBar3, lamBar4`
whose `ricciFlowMetricA9ii` quasi-converges to `ricciFlowMetricA9ii a3 lam1 lam3 lam4`. -/
theorem a9ii_sameFrame_unique_params {a3 lam1 lam3 lam4 lamBar1 : ℝ}
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4) (hb1 : 0 < lamBar1) :
    ∃! p : ℝ × ℝ, ∃ (hb3 : 0 < p.1) (hb4 : 0 < p.2),
      QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii a3 lamBar1 p.1 p.2 hb1 hb3 hb4)
        (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4) := by
  set c1 := a9iiConst lam1 lam3
  have hc1 : 0 < c1 := a9iiConst_pos h1 h3
  have hcof_pos : 0 < a9iiCOfA c1 lamBar1 := (a9iiCOfA_props h1 h3).2.1 lamBar1 hb1
  refine ⟨(a9iiCOfA c1 lamBar1, lam4), ⟨hcof_pos, h4, ?_⟩, ?_⟩
  · rw [a9ii_sameFrame_iff h1 h3 h4 hb1 hcof_pos h4]
    exact ⟨(a9iiConst_eq_iff hc1 hb1 hcof_pos).mpr rfl, rfl⟩
  · rintro ⟨b3, b4⟩ ⟨hb3, hb4, hqc⟩
    rw [a9ii_sameFrame_iff h1 h3 h4 hb1 hb3 hb4] at hqc
    exact Prod.ext ((a9iiConst_eq_iff hc1 hb1 hb3).mp hqc.1) hqc.2

/-- **1-parameter rigidity of `[g]`**: For every `a3 : ℝ`, positive `(lam1, lam3, lam4)`,
and every `lamBar1 > 0`, there is a unique triple `(a3', lamBar3, lamBar4)` with
`0 < lamBar3, lamBar4` whose `ricciFlowMetricA9ii` quasi-converges to
`ricciFlowMetricA9ii a3 lam1 lam3 lam4`. -/
theorem a9ii_twoFrames_unique_params {a3 lam1 lam3 lam4 lamBar1 : ℝ}
    (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4) (hb1 : 0 < lamBar1) :
    ∃! q : ℝ × ℝ × ℝ, ∃ (hb3 : 0 < q.2.1) (hb4 : 0 < q.2.2),
      QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii q.1 lamBar1 q.2.1 q.2.2 hb1 hb3 hb4)
        (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4) := by
  set c1 := a9iiConst lam1 lam3
  have hc1 : 0 < c1 := a9iiConst_pos h1 h3
  have hcof_pos : 0 < a9iiCOfA c1 lamBar1 := (a9iiCOfA_props h1 h3).2.1 lamBar1 hb1
  refine ⟨(a3, a9iiCOfA c1 lamBar1, lam4), ⟨hcof_pos, h4, ?_⟩, ?_⟩
  · rw [a9ii_twoFrames_iff h1 h3 h4 hb1 hcof_pos h4]
    exact ⟨rfl, (a9iiConst_eq_iff hc1 hb1 hcof_pos).mpr rfl, rfl⟩
  · rintro ⟨a3', b3, b4⟩ ⟨hb3, hb4, hqc⟩
    rw [a9ii_twoFrames_iff h1 h3 h4 hb1 hb3 hb4] at hqc
    exact Prod.ext hqc.1 (Prod.ext ((a9iiConst_eq_iff hc1 hb1 hb3).mp hqc.2.1) hqc.2.2)

/-! ### 10.3. Disproofs of Section 10.2 Claims and Non-Vacuity -/

/-- **Disproof of `main.tex:993` (`-2 Ric[Y₃, Y₃]` formula)**:
For every `a3 ≠ 0` and every positive diagonal metric weights `w : Fin 4 → ℝ` on `GroupA9` in
`frameA9ii a3`, `-2 Ric[Y₃, Y₃]` is NOT equal to `a3² (w₀ + w₁)² / (w₀ w₁)` (it equals
`a3² (w₀ - w₁)² / (w₀ w₁)`). -/
theorem disproof_a9ii_ricci_33_formula {a3 : ℝ} (ha3 : a3 ≠ 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) :
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin (frameA9ii a3) w)
        (isInnerProductForm_diagBasisBilin (frameA9ii a3) hw)
        (frameA9ii a3 3) (frameA9ii a3 3) ≠
      a3 ^ 2 * (w 0 + w 1) ^ 2 / (w 0 * w 1) := by
  have hdiag := (a9ii_ricci_diag a3 hw).2.2.2
  rw [hdiag]
  intro heq
  have h0 := hw 0; have h1 := hw 1
  have hmul : a3 ^ 2 * (w 0 - w 1) ^ 2 = a3 ^ 2 * (w 0 + w 1) ^ 2 := by
    have h01 : w 0 * w 1 ≠ 0 := (mul_pos h0 h1).ne'
    calc a3 ^ 2 * (w 0 - w 1) ^ 2
        = (a3 ^ 2 * (w 0 - w 1) ^ 2 / (w 0 * w 1)) * (w 0 * w 1) := by field_simp [h01]
      _ = (a3 ^ 2 * (w 0 + w 1) ^ 2 / (w 0 * w 1)) * (w 0 * w 1) := by rw [heq]
      _ = a3 ^ 2 * (w 0 + w 1) ^ 2 := by field_simp [h01]
  have hdiff : 4 * a3 ^ 2 * (w 0 * w 1) = 0 := by linarith
  have hpos : 0 < 4 * a3 ^ 2 * (w 0 * w 1) := by positivity
  linarith

/-- **Disproof of `main.tex:993,996` (`dD/dt` ODE)**:
For every `a3 ≠ 0` and every smooth/differentiable positive diagonal Ricci flow
`diagBasisBilin (frameA9ii a3) ![A t, B t, C t, D t]` on `GroupA9` over `s` (`t ∈ s`), we have
`A t = B t` and `HasDerivAt D 0 t`; consequently, neither `HasDerivAt D (a3² (A+B)²/(AB)) t` nor
`HasDerivAt D (4 a3²) t` can hold at any `t ∈ s`. -/
theorem disproof_a9ii_dD_dt_ode {a3 : ℝ} (ha3 : a3 ≠ 0) {A B C D : ℝ → ℝ} {s : Set ℝ}
    (hA : ∀ t ∈ s, 0 < A t) (hB : ∀ t ∈ s, 0 < B t)
    (hC : ∀ t ∈ s, 0 < C t) (hD : ∀ t ∈ s, 0 < D t)
    (hmf : LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin (frameA9ii a3) ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin (frameA9ii a3)
          (fun i ↦ by fin_cases i <;> simp [hA t ht, hB t ht, hC t ht, hD t ht])))
    {t : ℝ} (ht : t ∈ s) :
    (A t = B t ∧ HasDerivAt D 0 t) ∧
    ¬ HasDerivAt D (((A t + B t) ^ 2) / (A t * B t) * a3 ^ 2) t ∧
    ¬ HasDerivAt D (4 * a3 ^ 2) t := by
  obtain ⟨hAB, _, _, hD0⟩ := a9ii_metricFlow_forces_eq_and_const_D ha3 hA hB hC hD hmf t ht
  refine ⟨⟨hAB, hD0⟩, ?_, ?_⟩
  · intro hbad
    have huniq := hD0.unique hbad
    have hA0 := hA t ht
    rw [hAB] at huniq
    have h4 : 0 = 4 * a3 ^ 2 := by
      calc (0 : ℝ) = ((B t + B t) ^ 2) / (B t * B t) * a3 ^ 2 := huniq
        _ = 4 * a3 ^ 2 := by field_simp [(hB t ht).ne']; ring
    have hpos : 0 < 4 * a3 ^ 2 := by positivity
    linarith
  · intro hbad
    have huniq := hD0.unique hbad
    have hpos : 0 < 4 * a3 ^ 2 := by positivity
    linarith

/-- **Disproof of Lemma 10.1 (`main.tex:1004`)**:
Under all standing hypotheses of Class A9ii (`GroupA9`, `frameA9ii a3`, `a3 ∈ ℝ`), `[g]_α` is
NOT a 2-parameter family:
(1) For every `a3 : ℝ`, positive `(lam1, lam3, lam4)` and `(lamBar1, lamBar3, lamBar4)`,
    `lamBar4 ≠ lam4` prevents `QuasiConvergesTo gBar g` even when
    `a9iiConst lamBar1 lamBar3 = a9iiConst lam1 lam3`;
(2) Explicitly at `a3 = 1 ≠ 0` with `(lam1, lam3, lam4) = (1, 1, 1)` and
    `(lamBar1, lamBar3, lamBar4) = (1, 1, 2)`, both are smooth Ricci flows on `GroupA9` on
    `[0, ∞)` sharing `a9iiConst 1 1 = 2`, yet `¬ QuasiConvergesTo gBar g` (in fact
    `|ḡ(t) - g(t)|²_{g(t)} = 1` for all `t ≥ 0`). -/
theorem disproof_lemma_10_1_a9ii :
    (∀ (a3 lam1 lam3 lam4 lamBar1 lamBar3 lamBar4 : ℝ)
      (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4)
      (hb1 : 0 < lamBar1) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4),
      lamBar4 ≠ lam4 →
      ¬ QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii a3 lamBar1 lamBar3 lamBar4 hb1 hb3 hb4)
        (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4)) ∧
    ((1 : ℝ) ≠ 0 ∧ a9iiConst 1 1 = a9iiConst 1 1 ∧ (2 : ℝ) ≠ 1 ∧
      TauCeti.Manifold.IsSmoothRicciFlowOn
        (ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one) (Ici 0) ∧
      TauCeti.Manifold.IsSmoothRicciFlowOn
        (ricciFlowMetricA9ii 1 1 1 2 zero_lt_one zero_lt_one zero_lt_two) (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        metricDiffNormSq (I := I4A9)
          (ricciFlowMetricA9ii 1 1 1 2 zero_lt_one zero_lt_one zero_lt_two t)
          (ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one t) 1 = 1) ∧
      ¬ QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii 1 1 1 2 zero_lt_one zero_lt_one zero_lt_two)
        (ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one)) := by
  refine ⟨?_, ⟨one_ne_zero, rfl, by norm_num,
    isSmoothRicciFlowOn_ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one,
    isSmoothRicciFlowOn_ricciFlowMetricA9ii 1 1 1 2 zero_lt_one zero_lt_one zero_lt_two,
    ?_, ?_⟩⟩
  · intro a3 lam1 lam3 lam4 lamBar1 lamBar3 lamBar4 h1 h3 h4 hb1 hb3 hb4 hne hqc
    rw [a9ii_sameFrame_iff h1 h3 h4 hb1 hb3 hb4] at hqc
    exact hne hqc.2
  · intro t ht
    have ht1 : t ∈ Ioi (-ricciFlowHorizonA9ii 1 1 zero_lt_one zero_lt_one) :=
      lt_of_lt_of_le (neg_lt_zero.mpr (ricciFlowHorizonA9ii_pos zero_lt_one zero_lt_one)) ht
    rw [ricciFlowMetricA9ii_def, ricciFlowMetricA9ii_def,
      diagLieMetricFamilyOnFour_of_mem _ _ _ ht1,
      diagLieMetricFamilyOnFour_of_mem _ _ _ ht1,
      metricDiffNormSq_lieLeftInvariantMetric,
      lieBilinDiffNormSq_a9ii_twoFrames]
    norm_num
  · intro hqc
    rw [a9ii_sameFrame_iff zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one zero_lt_two] at hqc
    norm_num at hqc

/-- **Disproof of Theorem 10.2 (`main.tex:1085`)**:
Under all standing hypotheses of Class A9ii (`GroupA9`, `frameA9ii a3`), `[g]` is NOT a
2-parameter family:
(1) Across two frames `frameA9ii a3` and `frameA9ii a3'`, `a3' ≠ a3 ∨ lamBar4 ≠ lam4` prevents
    `QuasiConvergesTo gBar g` even when `a9iiConst lamBar1 lamBar3 = a9iiConst lam1 lam3`;
(2) Explicitly at `a3 = 1 ≠ 0`, BOTH `(a3', lamBar1, lamBar3, lamBar4) = (1, 1, 1, 2)` AND
    opposite-sign `(-1, 1, 1, 1)` (where `(-1)² = 1²` and `a9iiConst 1 1 = a9iiConst 1 1`)
    fail to quasi-converge to `ricciFlowMetricA9ii 1 1 1 1`. -/
theorem disproof_theorem_10_2_a9ii :
    (∀ (a3 a3' lam1 lam3 lam4 lamBar1 lamBar3 lamBar4 : ℝ)
      (h1 : 0 < lam1) (h3 : 0 < lam3) (h4 : 0 < lam4)
      (hb1 : 0 < lamBar1) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4),
      (a3' ≠ a3 ∨ lamBar4 ≠ lam4) →
      ¬ QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii a3' lamBar1 lamBar3 lamBar4 hb1 hb3 hb4)
        (ricciFlowMetricA9ii a3 lam1 lam3 lam4 h1 h3 h4)) ∧
    (¬ QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii 1 1 1 2 zero_lt_one zero_lt_one zero_lt_two)
        (ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one) ∧
      (-1 : ℝ) ^ 2 = (1 : ℝ) ^ 2 ∧
      TauCeti.Manifold.IsSmoothRicciFlowOn
        (ricciFlowMetricA9ii (-1) 1 1 1 zero_lt_one zero_lt_one zero_lt_one) (Ici 0) ∧
      ¬ QuasiConvergesTo (I := I4A9)
        (ricciFlowMetricA9ii (-1) 1 1 1 zero_lt_one zero_lt_one zero_lt_one)
        (ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one)) := by
  refine ⟨?_, disproof_lemma_10_1_a9ii.2.2.2.2.2.2.2, by norm_num,
    isSmoothRicciFlowOn_ricciFlowMetricA9ii (-1) 1 1 1 zero_lt_one zero_lt_one zero_lt_one, ?_⟩
  · intro a3 a3' lam1 lam3 lam4 lamBar1 lamBar3 lamBar4 h1 h3 h4 hb1 hb3 hb4 hne hqc
    rw [a9ii_twoFrames_iff h1 h3 h4 hb1 hb3 hb4] at hqc
    rcases hne with ha | hl
    · exact ha hqc.1
    · exact hl hqc.2.2
  · intro hqc
    rw [a9ii_twoFrames_iff zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one zero_lt_one] at hqc
    norm_num at hqc

/-- **Standing-hypothesis non-vacuity for Class A9ii on `GroupA9`**:
All standing and local hypotheses (`GroupA9` is unimodular and non-abelian, `a3 = 1 ≠ 0`,
positivity of initial weights) are jointly inhabited by distinct smooth Ricci flows
`(1, 1, 1, 1)` and `(1, 2/7, 2, 1)` on `[0, ∞)` satisfying `QuasiConvergesTo gBar g`. -/
theorem a9ii_standing_hypotheses_nonvacuous :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4A9 GroupA9) ∧
    ⁅basisA9 0, basisA9 1⁆ ≠ 0 ∧
    (1 : ℝ) ≠ 0 ∧
    (0 : ℝ) < (2 / 7 : ℝ) ∧ (0 : ℝ) < (2 : ℝ) ∧ (0 : ℝ) < (1 : ℝ) ∧
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one) (Ici 0) ∧
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA9ii 1 (2 / 7) 2 1 (by norm_num) zero_lt_two zero_lt_one) (Ici 0) ∧
    ricciFlowMetricA9ii 1 (2 / 7) 2 1 (by norm_num) zero_lt_two zero_lt_one 0 ≠
      ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one 0 ∧
    QuasiConvergesTo (I := I4A9)
      (ricciFlowMetricA9ii 1 (2 / 7) 2 1 (by norm_num) zero_lt_two zero_lt_one)
      (ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one) := by
  have hbr_ne : ⁅basisA9 0, basisA9 1⁆ ≠ 0 := by
    rw [bracket_basisA9_zero_one, neg_ne_zero]
    exact basisA9.ne_zero 2
  have hneq : ricciFlowMetricA9ii 1 (2 / 7) 2 1 (by norm_num) zero_lt_two zero_lt_one 0 ≠
      ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one 0 := by
    intro heq
    have hval := congr_arg
      (fun g : ContMDiffRiemannianMetric I4A9 ∞ (((ℝ × ℝ) × ℝ) × ℝ)
          (fun x : GroupA9 ↦ TangentSpace I4A9 x) ↦
        g.inner (1 : GroupA9) (frameA9ii 1 0) (frameA9ii 1 0)) heq
    have h0a : (0 : ℝ) ∈ Ioi (-ricciFlowHorizonA9ii (2 / 7) 2 (by norm_num) zero_lt_two) :=
      neg_lt_zero.mpr (ricciFlowHorizonA9ii_pos (by norm_num) zero_lt_two)
    have h0b : (0 : ℝ) ∈ Ioi (-ricciFlowHorizonA9ii 1 1 zero_lt_one zero_lt_one) :=
      neg_lt_zero.mpr (ricciFlowHorizonA9ii_pos zero_lt_one zero_lt_one)
    rw [ricciFlowMetricA9ii_def, ricciFlowMetricA9ii_def,
      diagLieMetricFamilyOnFour_of_mem _ _ _ h0a,
      diagLieMetricFamilyOnFour_of_mem _ _ _ h0b,
      lieLeftInvariantMetric_inner_one, lieLeftInvariantMetric_inner_one,
      diagBasisBilin_apply_basis, diagBasisBilin_apply_basis] at hval
    have hw1 := (ricciFlowWeightsA9ii_init (lam1 := (2 / 7 : ℝ)) (lam3 := (2 : ℝ))
      (by norm_num) zero_lt_two).1
    have hw2 := (ricciFlowWeightsA9ii_init (lam1 := (1 : ℝ)) (lam3 := (1 : ℝ))
      zero_lt_one zero_lt_one).1
    simp only [Matrix.cons_val_zero, hw1, hw2] at hval
    norm_num at hval
  refine ⟨instIsUnimodularGroupA9, hbr_ne, one_ne_zero, by norm_num, zero_lt_two, zero_lt_one,
    isSmoothRicciFlowOn_ricciFlowMetricA9ii 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one,
    isSmoothRicciFlowOn_ricciFlowMetricA9ii 1 (2 / 7) 2 1 (by norm_num) zero_lt_two zero_lt_one,
    hneq, ?_⟩
  rw [a9ii_sameFrame_iff zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) zero_lt_two zero_lt_one]
  refine ⟨?_, rfl⟩
  rw [a9iiConst_def, a9iiConst_def]
  norm_num

end ClassA9

end Papers.arxiv_1501_00793

end
