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

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasi-Convergence of the Ricci Flow on Solvable Class A3

Formalization of Section 4 (class **A3**, `U1[Z, Z̄, 1]`, including the `k = 0` boundary case) of
Songbo Hou, *Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
(`arXiv:1501.00793v2`), proved in Lean with standard Lean axioms:

1. **Frame and Ricci flow ODEs (`main.tex:296–308`)**: `matLambdaA3` (`det = 1`), bracket
   preservation on `GroupA3 k`, Koszul Ricci curvature, and the ODEs `A' = -(A^2 - B^2)/(B D)`,
   `B' = -(B^2 - A^2)/(A D)`, `C' = 0`, `D' = ((A - B)^2 + 12 k^2 A B)/(A B)`.
2. **Global flow, uniqueness, and asymptotics (`main.tex:316–321`)**: `A(t) B(t) = lam1 lam2`,
   `C(t) = lam3`, canonical `ricciFlowA3` on `(-ricciFlowHorizonA3, ∞)`, ODE uniqueness
   `eq_ricciFlowWeightsA3_of_ode`, `A(t), B(t) → √(lam1 lam2)`, `D(t)/t → 12 k^2` (`k ≠ 0`), and
   `D(t) → asympDA3 lam1 lam2 lam4` (`k = 0`).
3. **Classifications (`main.tex:313, 325–329`) & `k = 0` boundary (`main.tex:313–322`)**:
   Lemma 4.1 and Section 4.2 for `k ≠ 0`; counterexample `(1,1,1,1)` vs `(1,1,1,2)` and sharp
   `[g]_α` / `[g]` classifications for `k = 0`.

## Main declarations

* `Papers.arxiv_1501_00793.matLambdaA3`, `Papers.arxiv_1501_00793.frameA3`,
  `Papers.arxiv_1501_00793.isMetricFlowOn_A3_iff`, `Papers.arxiv_1501_00793.dA3OfA`,
  `Papers.arxiv_1501_00793.asympDA3`, `Papers.arxiv_1501_00793.exists_smoothRicciFlowA3`,
  `Papers.arxiv_1501_00793.ricciFlowHorizonA3`, `Papers.arxiv_1501_00793.ricciFlowWeightsA3`,
  `Papers.arxiv_1501_00793.ricciFlowA3`,
  `Papers.arxiv_1501_00793.isSmoothRicciFlowOn_ricciFlowA3`,
  `Papers.arxiv_1501_00793.eq_ricciFlowWeightsA3_of_ode`,
  `Papers.arxiv_1501_00793.lemma_4_1_A3`, `Papers.arxiv_1501_00793.theorem_4_2_A3`,
  `Papers.arxiv_1501_00793.a3_k_zero_counterexample`,
  `Papers.arxiv_1501_00793.a3_k_zero_twoFrames_iff`,
  `Papers.arxiv_1501_00793.a3_k_zero_classification`

## Source correspondence

* `main.tex`, Section 4 (lines 289–330).

## Formalization Notes

* Section 4, Lemma 4.1 (lines 313–322): Lemma 4.1 requires `k ≠ 0`; when `k = 0`,
  `D(t) → D_∞ = lam4 * (lam1 + lam2) / (2 * √(lam1 * lam2)) < ∞`, forcing full frame rigidity
  and reducing `[g]_α` and `[g]` to `1`-parameter families (`lamBar1 > 0` free).
-/

@[expose] public noncomputable section

open Bundle FiberBundle Filter Function Manifold MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

/-! ### 4. Class A3 (`U1[Z, Z̄, 1]`, Section 4 & `k = 0` Boundary Case) -/

section ClassA3

/-- Diagonalizing frame matrix `Λ` for class **A3** (`main.tex:298–303`). -/
def matLambdaA3 (a4 a5 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  matLowerTri4 a4 a5 a6

@[simp] theorem det_matLambdaA3 (a4 a5 a6 : ℝ) :
    (matLambdaA3 a4 a5 a6).det = 1 := det_matLambdaA2 a4 a5 a6

theorem isUnit_det_matLambdaA3 (a4 a5 a6 : ℝ) : IsUnit (matLambdaA3 a4 a5 a6).det :=
  isUnit_det_matLambdaA2 a4 a5 a6

/-- Transition matrix `Λ * Λ'⁻¹` between two diagonalizing frames for class **A3**
(`main.tex:325–329`). -/
theorem matLambdaA3_mul_inv (a4 a5 a6 a4' a5' a6' : ℝ) :
    matLambdaA3 a4 a5 a6 * (matLambdaA3 a4' a5' a6')⁻¹ =
      matLowerTri4 (a4 - a4') (a5 - a5') (a6 - a6') :=
  matLambdaA2_mul_inv a4 a5 a6 a4' a5' a6'

/-- Adapted left-invariant frame `α = (Y₁, Y₂, Y₃, Y₄)` on `GroupA3 k` (`main.tex:296`). -/
def frameA3 (k a4 a5 a6 : ℝ) :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv (GroupA3 k)) :=
  frameTransform (basisA3 k) (matLambdaA3 a4 a5 a6) (isUnit_det_matLambdaA3 a4 a5 a6)

/-- `frameA3 k a4 a5 a6` has the exact same Lie brackets and structure constants as `basisA3 k`. -/
theorem bracket_frameA3 (k a4 a5 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA3 k a4 a5 a6 i, frameA3 k a4 a5 a6 j⁆ =
      ∑ r : Fin 4, solvStructConst (matA3 k) i j r • frameA3 k a4 a5 a6 r := by
  refine frameTransform_lie_bracket (basisA3 k) (solvStructConst (matA3 k))
    (bracket_solvBasis4 (matA3 k)) (matLambdaA3 a4 a5 a6) (isUnit_det_matLambdaA3 a4 a5 a6) ?_ i j
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp only [matLambdaA3, matLowerTri4_apply, Fin.sum_univ_four, solvStructConst_def,
      matA3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, add_lie, lie_add, smul_lie, lie_smul, neg_smul, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.tail_cons, Matrix.head_cons, Matrix.head_fin_const, Matrix.of_apply, one_smul,
      zero_smul, smul_zero, add_zero, zero_add, lie_self, neg_mul, neg_neg, neg_zero,
      neg_add_rev, smul_add, dite_smul, Finset.sum_const_zero,
      bracket_solvBasis4_zero_one, bracket_solvBasis4_zero_two, bracket_basisA3_zero_three,
      bracket_solvBasis4_one_zero, bracket_solvBasis4_one_two, bracket_basisA3_one_three,
      bracket_solvBasis4_two_zero, bracket_solvBasis4_two_one, bracket_basisA3_two_three,
      bracket_basisA3_three_zero, bracket_basisA3_three_one, bracket_basisA3_three_two,
      Fin.reduceEq, dite_eq_ite, ite_self, Fin.coe_ofNat_eq_mod, Nat.succ_eq_add_one,
      Nat.reduceAdd, Nat.zero_mod, Nat.ofNat_pos, Nat.one_mod, Nat.one_lt_ofNat, Nat.reduceMod,
      Nat.lt_add_one, Nat.mod_succ, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] <;>
    abel

private theorem koszulChristoffel_matA3_eval (k A B C D : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (i j p : Fin 4) :
    koszulChristoffel (solvStructConst (matA3 k)) ![A, B, C, D] i j p =
      if i = 0 ∧ j = 0 ∧ p = 3 then -k * A / D
      else if (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ p = 3 then (A - B) / (2 * D)
      else if i = 1 ∧ j = 1 ∧ p = 3 then -k * B / D
      else if i = 2 ∧ j = 2 ∧ p = 3 then 2 * k * C / D
      else if i = 0 ∧ j = 3 ∧ p = 0 then k
      else if i = 0 ∧ j = 3 ∧ p = 1 then (B - A) / (2 * B)
      else if i = 3 ∧ j = 0 ∧ p = 1 then (-B - A) / (2 * B)
      else if i = 1 ∧ j = 3 ∧ p = 0 then (B - A) / (2 * A)
      else if i = 3 ∧ j = 1 ∧ p = 0 then (A + B) / (2 * A)
      else if i = 1 ∧ j = 3 ∧ p = 1 then k
      else if i = 2 ∧ j = 3 ∧ p = 2 then -2 * k
      else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases p <;>
    simp only [koszulChristoffel_def, solvStructConst_def, matA3_def] <;> norm_num <;>
    field_simp [hA.ne', hB.ne', hC.ne'] <;> ring

/-- Exact Koszul Ricci curvature on `GroupA3 k` in `frameA3 k a4 a5 a6` for `diagForm4`:
`Ric_11 = (A^2 - B^2)/(2 B D)`, `Ric_22 = (B^2 - A^2)/(2 A D)`, `Ric_33 = 0`,
`Ric_44 = -((A - B)^2 + 12 k^2 A B)/(2 A B)`, and off-diagonal entries vanish. -/
theorem ricciOfForm_diagForm4_A3 (k a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (i j : Fin 4) :
    LieAlgebra.ricciOfForm (diagForm4 (frameA3 k a4 a5 a6) A B C D)
      (isInnerProductForm_diagForm4 (frameA3 k a4 a5 a6) hA hB hC hD)
      (frameA3 k a4 a5 a6 i) (frameA3 k a4 a5 a6 j) =
      match i, j with
      | 0, 0 => (A ^ 2 - B ^ 2) / (2 * B * D)
      | 1, 1 => (B ^ 2 - A ^ 2) / (2 * A * D)
      | 3, 3 => -((A - B) ^ 2 + 12 * k ^ 2 * A * B) / (2 * A * B)
      | _, _ => 0 := by
  have h := ricciOfForm_diagBasisBilin_apply (frameA3 k a4 a5 a6)
    (solvStructConst (matA3 k)) (bracket_frameA3 k a4 a5 a6) (w := ![A, B, C, D])
    (hw := fun p ↦ by fin_cases p <;> assumption) i j
  have h' : LieAlgebra.ricciOfForm (diagForm4 (frameA3 k a4 a5 a6) A B C D)
      (isInnerProductForm_diagForm4 (frameA3 k a4 a5 a6) hA hB hC hD)
      (frameA3 k a4 a5 a6 i) (frameA3 k a4 a5 a6 j) = _ := h
  rw [h']
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_four, koszulChristoffel_matA3_eval k A B C D hA hB hC] <;>
    simp [solvStructConst_def, matA3_def] <;>
    field_simp [hA.ne', hB.ne', hC.ne', hD.ne'] <;> ring

/-- **Class A3 Ricci flow ODE (`main.tex:307–308`)**:
`A' = -(A^2 - B^2)/(B D)`, `B' = -(B^2 - A^2)/(A D)`, `C' = 0`,
`D' = ((A - B)^2 + 12 k^2 A B)/(A B)`. -/
theorem isMetricFlowOn_A3_iff (k a4 a5 a6 : ℝ) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hw : ∀ t ∈ s, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq)
        (fun t ↦ diagForm4 (frameA3 k a4 a5 a6) (A t) (B t) (C t) (D t)) s
        (fun t ht ↦ isInnerProductForm_diagForm4 (frameA3 k a4 a5 a6)
          (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) ↔
      ∀ t ∈ s,
        HasDerivAt A (-((A t ^ 2 - B t ^ 2) / (B t * D t))) t ∧
        HasDerivAt B (-((B t ^ 2 - A t ^ 2) / (A t * D t))) t ∧
        HasDerivAt C 0 t ∧
        HasDerivAt D (((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t)) t := by
  rw [isMetricFlowOn_ricci_diagForm4_iff (frameA3 k a4 a5 a6) A B C D s hw]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hA, hB, hC, hD⟩ := hw t ht
  have hric := fun i j ↦ ricciOfForm_diagForm4_A3 k a4 a5 a6 hA hB hC hD i j
  constructor
  · rintro ⟨_, h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hric 0 0] at h0; convert h0 using 1; simp only [Fin.isValue]; ring
    · rw [hric 1 1] at h1; convert h1 using 1; simp only [Fin.isValue]; ring
    · rw [hric 2 2] at h2; simpa using h2
    · rw [hric 3 3] at h3; convert h3 using 1; simp only [Fin.isValue]; ring
  · rintro ⟨hA', hB', hC', hD'⟩
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_, ?_, ?_, ?_⟩
    · rw [hric 0 0]; convert hA' using 1; simp only [Fin.isValue]; ring
    · rw [hric 1 1]; convert hB' using 1; simp only [Fin.isValue]; ring
    · rw [hric 2 2]; simpa using hC'
    · rw [hric 3 3]; convert hD' using 1; simp only [Fin.isValue]; ring

/-- Conserved product `A(t) * B(t) = lam1 * lam2` and constant `C(t) = lam3` along any **A3**
Ricci flow solution on `Ioi (-δ)` (`δ > 0`). -/
theorem a3_conserved_prod_and_C {A B C D : ℝ → ℝ} {δ lam1 lam2 lam3 : ℝ} (hδ : 0 < δ)
    (hw : ∀ t ∈ Set.Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (hA0 : A 0 = lam1) (hB0 : B 0 = lam2) (hC0 : C 0 = lam3)
    (hA' : ∀ t ∈ Set.Ioi (-δ), HasDerivAt A (-((A t ^ 2 - B t ^ 2) / (B t * D t))) t)
    (hB' : ∀ t ∈ Set.Ioi (-δ), HasDerivAt B (-((B t ^ 2 - A t ^ 2) / (A t * D t))) t)
    (hC' : ∀ t ∈ Set.Ioi (-δ), HasDerivAt C 0 t) :
    (∀ t ∈ Set.Ioi (-δ), A t * B t = lam1 * lam2) ∧
      (∀ t ∈ Set.Ioi (-δ), C t = lam3) := by
  have h0 : (0 : ℝ) ∈ Set.Ioi (-δ) := neg_lt_zero.mpr hδ
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hprod : ∀ x ∈ Set.Ioi (-δ), HasDerivAt (fun τ ↦ A τ * B τ) 0 x := fun x hx ↦ by
      have hd := (hA' x hx).mul (hB' x hx)
      have hA_ne := (hw x hx).1.ne'; have hB_ne := (hw x hx).2.1.ne'
      have hD_ne := (hw x hx).2.2.2.ne'
      convert hd using 1; field_simp [hA_ne, hB_ne, hD_ne]; ring
    simpa [hA0, hB0] using eq_of_hasDerivAt_zero_Ioi hprod h0 ht
  · simpa [hC0] using eq_of_hasDerivAt_zero_Ioi hC' h0 ht

/-- Closed-form `D(A)` trajectory for class **A3** when `lam1 ≠ lam2` (`m = √(lam1 * lam2)`):
`Φ(u) = lam4 * ((lam1^2 + m^2)/lam1) * (|lam1^2 - m^2|/(lam1^2 + m^2))^(3 k^2) *
  (u / (u^2 + m^2)) * ((u^2 + m^2) / |u^2 - m^2|)^(3 k^2)`. -/
def dA3OfA (k lam1 lam2 lam4 u : ℝ) : ℝ :=
  let m := Real.sqrt (lam1 * lam2)
  lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) *
    ((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2)) *
    (u / (u ^ 2 + m ^ 2)) *
    (((u ^ 2 + m ^ 2) / |u ^ 2 - m ^ 2|) ^ (3 * k ^ 2))

/-- Finite asymptotic limit `D_∞ = lam4 * (lam1 + lam2) / (2 * √(lam1 * lam2))` of `D(t)`
for class **A3** when `k = 0`. -/
def asympDA3 (lam1 lam2 lam4 : ℝ) : ℝ :=
  lam4 * (lam1 + lam2) / (2 * Real.sqrt (lam1 * lam2))

theorem asympDA3_pos {lam1 lam2 lam4 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4) :
    0 < asympDA3 lam1 lam2 lam4 := by
  dsimp [asympDA3]; positivity

private theorem dA3OfA_self {k lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (hne : lam1 ≠ lam2) :
    dA3OfA k lam1 lam2 lam4 lam1 = lam4 := by
  dsimp [dA3OfA]; set m := Real.sqrt (lam1 * lam2)
  have hm2 : m ^ 2 = lam1 * lam2 := Real.sq_sqrt (mul_pos h1 h2).le
  have habs : 0 < |lam1 ^ 2 - m ^ 2| :=
    abs_pos.mpr (by rw [hm2]; intro h0; exact hne (by nlinarith))
  have hsum : 0 < lam1 ^ 2 + m ^ 2 := by positivity
  have hinv : ((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2)) *
      (((lam1 ^ 2 + m ^ 2) / |lam1 ^ 2 - m ^ 2|) ^ (3 * k ^ 2)) = 1 := by
    rw [← Real.mul_rpow (div_nonneg habs.le hsum.le) (div_nonneg hsum.le habs.le),
      show |lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2) * ((lam1 ^ 2 + m ^ 2) / |lam1 ^ 2 - m ^ 2|) = 1
        by field_simp [habs.ne', hsum.ne'], Real.one_rpow]
  rw [show lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) *
      ((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2)) *
      (lam1 / (lam1 ^ 2 + m ^ 2)) *
      (((lam1 ^ 2 + m ^ 2) / |lam1 ^ 2 - m ^ 2|) ^ (3 * k ^ 2)) =
      lam4 * (((lam1 ^ 2 + m ^ 2) / lam1) * (lam1 / (lam1 ^ 2 + m ^ 2))) *
      (((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2)) *
        (((lam1 ^ 2 + m ^ 2) / |lam1 ^ 2 - m ^ 2|) ^ (3 * k ^ 2))) by ring,
    div_mul_div_cancel₀ h1.ne', div_self hsum.ne', hinv, mul_one, mul_one]

private theorem dA3OfA_pos {k lam1 lam2 lam4 u : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4) (hne : lam1 ≠ lam2)
    (hu : 0 < u) (hum : u ≠ Real.sqrt (lam1 * lam2)) :
    0 < dA3OfA k lam1 lam2 lam4 u := by
  dsimp [dA3OfA]; set m := Real.sqrt (lam1 * lam2)
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hm2 : m ^ 2 = lam1 * lam2 := Real.sq_sqrt (mul_pos h1 h2).le
  have h1_ne : lam1 ^ 2 - m ^ 2 ≠ 0 := by rw [hm2]; intro h0; exact hne (by nlinarith)
  have hu_ne : u ^ 2 - m ^ 2 ≠ 0 := fun h0 ↦ hum (by nlinarith)
  have h1_pos := Real.rpow_pos_of_pos (div_pos (abs_pos.mpr h1_ne) (by positivity)) (3 * k ^ 2)
  have hu_pos := Real.rpow_pos_of_pos (div_pos (by positivity) (abs_pos.mpr hu_ne)) (3 * k ^ 2)
  positivity

private theorem dA3OfA_k_zero_tendsto {lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    Tendsto (dA3OfA 0 lam1 lam2 lam4) (𝓝 (Real.sqrt (lam1 * lam2)))
      (𝓝 (asympDA3 lam1 lam2 lam4)) := by
  set m := Real.sqrt (lam1 * lam2)
  have hm : 0 < m := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hm2 : m ^ 2 = lam1 * lam2 := Real.sq_sqrt (mul_pos h1 h2).le
  rw [show dA3OfA 0 lam1 lam2 lam4 =
      fun u ↦ lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) * (u / (u ^ 2 + m ^ 2)) by
    funext u; simp [dA3OfA, m]]
  have hcont : ContinuousAt
      (fun u ↦ lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) * (u / (u ^ 2 + m ^ 2))) m := by
    fun_prop (disch := positivity)
  have hval : lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) * (m / (m ^ 2 + m ^ 2)) =
      asympDA3 lam1 lam2 lam4 := by
    change lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) * (m / (m ^ 2 + m ^ 2)) =
      lam4 * (lam1 + lam2) / (2 * m)
    field_simp [hm.ne', h1.ne', show m ^ 2 + m ^ 2 ≠ 0 by positivity]
    rw [hm2]; ring
  exact hval ▸ hcont.tendsto

private theorem hasDerivAt_dA3OfA {k lam1 lam2 lam4 u : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (hu : 0 < u) (hum : u ≠ Real.sqrt (lam1 * lam2)) :
    let m := Real.sqrt (lam1 * lam2)
    HasDerivAt (dA3OfA k lam1 lam2 lam4)
      (-dA3OfA k lam1 lam2 lam4 u *
        (((u ^ 2 - m ^ 2) ^ 2 + 12 * k ^ 2 * m ^ 2 * u ^ 2) /
          (u * (u ^ 2 - m ^ 2) * (u ^ 2 + m ^ 2)))) u := by
  dsimp only; set m := Real.sqrt (lam1 * lam2)
  have hm : 0 < m := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have husq_ne : u ^ 2 + m ^ 2 ≠ 0 := by positivity
  have hdiff_ne : u ^ 2 - m ^ 2 ≠ 0 := fun h0 ↦ hum (by nlinarith)
  let C₀ : ℝ := lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) *
    ((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2))
  let g₁ : ℝ → ℝ := fun x ↦ x / (x ^ 2 + m ^ 2)
  let g₂ : ℝ → ℝ := fun x ↦ (x ^ 2 + m ^ 2) / |x ^ 2 - m ^ 2|
  have hg₁ : HasDerivAt g₁ ((m ^ 2 - u ^ 2) / (u ^ 2 + m ^ 2) ^ 2) u := by
    convert (hasDerivAt_id' u).div (((hasDerivAt_id' u).fun_pow 2).add_const (m ^ 2)) husq_ne
      using 1
    field_simp [husq_ne]; ring
  have hg₂ : HasDerivAt g₂ (-4 * m ^ 2 * u / ((u ^ 2 - m ^ 2) * |u ^ 2 - m ^ 2|)) u := by
    rcases lt_or_gt_of_ne hum with hlt | hgt
    · have hneg : u ^ 2 - m ^ 2 < 0 := by nlinarith
      have hpos_sub : m ^ 2 - u ^ 2 ≠ 0 := by linarith
      have hev : g₂ =ᶠ[𝓝 u] fun x ↦ (x ^ 2 + m ^ 2) / (m ^ 2 - x ^ 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hu, hlt⟩] with x hx
        dsimp [g₂]; rw [abs_of_neg (by nlinarith [hx.1, hx.2])]; ring
      have hd := (((hasDerivAt_id' u).fun_pow 2).add_const (m ^ 2)).div
        ((hasDerivAt_const u (m ^ 2)).fun_sub ((hasDerivAt_id' u).fun_pow 2)) hpos_sub
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hneg]; field_simp [hdiff_ne, hpos_sub]; ring
    · have hpos : 0 < u ^ 2 - m ^ 2 := by nlinarith [hm]
      have hev : g₂ =ᶠ[𝓝 u] fun x ↦ (x ^ 2 + m ^ 2) / (x ^ 2 - m ^ 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
        have hmx : m < x := hx
        dsimp [g₂]; rw [abs_of_pos (by nlinarith [hm, hmx])]
      have hd := (((hasDerivAt_id' u).fun_pow 2).add_const (m ^ 2)).div
        (((hasDerivAt_id' u).fun_pow 2).sub_const (m ^ 2)) hdiff_ne
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hpos]; field_simp [hdiff_ne]; ring
  have hg₂_pos : 0 < g₂ u := div_pos (by positivity) (abs_pos.mpr hdiff_ne)
  have hprod := (hg₁.mul (hg₂.rpow_const (p := 3 * k ^ 2) (Or.inl hg₂_pos.ne'))).const_mul C₀
  have hfun_eq : dA3OfA k lam1 lam2 lam4 = fun x ↦ C₀ * (g₁ x * g₂ x ^ (3 * k ^ 2)) := by
    funext x; dsimp [dA3OfA, C₀, g₁, g₂, m]; ring
  rw [hfun_eq]; dsimp only
  refine hprod.congr_deriv ?_
  rw [Real.rpow_sub_one hg₂_pos.ne' (3 * k ^ 2)]
  set p := g₂ u ^ (3 * k ^ 2); dsimp [g₁, g₂]
  have habs_ne : |u ^ 2 - m ^ 2| ≠ 0 := (abs_pos.mpr hdiff_ne).ne'
  field_simp [hu.ne', husq_ne, hdiff_ne, habs_ne]; ring

private theorem contDiffOn_dA3OfA_Ioi {k lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    ContDiffOn ℝ ∞ (dA3OfA k lam1 lam2 lam4) (Set.Ioi (Real.sqrt (lam1 * lam2))) := by
  set m := Real.sqrt (lam1 * lam2)
  have hm : 0 < m := Real.sqrt_pos.mpr (mul_pos h1 h2)
  let C₀ : ℝ := lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) *
    ((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2))
  have hsm : ContDiffOn ℝ ∞ (fun x ↦ C₀ * (x / (x ^ 2 + m ^ 2) *
      ((x ^ 2 + m ^ 2) / (x ^ 2 - m ^ 2)) ^ (3 * k ^ 2))) (Set.Ioi m) :=
    contDiffOn_const.mul ((contDiffOn_id.div
      ((contDiffOn_id.pow 2).add (contDiffOn_const (c := m ^ 2)))
      fun x _ ↦ by positivity).mul
      ((((contDiffOn_id.pow 2).add (contDiffOn_const (c := m ^ 2))).div
        ((contDiffOn_id.pow 2).sub (contDiffOn_const (c := m ^ 2))) fun x hx ↦
          ne_of_gt (show 0 < x ^ 2 - m ^ 2 by have hmx : m < x := hx; nlinarith [hm, hmx])).rpow
        contDiffOn_const fun x hx ↦
          (div_pos (by positivity)
            (show 0 < x ^ 2 - m ^ 2 by have hmx : m < x := hx; nlinarith [hm, hmx])).ne'))
  refine hsm.congr fun x hx ↦ ?_
  have hmx : m < x := hx; have hpos : 0 < x ^ 2 - Real.sqrt (lam1 * lam2) ^ 2 := by
    change 0 < x ^ 2 - m ^ 2; nlinarith [hm, hmx]
  dsimp [dA3OfA, C₀, m]; rw [abs_of_pos hpos]; ring

private theorem contDiffOn_dA3OfA_Ioo {k lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    ContDiffOn ℝ ∞ (dA3OfA k lam1 lam2 lam4) (Set.Ioo 0 (Real.sqrt (lam1 * lam2))) := by
  set m := Real.sqrt (lam1 * lam2)
  let C₀ : ℝ := lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) *
    ((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2))
  have hsm : ContDiffOn ℝ ∞ (fun x ↦ C₀ * (x / (x ^ 2 + m ^ 2) *
      ((x ^ 2 + m ^ 2) / (m ^ 2 - x ^ 2)) ^ (3 * k ^ 2))) (Set.Ioo 0 m) :=
    contDiffOn_const.mul ((contDiffOn_id.div
      ((contDiffOn_id.pow 2).add (contDiffOn_const (c := m ^ 2)))
      fun x _ ↦ by positivity).mul
      ((((contDiffOn_id.pow 2).add (contDiffOn_const (c := m ^ 2))).div
        ((contDiffOn_const (c := m ^ 2)).sub (contDiffOn_id.pow 2)) fun x hx ↦
          ne_of_gt (show 0 < m ^ 2 - x ^ 2 by nlinarith [hx.1, hx.2])).rpow
        contDiffOn_const fun x hx ↦
          (div_pos (by positivity) (show 0 < m ^ 2 - x ^ 2 by nlinarith [hx.1, hx.2])).ne'))
  refine hsm.congr fun x hx ↦ ?_
  have hneg : x ^ 2 - Real.sqrt (lam1 * lam2) ^ 2 < 0 := by
    change x ^ 2 - m ^ 2 < 0; nlinarith [hx.1, hx.2]
  dsimp [dA3OfA, C₀, m]; rw [abs_of_neg hneg, neg_sub]; ring

private def rateA3_lt (k lam1 lam2 lam4 s : ℝ) : ℝ :=
  let m := Real.sqrt (lam1 * lam2)
  (m ^ 4 - s ^ 4) / (m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s)

private def rateA3_gt (k lam1 lam2 lam4 s : ℝ) : ℝ :=
  let m := Real.sqrt (lam1 * lam2)
  (s ^ 4 - m ^ 4) / (m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s)

private theorem rateA3_lt_smooth {k lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4) (hne : lam1 ≠ lam2) :
    ContDiffOn ℝ ∞ (rateA3_lt k lam1 lam2 lam4) (Set.Ioo 0 (Real.sqrt (lam1 * lam2))) := by
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  refine ((contDiffOn_const.sub (contDiffOn_id.pow 4)).div
    ((contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_dA3OfA_Ioo h1 h2)) fun s hs ↦ ?_)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm.ne') hs.1.ne')
    (dA3OfA_pos (k := k) h1 h2 h4 hne hs.1 hs.2.ne).ne'

private theorem rateA3_lt_pos {k lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4) (hne : lam1 ≠ lam2)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.sqrt (lam1 * lam2))) :
    0 < rateA3_lt k lam1 lam2 lam4 s := by
  set m := Real.sqrt (lam1 * lam2)
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hs0 : 0 < s := hs.1
  have hnum : 0 < m ^ 4 - s ^ 4 := sub_pos.mpr (pow_lt_pow_left₀ hs.2 hs.1.le (by norm_num))
  have hd_pos := dA3OfA_pos (k := k) h1 h2 h4 hne hs.1 hs.2.ne
  change 0 < (m ^ 4 - s ^ 4) / (m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s)
  positivity

private theorem rateA3_gt_smooth {k lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4) (hne : lam1 ≠ lam2) :
    ContDiffOn ℝ ∞ (rateA3_gt k lam1 lam2 lam4) (Set.Ioi (Real.sqrt (lam1 * lam2))) := by
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  refine (((contDiffOn_id.pow 4).sub contDiffOn_const).div
    ((contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_dA3OfA_Ioi h1 h2)) fun s hs ↦ ?_)
  have hs_pos := lt_trans hm hs
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm.ne') hs_pos.ne')
    (dA3OfA_pos (k := k) h1 h2 h4 hne hs_pos hs.ne').ne'

private theorem rateA3_gt_pos {k lam1 lam2 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4) (hne : lam1 ≠ lam2)
    {s : ℝ} (hs : s ∈ Set.Ioi (Real.sqrt (lam1 * lam2))) :
    0 < rateA3_gt k lam1 lam2 lam4 s := by
  set m := Real.sqrt (lam1 * lam2)
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hs_pos := lt_trans hm hs
  have hnum : 0 < s ^ 4 - m ^ 4 :=
    sub_pos.mpr (pow_lt_pow_left₀ (Set.mem_Ioi.mp hs) hm.le (by norm_num))
  have hd_pos := dA3OfA_pos (k := k) h1 h2 h4 hne hs_pos hs.ne'
  change 0 < (s ^ 4 - m ^ 4) / (m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s)
  positivity

private theorem hasDerivAt_integral_inv_rate_A3 {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {u₀ : ℝ} (hu₀ : u₀ ∈ I) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f I) (hf_pos : ∀ u ∈ I, 0 < f u) {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (fun x ↦ ∫ s in u₀..x, (f s)⁻¹) (f u)⁻¹ u := by
  have hg_cont : ContinuousOn (fun s ↦ (f s)⁻¹) I :=
    (hf_smooth.inv fun s hs ↦ (hf_pos s hs).ne').continuousOn
  have hint : IntervalIntegrable (fun s ↦ (f s)⁻¹) MeasureTheory.volume u₀ u :=
    (hg_cont.mono (hI_conv.ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable
  exact (intervalIntegral.integral_hasStrictDerivAt_right hint
    ⟨I, hI_open.mem_nhds hu, hg_cont.aestronglyMeasurable hI_open.measurableSet⟩
    (hg_cont.continuousAt (hI_open.mem_nhds hu))).hasDerivAt

private theorem integral_inv_rate_strictMonoOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {u₀ : ℝ} (hu₀ : u₀ ∈ I) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f I) (hf_pos : ∀ u ∈ I, 0 < f u) :
    StrictMonoOn (fun x ↦ ∫ s in u₀..x, (f s)⁻¹) I :=
  strictMonoOn_of_deriv_pos hI_conv (fun u hu ↦ (hasDerivAt_integral_inv_rate_A3 hI_open hI_conv
      hu₀ hf_smooth hf_pos hu).continuousAt.continuousWithinAt) fun u hu ↦ by
    have hu' : u ∈ I := interior_subset hu
    rw [(hasDerivAt_integral_inv_rate_A3 hI_open hI_conv hu₀ hf_smooth hf_pos hu').deriv]
    exact inv_pos.mpr (hf_pos u hu')

private theorem a3_asymp_D_k_ne {k δ : ℝ} (hδ : 0 < δ) {A B D : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hAlim : Tendsto A atTop (𝓝 m)) (hBlim : Tendsto B atTop (𝓝 m))
    (hD' : ∀ t ∈ Set.Ioi (-δ),
      HasDerivAt D (((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t)) t)
    (hk : k ≠ 0) :
    Tendsto (fun t ↦ D t / t) atTop (𝓝 (12 * k ^ 2)) ∧ Tendsto D atTop atTop := by
  have hD_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt D (deriv D t) t := fun t ht ↦ by
    have ht' : t ∈ Set.Ioi (-δ) := lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht
    simpa [(hD' t ht').deriv] using hD' t ht'
  have hD'_lim : Tendsto (deriv D) atTop (𝓝 (12 * k ^ 2)) := by
    have hrate : Tendsto (fun t ↦ ((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t))
        atTop (𝓝 (((m - m) ^ 2 + 12 * k ^ 2 * m * m) / (m * m))) :=
      (((hAlim.sub hBlim).pow 2).add ((tendsto_const_nhds.mul hAlim).mul hBlim)).div
        (hAlim.mul hBlim) (mul_ne_zero hm.ne' hm.ne')
    have hval : ((m - m) ^ 2 + 12 * k ^ 2 * m * m) / (m * m) = 12 * k ^ 2 := by
      field_simp [hm.ne']; ring
    rw [hval] at hrate
    refine hrate.congr' ?_
    filter_upwards [eventually_gt_atTop (-δ)] with t ht
    exact (hD' t ht).deriv.symm
  have hdiv_lim := tendsto_div_of_deriv_tendsto hD_deriv hD'_lim
  have hD_top : Tendsto D atTop atTop := by
    have hmul : Tendsto (fun t : ℝ ↦ (D t / t) * t) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (by positivity) hdiv_lim tendsto_id
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_mul_cancel₀ _ ht.ne'
  exact ⟨hdiv_lim, hD_top⟩

private theorem a3_weights_of_A_branch {k lam1 lam2 lam3 lam4 δ : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hne : lam1 ≠ lam2) (hδ : 0 < δ) {A : ℝ → ℝ}
    (hA_pos : ∀ t ∈ Set.Ioi (-δ), 0 < A t)
    (hA_ne : ∀ t ∈ Set.Ioi (-δ), A t ≠ Real.sqrt (lam1 * lam2))
    (hA0 : A 0 = lam1) (hAsmooth : ContDiffOn ℝ ∞ A (Set.Ioi (-δ)))
    (hDsmooth : ContDiffOn ℝ ∞ (fun t ↦ dA3OfA k lam1 lam2 lam4 (A t)) (Set.Ioi (-δ)))
    (hAderiv : ∀ t ∈ Set.Ioi (-δ), HasDerivAt A
      (-((A t ^ 2 - (lam1 * lam2 / A t) ^ 2) /
        ((lam1 * lam2 / A t) * dA3OfA k lam1 lam2 lam4 (A t)))) t)
    (hAtend : Tendsto A atTop (𝓝 (Real.sqrt (lam1 * lam2)))) :
    ∃ (δ' : ℝ) (w : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)),
      0 < δ' ∧
      (∀ t ∈ Set.Ioi (-δ'), 0 < w.1 t ∧ 0 < w.2.1 t ∧ 0 < w.2.2.1 t ∧ 0 < w.2.2.2 t) ∧
      ContDiffOn ℝ ∞ w.1 (Set.Ioi (-δ')) ∧ ContDiffOn ℝ ∞ w.2.1 (Set.Ioi (-δ')) ∧
      ContDiffOn ℝ ∞ w.2.2.1 (Set.Ioi (-δ')) ∧ ContDiffOn ℝ ∞ w.2.2.2 (Set.Ioi (-δ')) ∧
      (w.1 0 = lam1 ∧ w.2.1 0 = lam2 ∧ w.2.2.1 0 = lam3 ∧ w.2.2.2 0 = lam4) ∧
      (∀ t ∈ Set.Ioi (-δ'), w.1 t * w.2.1 t = lam1 * lam2) ∧
      (∀ t ∈ Set.Ioi (-δ'), w.2.2.1 t = lam3) ∧
      (∀ t ∈ Set.Ioi (-δ'),
        HasDerivAt w.1 (-((w.1 t ^ 2 - w.2.1 t ^ 2) / (w.2.1 t * w.2.2.2 t))) t ∧
        HasDerivAt w.2.1 (-((w.2.1 t ^ 2 - w.1 t ^ 2) / (w.1 t * w.2.2.2 t))) t ∧
        HasDerivAt w.2.2.1 0 t ∧
        HasDerivAt w.2.2.2
          (((w.1 t - w.2.1 t) ^ 2 + 12 * k ^ 2 * w.1 t * w.2.1 t) / (w.1 t * w.2.1 t)) t) ∧
      Tendsto w.1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
      Tendsto w.2.1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
      (k ≠ 0 → Tendsto (fun t ↦ w.2.2.2 t / t) atTop (𝓝 (12 * k ^ 2)) ∧
        Tendsto w.2.2.2 atTop atTop) ∧
      (k = 0 → Tendsto w.2.2.2 atTop (𝓝 (asympDA3 lam1 lam2 lam4))) := by
  set m := Real.sqrt (lam1 * lam2); have hm : 0 < m := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hm2 : m ^ 2 = lam1 * lam2 := Real.sq_sqrt (mul_pos h1 h2).le
  let B : ℝ → ℝ := fun t ↦ (lam1 * lam2) / A t
  let C : ℝ → ℝ := fun _ ↦ lam3
  let D : ℝ → ℝ := fun t ↦ dA3OfA k lam1 lam2 lam4 (A t)
  have hw : ∀ t ∈ Set.Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t := fun t ht ↦
    ⟨hA_pos t ht, div_pos (mul_pos h1 h2) (hA_pos t ht), h3,
      dA3OfA_pos h1 h2 h4 hne (hA_pos t ht) (hA_ne t ht)⟩
  have hBsmooth : ContDiffOn ℝ ∞ B (Set.Ioi (-δ)) :=
    contDiffOn_const.div hAsmooth (fun t ht ↦ (hw t ht).1.ne')
  have hode : ∀ t ∈ Set.Ioi (-δ),
      HasDerivAt A (-((A t ^ 2 - B t ^ 2) / (B t * D t))) t ∧
      HasDerivAt B (-((B t ^ 2 - A t ^ 2) / (A t * D t))) t ∧
      HasDerivAt C 0 t ∧
      HasDerivAt D (((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t)) t := fun t ht ↦ by
    have hA_ne_t := (hw t ht).1.ne'; have hB_ne_t := (hw t ht).2.1.ne'
    have hD_ne_t := (hw t ht).2.2.2.ne'
    have hB_ode : HasDerivAt B (-((B t ^ 2 - A t ^ 2) / (A t * D t))) t := by
      have hd := (hasDerivAt_const t (lam1 * lam2)).div (hAderiv t ht) hA_ne_t
      convert hd using 1; dsimp [B, D]; field_simp [hA_ne_t, hB_ne_t, hD_ne_t]; ring
    have hD_ode : HasDerivAt D (((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t)) t := by
      have hd := (hasDerivAt_dA3OfA (k := k) (lam4 := lam4) h1 h2
        (hw t ht).1 (hA_ne t ht)).comp t (hAderiv t ht)
      refine hd.congr_deriv ?_
      have hdiff_ne' : A t ^ 2 - lam1 * lam2 ≠ 0 := by
        rw [← hm2]; exact fun h0 ↦ hA_ne t ht (by nlinarith [(hw t ht).1, hm])
      have hsum_ne' : A t ^ 2 + lam1 * lam2 ≠ 0 := by positivity
      dsimp [B, D]; rw [hm2]
      set d := dA3OfA k lam1 lam2 lam4 (A t); have hd_ne : d ≠ 0 := hD_ne_t
      field_simp [hA_ne_t, hm.ne', hd_ne, hdiff_ne', hsum_ne']; ring
    exact ⟨hAderiv t ht, hB_ode, hasDerivAt_const t lam3, hD_ode⟩
  have hBtend : Tendsto B atTop (𝓝 m) := by
    have h1_lim := (tendsto_const_nhds (x := lam1 * lam2)).div hAtend hm.ne'
    have hval : (lam1 * lam2) / m = m := (div_eq_iff hm.ne').mpr (by rw [← sq, hm2])
    rwa [hval] at h1_lim
  refine ⟨δ, (A, B, C, D), hδ, hw, hAsmooth, hBsmooth, contDiffOn_const, hDsmooth,
    ⟨hA0, by dsimp [B]; rw [hA0]; field_simp [h1.ne'], rfl,
      by dsimp [D]; rw [hA0]; exact dA3OfA_self h1 h2 hne⟩,
    fun t ht ↦ by dsimp [B]; exact mul_div_cancel₀ _ (hw t ht).1.ne', fun _ _ ↦ rfl,
    hode, hAtend, hBtend,
    fun hk ↦ a3_asymp_D_k_ne hδ hm hAtend hBtend (fun t ht ↦ (hode t ht).2.2.2) hk,
    fun hk0 ↦ by subst hk0; exact (dA3OfA_k_zero_tendsto h1 h2).comp hAtend⟩

private theorem integral_sub_inv_left {a u m : ℝ} (hau : a ≤ u) (hum : u < m) :
    ∫ s in a..u, (m - s)⁻¹ = Real.log (m - a) - Real.log (m - u) := by
  have hanti : ∫ s in a..u, (m - s)⁻¹ = (-Real.log (m - u)) - (-Real.log (m - a)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -Real.log (m - s))
      (fun s hs ↦ by
        rw [Set.uIcc_of_le hau] at hs; have hms : 0 < m - s := by linarith [hs.2, hum]
        exact ((((hasDerivAt_const s m).fun_sub (hasDerivAt_id' s)).log
          hms.ne').fun_neg).congr_deriv (by ring))
      (ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [Set.uIcc_of_le hau] at hs; have hms : 0 < m - s := by linarith [hs.2, hum]
        exact ((continuousAt_const.sub continuousAt_id).inv₀ hms.ne').continuousWithinAt)
  rw [hanti]; ring

private theorem integral_sub_inv_right {u b m : ℝ} (hmu : m < u) (hub : u ≤ b) :
    ∫ s in u..b, (s - m)⁻¹ = Real.log (b - m) - Real.log (u - m) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log (s - m))
    (fun s hs ↦ ?_) (ContinuousOn.intervalIntegrable fun s hs ↦ ?_)
  · rw [Set.uIcc_of_le hub] at hs; have hsm : 0 < s - m := by linarith [hs.1, hmu]
    exact (((hasDerivAt_id' s).sub_const m).log hsm.ne').congr_deriv (by ring)
  · rw [Set.uIcc_of_le hub] at hs; have hsm : 0 < s - m := by linarith [hs.1, hmu]
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hsm.ne').continuousWithinAt

private theorem tendsto_integral_inv_blowup_left {a m c : ℝ} (ham : a < m) (hc : 0 < c)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn (fun s ↦ (f s)⁻¹) (Set.Ico a m))
    (hle : ∀ s ∈ Set.Ico a m, c * (m - s)⁻¹ ≤ (f s)⁻¹) :
    Tendsto (fun u ↦ ∫ s in a..u, (f s)⁻¹) (𝓝[<] m) atTop := by
  have hsub0 : Tendsto (fun u ↦ m - u) (𝓝[<] m) (𝓝 0) :=
    (sub_self m) ▸ ((tendsto_const_nhds (x := m)).sub tendsto_id).mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun u ↦ m - u) (𝓝[<] m) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hsub0, eventually_nhdsWithin_of_forall fun _ hu ↦ sub_pos.mpr hu⟩
  have hlim : Tendsto (fun u ↦ c * (Real.log (m - a) - Real.log (m - u))) (𝓝[<] m) atTop := by
    simpa only [Function.comp_apply, sub_eq_add_neg, add_comm] using
      ((Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)).atTop_add
        (tendsto_const_nhds (x := Real.log (m - a)))).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT ham] with u hu
  rw [← integral_sub_inv_left hu.1.le hu.2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hu.1.le
    (ContinuousOn.intervalIntegrable fun s hs ↦ by
      rw [Set.uIcc_of_le hu.1.le] at hs; have hms : 0 < m - s := by linarith [hs.2, hu.2]
      exact (continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).inv₀ hms.ne')).continuousWithinAt)
    (hf_cont.mono ((convex_Ico a m).ordConnected.uIcc_subset
      ⟨le_rfl, ham⟩ ⟨hu.1.le, hu.2⟩)).intervalIntegrable
    fun s hs ↦ hle s ⟨hs.1, lt_of_le_of_lt hs.2 hu.2⟩

private theorem tendsto_integral_inv_blowup_right {m b c : ℝ} (hmb : m < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn (fun s ↦ (f s)⁻¹) (Set.Ioc m b))
    (hle : ∀ s ∈ Set.Ioc m b, c * (s - m)⁻¹ ≤ (f s)⁻¹) :
    Tendsto (fun u ↦ ∫ s in u..b, (f s)⁻¹) (𝓝[>] m) atTop := by
  have hsub0 : Tendsto (fun u ↦ u - m) (𝓝[>] m) (𝓝 0) :=
    (sub_self m) ▸ (tendsto_id.sub (tendsto_const_nhds (x := m))).mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun u ↦ u - m) (𝓝[>] m) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hsub0, eventually_nhdsWithin_of_forall fun _ hu ↦ sub_pos.mpr hu⟩
  have hlim : Tendsto (fun u ↦ c * (Real.log (b - m) - Real.log (u - m))) (𝓝[>] m) atTop := by
    simpa only [Function.comp_apply, sub_eq_add_neg, add_comm] using
      ((Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)).atTop_add
        (tendsto_const_nhds (x := Real.log (b - m)))).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hmb] with u hu
  rw [← integral_sub_inv_right hu.1 hu.2.le, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hu.2.le
    (ContinuousOn.intervalIntegrable fun s hs ↦ by
      rw [Set.uIcc_of_le hu.2.le] at hs; have hsm : 0 < s - m := by linarith [hs.1, hu.1]
      exact (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).inv₀ hsm.ne')).continuousWithinAt)
    (hf_cont.mono ((convex_Ioc m b).ordConnected.uIcc_subset
      ⟨hu.1, hu.2.le⟩ ⟨hmb, le_rfl⟩)).intervalIntegrable
    fun s hs ↦ hle s ⟨lt_of_lt_of_le hu.1 hs.1, hs.2⟩

/-- Existence of positive `C^∞` **A3** Ricci flow weight curves `(A, B, C, D)` on `(-δ, ∞)` for
every `k : ℝ` and positive initial weights `(lam1, lam2, lam3, lam4)` (`main.tex:316–321`). -/
theorem exists_ricciFlowWeightsA3 (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∃ (δ : ℝ) (w : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)),
      0 < δ ∧
      (∀ t ∈ Set.Ioi (-δ), 0 < w.1 t ∧ 0 < w.2.1 t ∧ 0 < w.2.2.1 t ∧ 0 < w.2.2.2 t) ∧
      ContDiffOn ℝ ∞ w.1 (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ w.2.1 (Set.Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ w.2.2.1 (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ w.2.2.2 (Set.Ioi (-δ)) ∧
      (w.1 0 = lam1 ∧ w.2.1 0 = lam2 ∧ w.2.2.1 0 = lam3 ∧ w.2.2.2 0 = lam4) ∧
      (∀ t ∈ Set.Ioi (-δ), w.1 t * w.2.1 t = lam1 * lam2) ∧
      (∀ t ∈ Set.Ioi (-δ), w.2.2.1 t = lam3) ∧
      (∀ t ∈ Set.Ioi (-δ),
        HasDerivAt w.1 (-((w.1 t ^ 2 - w.2.1 t ^ 2) / (w.2.1 t * w.2.2.2 t))) t ∧
        HasDerivAt w.2.1 (-((w.2.1 t ^ 2 - w.1 t ^ 2) / (w.1 t * w.2.2.2 t))) t ∧
        HasDerivAt w.2.2.1 0 t ∧
        HasDerivAt w.2.2.2 (((w.1 t - w.2.1 t) ^ 2 + 12 * k ^ 2 * w.1 t * w.2.1 t) /
          (w.1 t * w.2.1 t)) t) ∧
      Tendsto w.1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
      Tendsto w.2.1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
      (k ≠ 0 → Tendsto (fun t ↦ w.2.2.2 t / t) atTop (𝓝 (12 * k ^ 2)) ∧
        Tendsto w.2.2.2 atTop atTop) ∧
      (k = 0 → Tendsto w.2.2.2 atTop (𝓝 (asympDA3 lam1 lam2 lam4))) := by
  set m := Real.sqrt (lam1 * lam2); have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hm2 : m ^ 2 = lam1 * lam2 := Real.sq_sqrt (mul_pos h1 h2).le
  have hm4_eq : m ^ 4 = (lam1 * lam2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hm2]
  let C₀ : ℝ := lam4 * ((lam1 ^ 2 + m ^ 2) / lam1) *
    ((|lam1 ^ 2 - m ^ 2| / (lam1 ^ 2 + m ^ 2)) ^ (3 * k ^ 2))
  have hC₀ : lam1 ≠ lam2 → 0 < C₀ := fun hne ↦ by
    have hne_sq : lam1 ^ 2 - m ^ 2 ≠ 0 := by rw [hm2]; intro h0; exact hne (by nlinarith)
    have hr := Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hne_sq) (by positivity)) (3 * k ^ 2)
    dsimp [C₀]; positivity
  rcases lt_trichotomy lam1 lam2 with hlt12 | rfl | hgt12
  · have h1_lt_m : lam1 < m := by nlinarith [hm, hm2]
    have hf_smooth := rateA3_lt_smooth (k := k) h1 h2 h4 hlt12.ne
    have hf_pos : ∀ s ∈ Set.Ioo 0 m, 0 < rateA3_lt k lam1 lam2 lam4 s :=
      fun _ hs ↦ rateA3_lt_pos h1 h2 h4 hlt12.ne hs
    have hC₀_lt := hC₀ hlt12.ne
    let d_min : ℝ := C₀ * (lam1 / (m ^ 2 + m ^ 2)) *
      (((lam1 ^ 2 + m ^ 2) / m ^ 2) ^ (3 * k ^ 2))
    have hd_min : 0 < d_min := by
      have hr := Real.rpow_pos_of_pos (div_pos (by positivity) (pow_pos hm 2)) (3 * k ^ 2)
      dsimp [d_min]; positivity
    let c₂ : ℝ := m ^ 2 * lam1 * d_min / ((m + m) * (m ^ 2 + m ^ 2))
    have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
    have hdiv := tendsto_integral_inv_blowup_left h1_lt_m hc₂
      ((hf_smooth.continuousOn.inv₀ (fun x hx ↦ (hf_pos x hx).ne')).mono
        (fun _ hs ↦ ⟨lt_of_lt_of_le h1 hs.1, hs.2⟩)) fun s ⟨hs1, hsm⟩ ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le h1 hs1
      have hms : 0 < m - s := sub_pos.mpr hsm
      have hms2 : 0 < m ^ 2 - s ^ 2 := by nlinarith [hs0, hsm]
      have hd_ge : d_min ≤ dA3OfA k lam1 lam2 lam4 s := by
        rw [show dA3OfA k lam1 lam2 lam4 s = C₀ * (s / (s ^ 2 + m ^ 2)) *
            (((s ^ 2 + m ^ 2) / (m ^ 2 - s ^ 2)) ^ (3 * k ^ 2)) by
          have hneg : s ^ 2 - Real.sqrt (lam1 * lam2) ^ 2 < 0 := by
            change s ^ 2 - m ^ 2 < 0; linarith [hms2]
          dsimp [dA3OfA, C₀, m]; rw [abs_of_neg hneg, neg_sub]]
        have hs1_le : lam1 / (m ^ 2 + m ^ 2) ≤ s / (s ^ 2 + m ^ 2) :=
          (div_le_div_of_nonneg_right hs1 (by positivity)).trans
            (div_le_div_of_nonneg_left hs0.le (by positivity) (by nlinarith [hs0, hsm]))
        have hr_le : (lam1 ^ 2 + m ^ 2) / m ^ 2 ≤ (s ^ 2 + m ^ 2) / (m ^ 2 - s ^ 2) :=
          (div_le_div_of_nonneg_right (by nlinarith [h1, hs1]) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) hms2 (by nlinarith [hs0]))
        dsimp [d_min]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hs1_le hC₀_lt.le)
          (Real.rpow_le_rpow (by positivity) hr_le (by positivity))
          (Real.rpow_nonneg (by positivity) _) (by positivity)
      have hden_le : (m + s) * (m ^ 2 + s ^ 2) ≤ (m + m) * (m ^ 2 + m ^ 2) :=
        mul_le_mul (by linarith) (by nlinarith [hs0, hsm]) (by positivity) (by positivity)
      rw [← div_eq_mul_inv, show (rateA3_lt k lam1 lam2 lam4 s)⁻¹ =
          m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s / (m ^ 4 - s ^ 4) by
            dsimp [rateA3_lt]; rw [inv_div],
        show m ^ 4 - s ^ 4 = (m - s) * ((m + s) * (m ^ 2 + s ^ 2)) by ring,
        div_le_div_iff₀ hms (mul_pos hms (by positivity))]
      have h1_ineq : m ^ 2 * lam1 * d_min ≤ m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 (sq_nonneg m)) hd_ge hd_min.le (by positivity)
      have h2_ineq : c₂ * ((m + s) * (m ^ 2 + s ^ 2)) ≤ m ^ 2 * lam1 * d_min := by
        dsimp [c₂]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hden_le (by positivity)
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (h2_ineq.trans h1_ineq) hms.le)
    obtain ⟨δ, hδ, A, hAmem, hA0, hAsmooth, hAderiv, _, hAtend, _⟩ :=
      exists_contDiffOn_ode_tendsto_lt_of_pos_rate h1 h1_lt_m hf_smooth hf_pos hdiv
    refine a3_weights_of_A_branch h1 h2 h3 h4 hlt12.ne hδ (fun t ht ↦ (hAmem t ht).1)
      (fun t ht ↦ (hAmem t ht).2.ne) hA0 hAsmooth
      ((contDiffOn_dA3OfA_Ioo h1 h2).comp hAsmooth (fun t ht ↦ hAmem t ht)) (fun t ht ↦ by
        refine (hAderiv t ht).congr_deriv ?_; have hAt := hAmem t ht
        have hd_ne := (dA3OfA_pos (k := k) h1 h2 h4 hlt12.ne hAt.1 hAt.2.ne).ne'
        dsimp [rateA3_lt]; rw [hm4_eq, hm2]; field_simp [hAt.1.ne', hm.ne', hd_ne]; ring) hAtend
  · let δ : ℝ := if k = 0 then 1 else lam4 / (12 * k ^ 2)
    have hδ : 0 < δ := by
      dsimp [δ]; split_ifs <;> first | exact zero_lt_one | exact div_pos h4 (by positivity)
    let A : ℝ → ℝ := fun _ ↦ lam1; let B : ℝ → ℝ := fun _ ↦ lam1
    let C : ℝ → ℝ := fun _ ↦ lam3; let D : ℝ → ℝ := fun t ↦ lam4 + 12 * k ^ 2 * t
    have hw : ∀ t ∈ Set.Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t := fun t ht ↦ by
      refine ⟨h1, h1, h3, ?_⟩
      dsimp [D, δ] at ht ⊢; split_ifs at ht with hk
      · subst hk; simp [h4]
      · linarith [(lt_div_iff₀ (by positivity : 0 < 12 * k ^ 2)).mp (neg_lt.mp ht)]
    have hode : ∀ t ∈ Set.Ioi (-δ),
        HasDerivAt A (-((A t ^ 2 - B t ^ 2) / (B t * D t))) t ∧
        HasDerivAt B (-((B t ^ 2 - A t ^ 2) / (A t * D t))) t ∧
        HasDerivAt C 0 t ∧
        HasDerivAt D (((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t)) t := fun t _ ↦ by
      refine ⟨by simpa [A, B] using hasDerivAt_const t lam1,
        by simpa [A, B] using hasDerivAt_const t lam1, hasDerivAt_const t lam3, ?_⟩
      convert ((hasDerivAt_id' t).const_mul (12 * k ^ 2)).const_add lam4 using 1
      dsimp [A, B]; field_simp [h1.ne']; ring
    have hm_eq : Real.sqrt (lam1 * lam1) = lam1 := by rw [← sq, Real.sqrt_sq h1.le]
    have hAB_tend : Tendsto (fun _ : ℝ ↦ lam1) atTop (𝓝 m) := by
      dsimp [m]; rw [hm_eq]; exact tendsto_const_nhds
    refine ⟨δ, (A, B, C, D), hδ, hw, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const.add (contDiffOn_const.mul contDiff_id.contDiffOn),
      ⟨rfl, rfl, rfl, by simp [D]⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hode, hAB_tend, hAB_tend,
      fun hk ↦ a3_asymp_D_k_ne hδ hm hAB_tend hAB_tend (fun t ht ↦ (hode t ht).2.2.2) hk,
      fun hk0 ↦ by
        subst hk0; have hasymp_eq : asympDA3 lam1 lam1 lam4 = lam4 := by
          dsimp [asympDA3]; rw [← sq, Real.sqrt_sq h1.le]; field_simp [h1.ne']; ring
        rw [show D = fun _ ↦ lam4 by funext t; simp [D], hasymp_eq]; exact tendsto_const_nhds⟩
  · have hm_lt_1 : m < lam1 := by nlinarith [hm, hm2]
    have hlm2 : 0 < lam1 ^ 2 - m ^ 2 := by nlinarith [hm, hm_lt_1]
    have hf_smooth := rateA3_gt_smooth (k := k) h1 h2 h4 hgt12.ne'
    have hf_pos : ∀ s ∈ Set.Ioi m, 0 < rateA3_gt k lam1 lam2 lam4 s :=
      fun _ hs ↦ rateA3_gt_pos h1 h2 h4 hgt12.ne' hs
    have hC₀_gt := hC₀ hgt12.ne'
    let d_min : ℝ := C₀ * (m / (lam1 ^ 2 + m ^ 2)) *
      (((2 * m ^ 2) / (lam1 ^ 2 - m ^ 2)) ^ (3 * k ^ 2))
    have hd_min : 0 < d_min := by
      have hr := Real.rpow_pos_of_pos (div_pos (by positivity) hlm2) (3 * k ^ 2)
      dsimp [d_min]; positivity
    let c₁ : ℝ := m ^ 3 * d_min / ((lam1 + m) * (lam1 ^ 2 + m ^ 2))
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hdiv := tendsto_integral_inv_blowup_right hm_lt_1 hc₁
      ((hf_smooth.continuousOn.inv₀ (fun x hx ↦ (hf_pos x hx).ne')).mono
        (fun _ hs ↦ hs.1)) fun s ⟨hms, hs1⟩ ↦ by
      have hs_pos := lt_trans hm hms
      have hsm : 0 < s - m := sub_pos.mpr hms
      have hspos : 0 < s ^ 2 - m ^ 2 := by nlinarith [hm, hms]
      have hd_ge : d_min ≤ dA3OfA k lam1 lam2 lam4 s := by
        rw [show dA3OfA k lam1 lam2 lam4 s = C₀ * (s / (s ^ 2 + m ^ 2)) *
            (((s ^ 2 + m ^ 2) / (s ^ 2 - m ^ 2)) ^ (3 * k ^ 2)) by
          dsimp [dA3OfA, C₀]; rw [abs_of_pos hspos]]
        have hs1_le : m / (lam1 ^ 2 + m ^ 2) ≤ s / (s ^ 2 + m ^ 2) :=
          (div_le_div_of_nonneg_right hms.le (by positivity)).trans
            (div_le_div_of_nonneg_left hs_pos.le (by positivity) (by nlinarith [hs_pos, hs1]))
        have hr_le : 2 * m ^ 2 / (lam1 ^ 2 - m ^ 2) ≤ (s ^ 2 + m ^ 2) / (s ^ 2 - m ^ 2) :=
          (div_le_div_of_nonneg_right (by nlinarith [hm, hms]) hlm2.le).trans
            (div_le_div_of_nonneg_left (by positivity) hspos (by nlinarith [hs_pos, hs1]))
        dsimp [d_min]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hs1_le hC₀_gt.le)
          (Real.rpow_le_rpow (by positivity) hr_le (by positivity))
          (Real.rpow_nonneg (by positivity) _) (by positivity)
      have hden_le : (s + m) * (s ^ 2 + m ^ 2) ≤ (lam1 + m) * (lam1 ^ 2 + m ^ 2) :=
        mul_le_mul (by linarith) (by nlinarith [hs_pos, hs1]) (by positivity) (by positivity)
      rw [← div_eq_mul_inv, show (rateA3_gt k lam1 lam2 lam4 s)⁻¹ =
          m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s / (s ^ 4 - m ^ 4) by
            dsimp [rateA3_gt]; rw [inv_div],
        show s ^ 4 - m ^ 4 = (s - m) * ((s + m) * (s ^ 2 + m ^ 2)) by ring,
        div_le_div_iff₀ hsm (mul_pos hsm (by positivity))]
      have h1_ineq : m ^ 3 * d_min ≤ m ^ 2 * s * dA3OfA k lam1 lam2 lam4 s := by
        rw [show m ^ 3 * d_min = (m ^ 2 * m) * d_min by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hms.le (sq_nonneg m)) hd_ge hd_min.le
          (by positivity)
      have h2_ineq : c₁ * ((s + m) * (s ^ 2 + m ^ 2)) ≤ m ^ 3 * d_min := by
        dsimp [c₁]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hden_le (by positivity)
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (h2_ineq.trans h1_ineq) hsm.le)
    obtain ⟨δ, hδ, A, hAmem, hA0, hAsmooth, hAderiv, _, hAtend, _⟩ :=
      exists_contDiffOn_ode_tendsto_top_of_neg_rate hm_lt_1 hf_smooth hf_pos hdiv
    refine a3_weights_of_A_branch h1 h2 h3 h4 hgt12.ne' hδ (fun t ht ↦ lt_trans hm (hAmem t ht))
      (fun t ht ↦ (hAmem t ht).ne') hA0 hAsmooth
      ((contDiffOn_dA3OfA_Ioi h1 h2).comp hAsmooth (fun t ht ↦ hAmem t ht)) (fun t ht ↦ by
        refine (hAderiv t ht).congr_deriv ?_; have hAt := hAmem t ht
        have hA_pos := lt_trans hm hAt
        have hd_ne := (dA3OfA_pos (k := k) h1 h2 h4 hgt12.ne' hA_pos hAt.ne').ne'
        dsimp [rateA3_gt]; rw [hm4_eq, hm2]; field_simp [hA_pos.ne', hm.ne', hd_ne]) hAtend

/-- **Global forward smooth Ricci flow existence and asymptotics for class A3**
(`main.tex:316–321`). -/
theorem exists_smoothRicciFlowA3 (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (A B C D : ℝ → ℝ)
      (hw : ∀ t ∈ Set.Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t),
      ContDiffOn ℝ ∞ A (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ B (Set.Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ C (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ D (Set.Ioi (-δ)) ∧
      A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4 ∧
      (∀ t ∈ Set.Ioi (-δ), A t * B t = lam1 * lam2) ∧
      (∀ t ∈ Set.Ioi (-δ), C t = lam3) ∧
      Tendsto A atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
      Tendsto B atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
      (k ≠ 0 → Tendsto (fun t ↦ D t / t) atTop (𝓝 (12 * k ^ 2)) ∧ Tendsto D atTop atTop) ∧
      (k = 0 → Tendsto D atTop (𝓝 (asympDA3 lam1 lam2 lam4))) ∧
      (let b := fun t ↦ diagForm4 (frameA3 k a4 a5 a6) (A t) (B t) (C t) (D t)
       have hb : ∀ t ∈ Set.Ioi (-δ), IsInnerProductForm (b t) := fun t ht ↦
         isInnerProductForm_diagForm4 _ (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2
       TauCeti.Manifold.IsSmoothRicciFlowOn
         (lieMetricFamilyOn (I := I4Solv) b (Set.Ioi (-δ)) hb
           (lieLeftInvariantMetric (I := I4Solv) (b 0) (hb 0 (neg_lt_zero.mpr hδ))))
         (Set.Ici 0)) := by
  obtain ⟨δ, w, hδ, hw, hAs, hBs, hCs, hDs, ⟨hA0, hB0, hC0, hD0⟩, hprod, hC, hode,
    hAlim, hBlim, hDne, hD0lim⟩ := exists_ricciFlowWeightsA3 k h1 h2 h3 h4
  exact ⟨δ, hδ, w.1, w.2.1, w.2.2.1, w.2.2.2, hw, hAs, hBs, hCs, hDs, hA0, hB0, hC0, hD0,
    hprod, hC, hAlim, hBlim, hDne, hD0lim, isSmoothRicciFlowOn_Ici_of_lieMetricFlow hδ _ _
      (fun u v ↦ contDiffOn_diagForm4 _ hAs hBs hCs hDs u v)
      ((isMetricFlowOn_A3_iff k a4 a5 a6 w.1 w.2.1 w.2.2.1 w.2.2.2 (Set.Ioi (-δ)) hw).mpr hode)⟩

/-- Canonical forward-complete existence horizon `δ > 0` for class **A3**. -/
def ricciFlowHorizonA3 (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) : ℝ :=
  Classical.choose (exists_ricciFlowWeightsA3 k h1 h2 h3 h4)

/-- Canonical weight tuple `(A, B, C, D)` solving the **A3** Ricci flow ODEs on
`(-ricciFlowHorizonA3, ∞)`. -/
def ricciFlowWeightsA3 (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  Classical.choose (Classical.choose_spec (exists_ricciFlowWeightsA3 k h1 h2 h3 h4))

private theorem ricciFlowWeightsA3_spec (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let δ := ricciFlowHorizonA3 k h1 h2 h3 h4; let w := ricciFlowWeightsA3 k h1 h2 h3 h4
    0 < δ ∧
    (∀ t ∈ Set.Ioi (-δ), 0 < w.1 t ∧ 0 < w.2.1 t ∧ 0 < w.2.2.1 t ∧ 0 < w.2.2.2 t) ∧
    ContDiffOn ℝ ∞ w.1 (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ w.2.1 (Set.Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ w.2.2.1 (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ w.2.2.2 (Set.Ioi (-δ)) ∧
    (w.1 0 = lam1 ∧ w.2.1 0 = lam2 ∧ w.2.2.1 0 = lam3 ∧ w.2.2.2 0 = lam4) ∧
    (∀ t ∈ Set.Ioi (-δ), w.1 t * w.2.1 t = lam1 * lam2) ∧
    (∀ t ∈ Set.Ioi (-δ), w.2.2.1 t = lam3) ∧
    (∀ t ∈ Set.Ioi (-δ),
      HasDerivAt w.1 (-((w.1 t ^ 2 - w.2.1 t ^ 2) / (w.2.1 t * w.2.2.2 t))) t ∧
      HasDerivAt w.2.1 (-((w.2.1 t ^ 2 - w.1 t ^ 2) / (w.1 t * w.2.2.2 t))) t ∧
      HasDerivAt w.2.2.1 0 t ∧
      HasDerivAt w.2.2.2 (((w.1 t - w.2.1 t) ^ 2 + 12 * k ^ 2 * w.1 t * w.2.1 t) /
        (w.1 t * w.2.1 t)) t) ∧
    Tendsto w.1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
    Tendsto w.2.1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
    (k ≠ 0 → Tendsto (fun t ↦ w.2.2.2 t / t) atTop (𝓝 (12 * k ^ 2)) ∧
      Tendsto w.2.2.2 atTop atTop) ∧
    (k = 0 → Tendsto w.2.2.2 atTop (𝓝 (asympDA3 lam1 lam2 lam4))) :=
  Classical.choose_spec (Classical.choose_spec (exists_ricciFlowWeightsA3 k h1 h2 h3 h4))

theorem ricciFlowHorizonA3_pos (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    0 < ricciFlowHorizonA3 k h1 h2 h3 h4 := (ricciFlowWeightsA3_spec k h1 h2 h3 h4).1

theorem ricciFlowWeightsA3_pos (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∀ t ∈ Set.Ioi (-(ricciFlowHorizonA3 k h1 h2 h3 h4)),
      let w := ricciFlowWeightsA3 k h1 h2 h3 h4
      0 < w.1 t ∧ 0 < w.2.1 t ∧ 0 < w.2.2.1 t ∧ 0 < w.2.2.2 t :=
  (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.1

theorem ricciFlowWeightsA3_contDiffOn (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let δ := ricciFlowHorizonA3 k h1 h2 h3 h4; let w := ricciFlowWeightsA3 k h1 h2 h3 h4
    ContDiffOn ℝ ∞ w.1 (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ w.2.1 (Set.Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ w.2.2.1 (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ w.2.2.2 (Set.Ioi (-δ)) :=
  let s := (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.2; ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩

theorem ricciFlowWeightsA3_init (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let w := ricciFlowWeightsA3 k h1 h2 h3 h4
    w.1 0 = lam1 ∧ w.2.1 0 = lam2 ∧ w.2.2.1 0 = lam3 ∧ w.2.2.2 0 = lam4 :=
  (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.2.2.2.2.2.1

theorem ricciFlowWeightsA3_prod (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∀ t ∈ Set.Ioi (-(ricciFlowHorizonA3 k h1 h2 h3 h4)),
      (ricciFlowWeightsA3 k h1 h2 h3 h4).1 t * (ricciFlowWeightsA3 k h1 h2 h3 h4).2.1 t =
        lam1 * lam2 := (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.2.2.2.2.2.2.1

theorem ricciFlowWeightsA3_C (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∀ t ∈ Set.Ioi (-(ricciFlowHorizonA3 k h1 h2 h3 h4)),
      (ricciFlowWeightsA3 k h1 h2 h3 h4).2.2.1 t = lam3 :=
  (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.2.2.2.2.2.2.2.1

theorem ricciFlowWeightsA3_ode (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let w := ricciFlowWeightsA3 k h1 h2 h3 h4
    ∀ t ∈ Set.Ioi (-(ricciFlowHorizonA3 k h1 h2 h3 h4)),
      HasDerivAt w.1 (-((w.1 t ^ 2 - w.2.1 t ^ 2) / (w.2.1 t * w.2.2.2 t))) t ∧
      HasDerivAt w.2.1 (-((w.2.1 t ^ 2 - w.1 t ^ 2) / (w.1 t * w.2.2.2 t))) t ∧
      HasDerivAt w.2.2.1 0 t ∧
      HasDerivAt w.2.2.2 (((w.1 t - w.2.1 t) ^ 2 + 12 * k ^ 2 * w.1 t * w.2.1 t) /
        (w.1 t * w.2.1 t)) t :=
  (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.2.2.2.2.2.2.2.2.1

theorem ricciFlowWeightsA3_tendsto_AB (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    Tendsto (ricciFlowWeightsA3 k h1 h2 h3 h4).1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) ∧
      Tendsto (ricciFlowWeightsA3 k h1 h2 h3 h4).2.1 atTop (𝓝 (Real.sqrt (lam1 * lam2))) :=
  let s := (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.2.2.2.2.2.2.2.2.2; ⟨s.1, s.2.1⟩

theorem ricciFlowWeightsA3_tendsto_D_ne (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) (hk : k ≠ 0) :
    Tendsto (fun t ↦ (ricciFlowWeightsA3 k h1 h2 h3 h4).2.2.2 t / t) atTop (𝓝 (12 * k ^ 2)) ∧
      Tendsto (ricciFlowWeightsA3 k h1 h2 h3 h4).2.2.2 atTop atTop :=
  (ricciFlowWeightsA3_spec k h1 h2 h3 h4).2.2.2.2.2.2.2.2.2.2.2.2.1 hk

theorem ricciFlowWeightsA3_tendsto_D_zero {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    Tendsto (ricciFlowWeightsA3 0 h1 h2 h3 h4).2.2.2 atTop (𝓝 (asympDA3 lam1 lam2 lam4)) :=
  (ricciFlowWeightsA3_spec 0 h1 h2 h3 h4).2.2.2.2.2.2.2.2.2.2.2.2.2 rfl

/-- Canonical left-invariant Ricci flow family `g(t)` on `GroupA3 k` (`main.tex:307–321`)
diagonal in `frameA3 k a4 a5 a6` with initial weights `(lam1, lam2, lam3, lam4)`. -/
def ricciFlowA3 (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ)
      (fun x : GroupA3 k ↦ TangentSpace I4Solv x) :=
  let δ := ricciFlowHorizonA3 k h1 h2 h3 h4; let w := ricciFlowWeightsA3 k h1 h2 h3 h4
  let b := fun τ ↦ diagForm4 (frameA3 k a4 a5 a6) (w.1 τ) (w.2.1 τ) (w.2.2.1 τ) (w.2.2.2 τ)
  have hb : ∀ τ ∈ Set.Ioi (-δ), IsInnerProductForm (b τ) := fun τ hτ ↦
    let hw := ricciFlowWeightsA3_pos k h1 h2 h3 h4 τ hτ
    isInnerProductForm_diagForm4 _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  lieMetricFamilyOn (I := I4Solv) b (Set.Ioi (-δ)) hb
    (lieLeftInvariantMetric (I := I4Solv) (b 0)
      (hb 0 (neg_lt_zero.mpr (ricciFlowHorizonA3_pos k h1 h2 h3 h4))))

theorem ricciFlowA3_def (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowA3 k a4 a5 a6 h1 h2 h3 h4 =
      let δ := ricciFlowHorizonA3 k h1 h2 h3 h4; let w := ricciFlowWeightsA3 k h1 h2 h3 h4
      let b := fun τ ↦ diagForm4 (frameA3 k a4 a5 a6) (w.1 τ) (w.2.1 τ) (w.2.2.1 τ) (w.2.2.2 τ)
      have hb : ∀ τ ∈ Set.Ioi (-δ), IsInnerProductForm (b τ) := fun τ hτ ↦
        let hw := ricciFlowWeightsA3_pos k h1 h2 h3 h4 τ hτ
        isInnerProductForm_diagForm4 _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
      lieMetricFamilyOn (I := I4Solv) b (Set.Ioi (-δ)) hb
        (lieLeftInvariantMetric (I := I4Solv) (b 0)
          (hb 0 (neg_lt_zero.mpr (ricciFlowHorizonA3_pos k h1 h2 h3 h4)))) := rfl

theorem ricciFlowA3_of_mem (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Set.Ioi (-(ricciFlowHorizonA3 k h1 h2 h3 h4))) :
    let w := ricciFlowWeightsA3 k h1 h2 h3 h4
    ricciFlowA3 k a4 a5 a6 h1 h2 h3 h4 t =
      lieLeftInvariantMetric (I := I4Solv)
        (diagForm4 (frameA3 k a4 a5 a6) (w.1 t) (w.2.1 t) (w.2.2.1 t) (w.2.2.2 t))
        (let hw := ricciFlowWeightsA3_pos k h1 h2 h3 h4 t ht
         isInnerProductForm_diagForm4 _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2) := by
  rw [ricciFlowA3_def]; exact lieMetricFamilyOn_of_mem _ _ _ _ ht

/-- `ricciFlowA3` solves `TauCeti.Manifold.IsSmoothRicciFlowOn` on `GroupA3 k` for `t ∈ [0, ∞)`. -/
theorem isSmoothRicciFlowOn_ricciFlowA3 (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn (ricciFlowA3 k a4 a5 a6 h1 h2 h3 h4) (Set.Ici 0) := by
  have hsm := ricciFlowWeightsA3_contDiffOn k h1 h2 h3 h4
  rw [ricciFlowA3_def]
  exact isSmoothRicciFlowOn_Ici_of_lieMetricFlow (ricciFlowHorizonA3_pos k h1 h2 h3 h4) _ _
    (fun u v ↦ contDiffOn_diagForm4 _ hsm.1 hsm.2.1 hsm.2.2.1 hsm.2.2.2 u v)
    ((isMetricFlowOn_A3_iff k a4 a5 a6 _ _ _ _ _
      (ricciFlowWeightsA3_pos k h1 h2 h3 h4)).mpr (ricciFlowWeightsA3_ode k h1 h2 h3 h4))

private theorem a3_ode_invariants_Ici (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h4 : 0 < lam4)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt A (-((A t ^ 2 - B t ^ 2) / (B t * D t))) t ∧
      HasDerivAt B (-((B t ^ 2 - A t ^ 2) / (A t * D t))) t ∧
      HasDerivAt C 0 t ∧
      HasDerivAt D (((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t)) t) :
    (∀ t ∈ Set.Ici (0 : ℝ), C t = lam3 ∧ A t * B t = lam1 * lam2) ∧
    (lam1 = lam2 → ∀ t ∈ Set.Ici (0 : ℝ),
      A t = lam1 ∧ B t = lam1 ∧ D t = lam4 + 12 * k ^ 2 * t) ∧
    (lam1 < lam2 → ∀ t ∈ Set.Ici (0 : ℝ),
      A t ∈ Set.Ioo 0 (Real.sqrt (lam1 * lam2)) ∧
      D t = dA3OfA k lam1 lam2 lam4 (A t) ∧
      ∫ s in lam1..(A t), (rateA3_lt k lam1 lam2 lam4 s)⁻¹ = t) ∧
    (lam2 < lam1 → ∀ t ∈ Set.Ici (0 : ℝ),
      A t ∈ Set.Ioi (Real.sqrt (lam1 * lam2)) ∧
      D t = dA3OfA k lam1 lam2 lam4 (A t) ∧
      ∫ s in lam1..(A t), (rateA3_gt k lam1 lam2 lam4 s)⁻¹ = -t) := by
  have hC : ∀ t ∈ Set.Ici (0 : ℝ), C t = lam3 := fun t ht ↦
    (solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).2.2.1) ht).trans h0.2.2.1
  have hprod : ∀ t ∈ Set.Ici (0 : ℝ), A t * B t = lam1 * lam2 := fun t ht ↦ by
    have hconst := solv_eq_of_hasDerivAt_zero_Ici (f := fun s ↦ A s * B s) (fun s hs ↦ by
      obtain ⟨hAs, hBs, _, hDs⟩ := hpos s hs
      convert (hode s hs).1.mul (hode s hs).2.1 using 1
      field_simp [hAs.ne', hBs.ne', hDs.ne']; ring) ht
    simpa [h0.1, h0.2.1] using hconst
  set m := Real.sqrt (lam1 * lam2); have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hm2 : m ^ 2 = lam1 * lam2 := Real.sq_sqrt (mul_pos h1 h2).le
  have hAne_of_ne : lam1 ≠ lam2 → ∀ t ∈ Set.Ici (0 : ℝ), A t ≠ m := fun hne t ht hAtm ↦ by
    let φ : ℝ → ℝ := fun s ↦ 2 * (A s + B s) ^ 2 / (A s * B s * D s)
    obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := φ) (fun s hs ↦ by
        obtain ⟨hAs, hBs, _, hDs⟩ := hpos s hs.1
        have hcA := (hode s hs.1).1.continuousAt; have hcB := (hode s hs.1).2.1.continuousAt
        exact (((continuousAt_const.mul ((hcA.add hcB).pow 2)).div
          ((hcA.mul hcB).mul (hode s hs.1).2.2.2.continuousAt)
          (mul_ne_zero (mul_ne_zero hAs.ne' hBs.ne') hDs.ne'))).continuousWithinAt)
    let M : ℝ := max C0 0 + 1
    have hge := ge_of_hasDerivAt_nonneg_Icc (f := fun s ↦ (A s - B s) ^ 2 * Real.exp (M * s))
      (f' := fun s ↦ (A s - B s) ^ 2 * (M - φ s) * Real.exp (M * s)) ht (fun s hs ↦ by
        obtain ⟨hAs, hBs, _, hDs⟩ := hpos s hs.1
        have hd1 : HasDerivAt (fun τ ↦ (A τ - B τ) ^ 2) (-(A s - B s) ^ 2 * φ s) s := by
          convert ((hode s hs.1).1.fun_sub (hode s hs.1).2.1).fun_pow 2 using 1
          dsimp [φ]; field_simp [hAs.ne', hBs.ne', hDs.ne']; ring
        convert hd1.mul (by simpa using ((hasDerivAt_id' s).const_mul M).exp) using 1; ring)
      (fun s hs ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by
        have h1' := hC0 s hs; rw [Real.norm_eq_abs] at h1'
        linarith [le_abs_self (φ s), le_max_left C0 0]))) (Real.exp_pos _).le)
    simp only [mul_zero, Real.exp_zero, mul_one, h0.1, h0.2.1] at hge
    have hBm : B t = m := by
      have hp := hprod t ht; rw [hAtm, ← hm2, sq] at hp; exact mul_left_cancel₀ hm.ne' hp
    rw [hAtm, hBm, sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_mul] at hge
    exact hne (by nlinarith [sq_nonneg (lam1 - lam2)])
  have hD_of_ne : ∀ (hne : lam1 ≠ lam2), (∀ t ∈ Set.Ici (0 : ℝ), A t ≠ m) →
      ∀ t ∈ Set.Ici (0 : ℝ), D t = dA3OfA k lam1 lam2 lam4 (A t) := fun hne hAne t ht ↦ by
    have hconst := solv_eq_of_hasDerivAt_zero_Ici (f := fun s ↦ D s / dA3OfA k lam1 lam2 lam4 (A s))
      (fun s hs ↦ by
        obtain ⟨hAs, hBs, _, hDs⟩ := hpos s hs
        have hΦ_pos := dA3OfA_pos (k := k) h1 h2 h4 hne hAs (hAne s hs)
        have hdΦ := (hasDerivAt_dA3OfA (k := k) (lam4 := lam4) h1 h2 hAs (hAne s hs)).comp s
          (hode s hs).1
        have hB_eq : B s = m ^ 2 / A s := (eq_div_iff_mul_eq hAs.ne').mpr (by linarith [hprod s hs])
        have hdiff_ne : A s ^ 2 - Real.sqrt (lam1 * lam2) ^ 2 ≠ 0 :=
          fun h0' ↦ hAne s hs (by nlinarith [hAs, hm])
        have hsum_ne : A s ^ 2 + Real.sqrt (lam1 * lam2) ^ 2 ≠ 0 := by positivity
        refine ((hode s hs).2.2.2.fun_div hdΦ hΦ_pos.ne').congr_deriv ?_
        have hm_eq : m = Real.sqrt (lam1 * lam2) := rfl
        simp only [Function.comp_apply]; rw [hB_eq, hm_eq]
        field_simp [hAs.ne', hm.ne', hDs.ne', hdiff_ne, hsum_ne, hΦ_pos.ne']; ring) ht
    rw [h0.1, h0.2.2.2, dA3OfA_self h1 h2 hne, div_self h4.ne'] at hconst
    exact (div_eq_one_iff_eq (dA3OfA_pos h1 h2 h4 hne (hpos t ht).1 (hAne t ht)).ne').mp hconst
  refine ⟨fun t ht ↦ ⟨hC t ht, hprod t ht⟩, fun heq ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hAB_eq : ∀ s ∈ Set.Ici (0 : ℝ), A s = lam1 ∧ B s = lam1 := fun s hs ↦ by
      have hdiff_le := le_of_hasDerivAt_nonpos_Icc (f := fun τ ↦ (A τ - B τ) ^ 2)
        (f' := fun τ ↦ -(2 * (A τ - B τ) ^ 2 * (A τ + B τ) ^ 2 / (A τ * B τ * D τ))) hs
        (fun τ hτ ↦ by
          obtain ⟨hAτ, hBτ, _, hDτ⟩ := hpos τ hτ.1
          convert ((hode τ hτ.1).1.fun_sub (hode τ hτ.1).2.1).fun_pow 2 using 1
          field_simp [hAτ.ne', hBτ.ne', hDτ.ne']; ring)
        (fun τ hτ ↦ neg_nonpos.mpr (by obtain ⟨hAτ, hBτ, _, hDτ⟩ := hpos τ hτ.1; positivity))
      rw [h0.1, h0.2.1, heq, sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num] at hdiff_le
      have hAB0 : A s = B s := by nlinarith [sq_nonneg (A s - B s)]
      have hA2 : A s ^ 2 = lam1 ^ 2 := by have hAB := hprod s hs; rw [← hAB0, heq] at hAB; nlinarith
      have hAs : A s = lam1 := by nlinarith [(hpos s hs).1, h1]
      exact ⟨hAs, hAB0.symm.trans hAs⟩
    intro t ht; refine ⟨(hAB_eq t ht).1, (hAB_eq t ht).2, ?_⟩
    have hDconst := solv_eq_of_hasDerivAt_zero_Ici (f := fun s ↦ D s - (lam4 + 12 * k ^ 2 * s))
      (fun s hs ↦ by
        obtain ⟨hAs, hBs⟩ := hAB_eq s hs
        have hdD : HasDerivAt D (12 * k ^ 2) s := (hode s hs).2.2.2.congr_deriv (by
          rw [hAs, hBs]; field_simp [h1.ne']; ring)
        have hdL : HasDerivAt (fun τ ↦ lam4 + 12 * k ^ 2 * τ) (12 * k ^ 2) s := by
          simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (12 * k ^ 2)).const_add lam4
        simpa only [sub_self] using hdD.fun_sub hdL) ht
    simp only [mul_zero, add_zero, h0.2.2.2, sub_self] at hDconst; linarith
  · have hAne := hAne_of_ne hlt.ne
    have h1_lt_m : lam1 < m := by nlinarith [hm, hm2]
    have hAmem : ∀ s ∈ Set.Ici (0 : ℝ), A s ∈ Set.Ioo 0 m := fun s hs ↦
      ⟨(hpos s hs).1, lt_of_not_ge fun hge ↦ by
        obtain ⟨c, hc, hcm⟩ := intermediate_value_Icc hs
          (fun τ hτ ↦ (hode τ hτ.1).1.continuousAt.continuousWithinAt) ⟨h0.1 ▸ h1_lt_m.le, hge⟩
        exact hAne c hc.1 hcm⟩
    have hDs := hD_of_ne hlt.ne hAne
    intro t ht; refine ⟨hAmem t ht, hDs t ht, ?_⟩
    have hF_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt
        (fun τ ↦ (∫ x in lam1..(A τ), (rateA3_lt k lam1 lam2 lam4 x)⁻¹) - τ) 0 s :=
      fun s hs ↦ by
        have hdI := (hasDerivAt_integral_inv_rate_A3 isOpen_Ioo (convex_Ioo 0 m) ⟨h1, h1_lt_m⟩
          (rateA3_lt_smooth (k := k) h1 h2 h4 hlt.ne)
          (fun _ hx ↦ rateA3_lt_pos (k := k) h1 h2 h4 hlt.ne hx)
          (hAmem s hs)).comp s (hode s hs).1
        have hB_eq : B s = m ^ 2 / A s :=
          (eq_div_iff_mul_eq (hpos s hs).1.ne').mpr (by linarith [hprod s hs])
        have hd1 : HasDerivAt (fun τ ↦ ∫ x in lam1..A τ, (rateA3_lt k lam1 lam2 lam4 x)⁻¹)
            1 s := by
          refine hdI.congr_deriv ?_; dsimp [rateA3_lt]; rw [hDs s hs, hB_eq]
          have hm_eq : m = Real.sqrt (lam1 * lam2) := rfl
          have hd_ne := (dA3OfA_pos (k := k) h1 h2 h4 hlt.ne (hpos s hs).1 (hAne s hs)).ne'
          have hdiff_ne : Real.sqrt (lam1 * lam2) ^ 4 - A s ^ 4 ≠ 0 :=
            sub_ne_zero.mpr (pow_lt_pow_left₀ (hAmem s hs).2 (hAmem s hs).1.le (by norm_num)).ne'
          rw [hm_eq]; field_simp [(hpos s hs).1.ne', hm.ne', hd_ne, hdiff_ne]; ring
        exact (hd1.fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
    have hF_const := solv_eq_of_hasDerivAt_zero_Ici hF_deriv ht
    simp only [h0.1, intervalIntegral.integral_same, sub_zero] at hF_const; linarith
  · have hAne := hAne_of_ne hgt.ne'
    have hm_lt_1 : m < lam1 := by nlinarith [hm, hm2]
    have hAmem : ∀ s ∈ Set.Ici (0 : ℝ), A s ∈ Set.Ioi m := fun s hs ↦
      lt_of_not_ge fun hle ↦ by
        obtain ⟨c, hc, hcm⟩ := intermediate_value_Icc' hs
          (fun τ hτ ↦ (hode τ hτ.1).1.continuousAt.continuousWithinAt) ⟨hle, h0.1 ▸ hm_lt_1.le⟩
        exact hAne c hc.1 hcm
    have hDs := hD_of_ne hgt.ne' hAne
    intro t ht; refine ⟨hAmem t ht, hDs t ht, ?_⟩
    have hF_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt
        (fun τ ↦ (∫ x in lam1..(A τ), (rateA3_gt k lam1 lam2 lam4 x)⁻¹) + τ) 0 s :=
      fun s hs ↦ by
        have hdI := (hasDerivAt_integral_inv_rate_A3 isOpen_Ioi (convex_Ioi m) hm_lt_1
          (rateA3_gt_smooth (k := k) h1 h2 h4 hgt.ne')
          (fun _ hx ↦ rateA3_gt_pos (k := k) h1 h2 h4 hgt.ne' hx)
          (hAmem s hs)).comp s (hode s hs).1
        have hB_eq : B s = m ^ 2 / A s :=
          (eq_div_iff_mul_eq (hpos s hs).1.ne').mpr (by linarith [hprod s hs])
        have hd1 : HasDerivAt (fun τ ↦ ∫ x in lam1..A τ, (rateA3_gt k lam1 lam2 lam4 x)⁻¹)
            (-1) s := by
          refine hdI.congr_deriv ?_; dsimp [rateA3_gt]; rw [hDs s hs, hB_eq]
          have hm_eq : m = Real.sqrt (lam1 * lam2) := rfl
          have hd_ne := (dA3OfA_pos (k := k) h1 h2 h4 hgt.ne' (hpos s hs).1 (hAne s hs)).ne'
          have hdiff_ne : A s ^ 4 - Real.sqrt (lam1 * lam2) ^ 4 ≠ 0 :=
            sub_ne_zero.mpr (pow_lt_pow_left₀ (hAmem s hs) hm.le (by norm_num : 4 ≠ 0)).ne'
          rw [hm_eq]; field_simp [(hpos s hs).1.ne', hm.ne', hd_ne, hdiff_ne]
        exact (hd1.fun_add (hasDerivAt_id' s)).congr_deriv (by ring)
    have hF_const := solv_eq_of_hasDerivAt_zero_Ici hF_deriv ht
    simp only [h0.1, intervalIntegral.integral_same, add_zero] at hF_const; linarith

/-- Uniqueness on `[0, ∞)`: any positive solution `(A, B, C, D)` of the **A3** Ricci flow ODEs on
`[0, ∞)` with initial values `(lam1, lam2, lam3, lam4)` agrees on `[0, ∞)` with
`ricciFlowWeightsA3 k h1 h2 h3 h4`. -/
theorem eq_ricciFlowWeightsA3_of_ode (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt A (-((A t ^ 2 - B t ^ 2) / (B t * D t))) t ∧
      HasDerivAt B (-((B t ^ 2 - A t ^ 2) / (A t * D t))) t ∧
      HasDerivAt C 0 t ∧
      HasDerivAt D (((A t - B t) ^ 2 + 12 * k ^ 2 * A t * B t) / (A t * B t)) t) :
    let w := ricciFlowWeightsA3 k h1 h2 h3 h4
    ∀ t ∈ Set.Ici (0 : ℝ), A t = w.1 t ∧ B t = w.2.1 t ∧ C t = w.2.2.1 t ∧ D t = w.2.2.2 t := by
  have hsub : ∀ t ∈ Set.Ici (0 : ℝ), t ∈ Set.Ioi (-(ricciFlowHorizonA3 k h1 h2 h3 h4)) :=
    fun _ ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr (ricciFlowHorizonA3_pos k h1 h2 h3 h4)) ht
  have hw_pos := fun t ht ↦ ricciFlowWeightsA3_pos k h1 h2 h3 h4 t (hsub t ht)
  obtain ⟨hinv1, heq1, hlt1, hgt1⟩ := a3_ode_invariants_Ici k h1 h2 h4 hpos h0 hode
  obtain ⟨hinv2, heq2, hlt2, hgt2⟩ := a3_ode_invariants_Ici k h1 h2 h4 hw_pos
    (ricciFlowWeightsA3_init k h1 h2 h3 h4)
    (fun t ht ↦ ricciFlowWeightsA3_ode k h1 h2 h3 h4 t (hsub t ht))
  intro w t ht
  have hC_eq : C t = w.2.2.1 t := (hinv1 t ht).1.trans (hinv2 t ht).1.symm
  have finish : A t = w.1 t → D t = dA3OfA k lam1 lam2 lam4 (A t) →
      w.2.2.2 t = dA3OfA k lam1 lam2 lam4 (w.1 t) →
      A t = w.1 t ∧ B t = w.2.1 t ∧ C t = w.2.2.1 t ∧ D t = w.2.2.2 t := fun hA hD1 hD2 ↦
    ⟨hA, mul_left_cancel₀ (hw_pos t ht).1.ne' ((hA ▸ (hinv1 t ht).2).trans (hinv2 t ht).2.symm),
      hC_eq, by rw [hD1, hD2, hA]⟩
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  have hm2 : Real.sqrt (lam1 * lam2) ^ 2 = lam1 * lam2 := Real.sq_sqrt (mul_pos h1 h2).le
  rcases lt_trichotomy lam1 lam2 with hlt | rfl | hgt
  · have hmono := integral_inv_rate_strictMonoOn isOpen_Ioo (convex_Ioo 0 (Real.sqrt (lam1 * lam2)))
      ⟨h1, by nlinarith [hm, hm2, mul_pos h1 (sub_pos.mpr hlt)]⟩
      (rateA3_lt_smooth (k := k) h1 h2 h4 hlt.ne)
      (fun _ hx ↦ rateA3_lt_pos (k := k) h1 h2 h4 hlt.ne hx)
    obtain ⟨hm1, hD1, hI1⟩ := hlt1 hlt t ht; obtain ⟨hm2, hD2, hI2⟩ := hlt2 hlt t ht
    exact finish (hmono.injOn hm1 hm2 (hI1.trans hI2.symm)) hD1 hD2
  · obtain ⟨hA1, hB1, hD1⟩ := heq1 rfl t ht; obtain ⟨hA2, hB2, hD2⟩ := heq2 rfl t ht
    exact ⟨hA1.trans hA2.symm, hB1.trans hB2.symm, hC_eq, hD1.trans hD2.symm⟩
  · have hmono := integral_inv_rate_strictMonoOn isOpen_Ioi (convex_Ioi (Real.sqrt (lam1 * lam2)))
      (show Real.sqrt (lam1 * lam2) < lam1 by nlinarith [hm, hm2, mul_pos h1 (sub_pos.mpr hgt)])
      (rateA3_gt_smooth (k := k) h1 h2 h4 hgt.ne')
      (fun _ hx ↦ rateA3_gt_pos (k := k) h1 h2 h4 hgt.ne' hx)
    obtain ⟨hm1, hD1, hI1⟩ := hgt1 hgt t ht; obtain ⟨hm2, hD2, hI2⟩ := hgt2 hgt t ht
    exact finish (hmono.injOn hm1 hm2 (hI1.trans hI2.symm)) hD1 hD2

/-- **Section 4.2 (`A3`, `main.tex:325–329`)**: exact 7-term Frobenius norm expansion between
metrics diagonal in `frameA3 k a4' a5' a6'` and `frameA3 k a4 a5 a6`. -/
theorem lieBilinDiffNormSq_frameA3_transition (k a4 a5 a6 a4' a5' a6' : ℝ)
    (A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm (diagForm4 (frameA3 k a4 a5 a6) A B C D)) :
    let a := a4 - a4'; let b := a5 - a5'; let c := a6 - a6'
    lieBilinDiffNormSq (diagForm4 (frameA3 k a4' a5' a6') ABar BBar CBar DBar)
        (diagForm4 (frameA3 k a4 a5 a6) A B C D) hb =
      ((A - ABar) / A) ^ 2 + ((B - BBar) / B) ^ 2 + ((C - CBar) / C) ^ 2 +
        2 * (ABar * a) ^ 2 / (A * D) + 2 * (BBar * b) ^ 2 / (B * D) +
        2 * (CBar * c) ^ 2 / (C * D) +
        ((a ^ 2 * ABar + b ^ 2 * BBar + c ^ 2 * CBar + DBar - D) / D) ^ 2 := by
  have hrel := (frameTransform_frameTransform (basisA3 k) (matLambdaA3 a4 a5 a6)
    (matLambdaA3 a4' a5' a6') (isUnit_det_matLambdaA3 _ _ _) (isUnit_det_matLambdaA3 _ _ _)).2
  rw [matLambdaA3_mul_inv] at hrel
  exact lieBilinDiffNormSq_lowerTri4_eq (frameA3 k a4 a5 a6) (frameA3 k a4' a5' a6')
    (a4 - a4') (a5 - a5') (a6 - a6') hrel A B C D ABar BBar CBar DBar hb

private theorem quasiConvergesTo_ricciFlowA3_iff (k a4 a5 a6 a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowA3 k a4' a5' a6' hb1 hb2 hb3 hb4)
        (ricciFlowA3 k a4 a5 a6 h1 h2 h3 h4) ↔
      let w := ricciFlowWeightsA3 k h1 h2 h3 h4
      let wBar := ricciFlowWeightsA3 k hb1 hb2 hb3 hb4
      let a := a4 - a4'; let b := a5 - a5'; let c := a6 - a6'
      Tendsto (fun t ↦
        ((w.1 t - wBar.1 t) / w.1 t) ^ 2 + ((w.2.1 t - wBar.2.1 t) / w.2.1 t) ^ 2 +
        ((w.2.2.1 t - wBar.2.2.1 t) / w.2.2.1 t) ^ 2 +
        2 * (wBar.1 t * a) ^ 2 / (w.1 t * w.2.2.2 t) +
        2 * (wBar.2.1 t * b) ^ 2 / (w.2.1 t * w.2.2.2 t) +
        2 * (wBar.2.2.1 t * c) ^ 2 / (w.2.2.1 t * w.2.2.2 t) +
        ((a ^ 2 * wBar.1 t + b ^ 2 * wBar.2.1 t + c ^ 2 * wBar.2.2.1 t +
          wBar.2.2.2 t - w.2.2.2 t) / w.2.2.2 t) ^ 2) atTop (𝓝 0) := by
  let δ := ricciFlowHorizonA3 k h1 h2 h3 h4; let δBar := ricciFlowHorizonA3 k hb1 hb2 hb3 hb4
  let w := ricciFlowWeightsA3 k h1 h2 h3 h4; let wBar := ricciFlowWeightsA3 k hb1 hb2 hb3 hb4
  refine quasiConvergesTo_of_eventually_lieLeftInvariantMetric
    ((eventually_gt_atTop (-δBar)).mono fun t ht ↦
      let hw := ricciFlowWeightsA3_pos k hb1 hb2 hb3 hb4 t ht
      isInnerProductForm_diagForm4 (frameA3 k a4' a5' a6') hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)
    ((eventually_gt_atTop (-δ)).mono fun t ht ↦
      let hw := ricciFlowWeightsA3_pos k h1 h2 h3 h4 t ht
      isInnerProductForm_diagForm4 (frameA3 k a4 a5 a6) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)
    ((eventually_gt_atTop (-δBar)).mono fun t ht _ ↦
      ricciFlowA3_of_mem k a4' a5' a6' hb1 hb2 hb3 hb4 ht)
    ((eventually_gt_atTop (-δ)).mono fun t ht _ ↦
      ricciFlowA3_of_mem k a4 a5 a6 h1 h2 h3 h4 ht)
    (Eventually.of_forall fun t _ hbt ↦ by
      have h := lieBilinDiffNormSq_frameA3_transition k a4 a5 a6 a4' a5' a6' (w.1 t)
        (w.2.1 t) (w.2.2.1 t) (w.2.2.2 t) (wBar.1 t) (wBar.2.1 t) (wBar.2.2.1 t) (wBar.2.2.2 t) hbt
      dsimp only at h; exact h)

private theorem a3_diag_limits (k : ℝ) {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    let w := ricciFlowWeightsA3 k h1 h2 h3 h4
    let wBar := ricciFlowWeightsA3 k hb1 hb2 hb3 hb4
    let m := Real.sqrt (lam1 * lam2); let mBar := Real.sqrt (lamBar1 * lamBar2)
    Tendsto (fun t ↦ ((w.1 t - wBar.1 t) / w.1 t) ^ 2) atTop (𝓝 (((m - mBar) / m) ^ 2)) ∧
    Tendsto (fun t ↦ ((w.2.1 t - wBar.2.1 t) / w.2.1 t) ^ 2) atTop (𝓝 (((m - mBar) / m) ^ 2)) ∧
    Tendsto (fun t ↦ ((w.2.2.1 t - wBar.2.2.1 t) / w.2.2.1 t) ^ 2) atTop
      (𝓝 (((lam3 - lamBar3) / lam3) ^ 2)) ∧
    Tendsto w.2.2.1 atTop (𝓝 lam3) ∧ Tendsto wBar.2.2.1 atTop (𝓝 lamBar3) := by
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  obtain ⟨hAlim, hBlim⟩ := ricciFlowWeightsA3_tendsto_AB k h1 h2 h3 h4
  obtain ⟨hABar_lim, hBBar_lim⟩ := ricciFlowWeightsA3_tendsto_AB k hb1 hb2 hb3 hb4
  have hC_lim : ∀ {l1 l2 l3 l4 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (hl4 : 0 < l4),
      Tendsto (ricciFlowWeightsA3 k hl1 hl2 hl3 hl4).2.2.1 atTop (𝓝 l3) := fun hl1 hl2 hl3 hl4 ↦
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (-(ricciFlowHorizonA3 k hl1 hl2 hl3 hl4))] with t ht
      exact (ricciFlowWeightsA3_C k hl1 hl2 hl3 hl4 t ht).symm)
  have hClim := hC_lim h1 h2 h3 h4; have hCBar_lim := hC_lim hb1 hb2 hb3 hb4
  exact ⟨((hAlim.sub hABar_lim).div hAlim hm.ne').pow 2,
    ((hBlim.sub hBBar_lim).div hBlim hm.ne').pow 2,
    ((hClim.sub hCBar_lim).div hClim h3.ne').pow 2, hClim, hCBar_lim⟩

private theorem a3_sq_div_eq {x y : ℝ} (hx : 0 < x) (h : ((x - y) / x) ^ 2 = 0) : y = x := by
  linarith [(div_eq_zero_iff.mp (sq_eq_zero_iff.mp h)).resolve_right hx.ne']

private theorem a3_prod_of_sqrt_eq {a b c d : ℝ} (hab : 0 < a * b) (hcd : 0 < c * d)
    (h : Real.sqrt (a * b) = Real.sqrt (c * d)) : a * b = c * d := by
  have hsq := congrArg (· ^ 2) h; rwa [Real.sq_sqrt hab.le, Real.sq_sqrt hcd.le] at hsq

private theorem a3_sum7_zero {a b c d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (h : a + b + c + d + e + f + g = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem a3_tendsto_cross {f g h : ℝ → ℝ} {lf lg lh x : ℝ}
    (hf : Tendsto f atTop (𝓝 lf)) (hg : Tendsto g atTop (𝓝 lg)) (hh : Tendsto h atTop (𝓝 lh))
    (hgn : lg ≠ 0) (hhn : lh ≠ 0) : Tendsto (fun t ↦ 2 * (f t * x) ^ 2 / (g t * h t)) atTop
      (𝓝 (2 * (lf * x) ^ 2 / (lg * lh))) :=
  (tendsto_const_nhds.mul ((hf.mul tendsto_const_nhds).pow 2)).div (hg.mul hh) (mul_ne_zero hgn hhn)

/-- **Section 4.2 (`A3`, `k ≠ 0`, `main.tex:325–329`)**: for `k ≠ 0`, across ANY two
diagonalizing frames `α = frameA3 k a4 a5 a6` and `β = frameA3 k a4' a5' a6'`, the canonical
**A3** Ricci flows satisfy `QuasiConvergesTo gBar g` iff `lamBar1 * lamBar2 = lam1 * lam2` and
`lamBar3 = lam3` (`2`-parameter family). -/
theorem theorem_4_2_A3 {k : ℝ} (hk : k ≠ 0) (a4 a5 a6 a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv) (ricciFlowA3 k a4' a5' a6' hb1 hb2 hb3 hb4)
        (ricciFlowA3 k a4 a5 a6 h1 h2 h3 h4) ↔
      lamBar1 * lamBar2 = lam1 * lam2 ∧ lamBar3 = lam3 := by
  rw [quasiConvergesTo_ricciFlowA3_iff k a4 a5 a6 a4' a5' a6' h1 h2 h3 h4 hb1 hb2 hb3 hb4]
  dsimp only
  set w := ricciFlowWeightsA3 k h1 h2 h3 h4; set wBar := ricciFlowWeightsA3 k hb1 hb2 hb3 hb4
  set m := Real.sqrt (lam1 * lam2); set mBar := Real.sqrt (lamBar1 * lamBar2)
  set a := a4 - a4'; set b := a5 - a5'; set c := a6 - a6'
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2)
  obtain ⟨ht1, ht2, ht3, hClim, hCBar_lim⟩ := a3_diag_limits k h1 h2 h3 h4 hb1 hb2 hb3 hb4
  obtain ⟨hAlim, hBlim⟩ := ricciFlowWeightsA3_tendsto_AB k h1 h2 h3 h4
  obtain ⟨hABar_lim, hBBar_lim⟩ := ricciFlowWeightsA3_tendsto_AB k hb1 hb2 hb3 hb4
  obtain ⟨hDdiv, hDtop⟩ := ricciFlowWeightsA3_tendsto_D_ne k h1 h2 h3 h4 hk
  obtain ⟨hDBar_div, _⟩ := ricciFlowWeightsA3_tendsto_D_ne k hb1 hb2 hb3 hb4 hk
  have ht4 : Tendsto (fun t ↦ 2 * (wBar.1 t * a) ^ 2 / (w.1 t * w.2.2.2 t)) atTop (𝓝 0) :=
    (tendsto_const_nhds.mul ((hABar_lim.mul tendsto_const_nhds).pow 2)).div_atTop
      (hAlim.pos_mul_atTop hm hDtop)
  have ht5 : Tendsto (fun t ↦ 2 * (wBar.2.1 t * b) ^ 2 / (w.2.1 t * w.2.2.2 t)) atTop (𝓝 0) :=
    (tendsto_const_nhds.mul ((hBBar_lim.mul tendsto_const_nhds).pow 2)).div_atTop
      (hBlim.pos_mul_atTop hm hDtop)
  have ht6 : Tendsto (fun t ↦ 2 * (wBar.2.2.1 t * c) ^ 2 / (w.2.2.1 t * w.2.2.2 t)) atTop (𝓝 0) :=
    (tendsto_const_nhds.mul ((hCBar_lim.mul tendsto_const_nhds).pow 2)).div_atTop
      (hClim.pos_mul_atTop h3 hDtop)
  have hDBar_over_D : Tendsto (fun t ↦ wBar.2.2.2 t / w.2.2.2 t) atTop (𝓝 1) := by
    have hk2 : 12 * k ^ 2 ≠ 0 := by positivity
    refine (div_self hk2 ▸ hDBar_div.div hDdiv hk2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop (-(ricciFlowHorizonA3 k h1 h2 h3 h4))] with t ht0 htδ
    dsimp only [Pi.div_apply, w, wBar]
    field_simp [ht0.ne', (ricciFlowWeightsA3_pos k h1 h2 h3 h4 t htδ).2.2.2.ne']
  have ht7 : Tendsto (fun t ↦ ((a ^ 2 * wBar.1 t + b ^ 2 * wBar.2.1 t +
      c ^ 2 * wBar.2.2.1 t + wBar.2.2.2 t - w.2.2.2 t) / w.2.2.2 t) ^ 2) atTop (𝓝 0) := by
    have hq := ((((((tendsto_const_nhds (x := a ^ 2)).mul hABar_lim).add
      ((tendsto_const_nhds (x := b ^ 2)).mul hBBar_lim)).add
      ((tendsto_const_nhds (x := c ^ 2)).mul hCBar_lim)).div_atTop hDtop).add
      (hDBar_over_D.sub (tendsto_const_nhds (x := (1 : ℝ)))))
    rw [sub_self, add_zero] at hq
    refine (hq.congr' ?_).pow 2 |>.trans (by simp)
    filter_upwards [eventually_gt_atTop (-(ricciFlowHorizonA3 k h1 h2 h3 h4))] with t ht
    dsimp only [w, wBar]
    field_simp [(ricciFlowWeightsA3_pos k h1 h2 h3 h4 t ht).2.2.2.ne']; ring
  have htot := ((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7)
  constructor
  · intro hsum
    obtain ⟨hsq1, hsq3, -, -, -, -⟩ := a3_sum7_zero (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      le_rfl le_rfl le_rfl le_rfl (tendsto_nhds_unique htot hsum)
    exact ⟨a3_prod_of_sqrt_eq (mul_pos hb1 hb2) (mul_pos h1 h2) (a3_sq_div_eq hm hsq1),
      a3_sq_div_eq h3 hsq3⟩
  · rintro ⟨hprod, rfl⟩; simpa [mBar, m, hprod] using htot

/-- **Lemma 4.1 (`A3`, `k ≠ 0`, `main.tex:313`)**: within a fixed frame `α = frameA3 k a4 a5 a6`
and for `k ≠ 0`, `[g]_α` is a `2`-parameter family characterized by
`lamBar1 * lamBar2 = lam1 * lam2 ∧ lamBar3 = lam3`. -/
theorem lemma_4_1_A3 {k : ℝ} (hk : k ≠ 0) (a4 a5 a6 : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv) (ricciFlowA3 k a4 a5 a6 hb1 hb2 hb3 hb4)
        (ricciFlowA3 k a4 a5 a6 h1 h2 h3 h4) ↔
      lamBar1 * lamBar2 = lam1 * lam2 ∧ lamBar3 = lam3 :=
  theorem_4_2_A3 hk a4 a5 a6 a4 a5 a6 h1 h2 h3 h4 hb1 hb2 hb3 hb4

/-- **Section 4, `k = 0` boundary case (two-frame classification when `k = 0`)**:
when `k = 0`, `D(t)` converges to the finite limit `asympDA3 lam1 lam2 lam4`, forcing full
frame rigidity `a4' = a4 ∧ a5' = a5 ∧ a6' = a6` in addition to `lamBar1 * lamBar2 = lam1 * lam2`,
`lamBar3 = lam3`, and `asympDA3 lamBar1 lamBar2 lamBar4 = asympDA3 lam1 lam2 lam4`. -/
theorem a3_k_zero_twoFrames_iff (a4 a5 a6 a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv) (ricciFlowA3 0 a4' a5' a6' hb1 hb2 hb3 hb4)
        (ricciFlowA3 0 a4 a5 a6 h1 h2 h3 h4) ↔
      a4' = a4 ∧ a5' = a5 ∧ a6' = a6 ∧
        lamBar1 * lamBar2 = lam1 * lam2 ∧ lamBar3 = lam3 ∧
        asympDA3 lamBar1 lamBar2 lamBar4 = asympDA3 lam1 lam2 lam4 := by
  rw [quasiConvergesTo_ricciFlowA3_iff 0 a4 a5 a6 a4' a5' a6' h1 h2 h3 h4 hb1 hb2 hb3 hb4]
  dsimp only
  set w := ricciFlowWeightsA3 0 h1 h2 h3 h4; set wBar := ricciFlowWeightsA3 0 hb1 hb2 hb3 hb4
  set m := Real.sqrt (lam1 * lam2); set mBar := Real.sqrt (lamBar1 * lamBar2)
  set Dinf := asympDA3 lam1 lam2 lam4; set DBar_inf := asympDA3 lamBar1 lamBar2 lamBar4
  set a := a4 - a4'; set b := a5 - a5'; set c := a6 - a6'
  have hm := Real.sqrt_pos.mpr (mul_pos h1 h2); have hDinf := asympDA3_pos h1 h2 h4
  have hmBar := Real.sqrt_pos.mpr (mul_pos hb1 hb2)
  obtain ⟨ht1, ht2, ht3, hClim, hCBar_lim⟩ := a3_diag_limits 0 h1 h2 h3 h4 hb1 hb2 hb3 hb4
  obtain ⟨hAlim, hBlim⟩ := ricciFlowWeightsA3_tendsto_AB 0 h1 h2 h3 h4
  obtain ⟨hABar_lim, hBBar_lim⟩ := ricciFlowWeightsA3_tendsto_AB 0 hb1 hb2 hb3 hb4
  have hDlim := ricciFlowWeightsA3_tendsto_D_zero h1 h2 h3 h4
  have hDBar_lim := ricciFlowWeightsA3_tendsto_D_zero hb1 hb2 hb3 hb4
  have ht4 := a3_tendsto_cross (x := a) hABar_lim hAlim hDlim hm.ne' hDinf.ne'
  have ht5 := a3_tendsto_cross (x := b) hBBar_lim hBlim hDlim hm.ne' hDinf.ne'
  have ht6 := a3_tendsto_cross (x := c) hCBar_lim hClim hDlim h3.ne' hDinf.ne'
  have ht7 : Tendsto (fun t ↦ ((a ^ 2 * wBar.1 t + b ^ 2 * wBar.2.1 t +
      c ^ 2 * wBar.2.2.1 t + wBar.2.2.2 t - w.2.2.2 t) / w.2.2.2 t) ^ 2) atTop
      (𝓝 (((a ^ 2 * mBar + b ^ 2 * mBar + c ^ 2 * lamBar3 + DBar_inf - Dinf) / Dinf) ^ 2)) :=
    (((((((tendsto_const_nhds.mul hABar_lim).add (tendsto_const_nhds.mul hBBar_lim)).add
      (tendsto_const_nhds.mul hCBar_lim)).add hDBar_lim).sub hDlim).div
      hDlim hDinf.ne').pow 2)
  have htot := ((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7)
  constructor
  · intro hsum
    obtain ⟨hsq1, hsq3, hd0, he0, hf0, hsq7⟩ := a3_sum7_zero (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (by positivity) (by positivity) (by positivity) (sq_nonneg _)
      (tendsto_nhds_unique htot hsum)
    have hz : ∀ {p q r x : ℝ}, 0 < p → 0 < q → 0 < r → 2 * (p * x) ^ 2 / (q * r) = 0 →
        x = 0 := fun hp hq hr h0 ↦
      (mul_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
        (mul_ne_zero hq.ne' hr.ne'))).resolve_left two_ne_zero))).resolve_left hp.ne'
    have ha0 := hz hmBar hm hDinf hd0; have hb0 := hz hmBar hm hDinf he0
    have hc0 := hz hb3 h3 hDinf hf0
    rw [ha0, hb0, hc0] at hsq7
    have h4_eq : DBar_inf = Dinf := by
      linarith [(div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq7)).resolve_right hDinf.ne']
    dsimp [a, b, c] at ha0 hb0 hc0
    exact ⟨by linarith, by linarith, by linarith,
      a3_prod_of_sqrt_eq (mul_pos hb1 hb2) (mul_pos h1 h2) (a3_sq_div_eq hm hsq1),
      a3_sq_div_eq h3 hsq3, h4_eq⟩
  · rintro ⟨rfl, rfl, rfl, hprod, rfl, h4eq⟩
    simpa [a, b, c, mBar, m, hprod, h4eq] using htot

/-- **Section 4, `k = 0` boundary case (sharp repaired classification when `k = 0`)**:
`[g]_α` is a `1`-parameter family characterized by `lamBar1 * lamBar2 = lam1 * lam2`,
`lamBar3 = lam3`, and `asympDA3 lamBar1 lamBar2 lamBar4 = asympDA3 lam1 lam2 lam4`. -/
theorem a3_k_zero_classification (a4 a5 a6 : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv) (ricciFlowA3 0 a4 a5 a6 hb1 hb2 hb3 hb4)
        (ricciFlowA3 0 a4 a5 a6 h1 h2 h3 h4) ↔
      lamBar1 * lamBar2 = lam1 * lam2 ∧ lamBar3 = lam3 ∧
        asympDA3 lamBar1 lamBar2 lamBar4 = asympDA3 lam1 lam2 lam4 := by
  simpa using a3_k_zero_twoFrames_iff a4 a5 a6 a4 a5 a6 h1 h2 h3 h4 hb1 hb2 hb3 hb4

/-- **Section 4, `k = 0` boundary case (counterexample for Lemma 4.1 when `k = 0`,
`main.tex:313–322`)**: when `k = 0`, the constant flows `ricciFlowA3 0 0 0 0` with initial
weights `(1, 1, 1, 1)` and `(1, 1, 1, 2)` satisfy `1 * 1 = 1 * 1` and `1 = 1`, yet
`asympDA3 1 1 2 = 2 ≠ 1`, so `¬ QuasiConvergesTo gBar g`. -/
theorem a3_k_zero_counterexample :
    (1 : ℝ) * 1 = 1 * 1 ∧ (1 : ℝ) = 1 ∧
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowA3 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one) (Set.Ici 0) ∧
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowA3 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_two) (Set.Ici 0) ∧
    ¬ QuasiConvergesTo (I := I4Solv)
      (ricciFlowA3 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_two)
      (ricciFlowA3 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one) := by
  refine ⟨rfl, rfl,
    isSmoothRicciFlowOn_ricciFlowA3 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one,
    isSmoothRicciFlowOn_ricciFlowA3 0 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_two,
    fun hqc ↦ ?_⟩
  rw [a3_k_zero_classification 0 0 0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_two] at hqc
  have h4eq := hqc.2.2; dsimp [asympDA3] at h4eq; norm_num at h4eq

end ClassA3

end Papers.arxiv_1501_00793

end
