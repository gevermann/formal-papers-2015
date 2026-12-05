module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Indranil Roy, Haradhan
   Kundu, "On super generalized recurrent manifolds", arXiv:1504.02535 (v1),
   https://arxiv.org/abs/1504.02535. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_02535.ExampleDomain
public import Papers.arxiv_1504_02535.BianchiIdentities
public import Papers.arxiv_1504_02535.CurvatureRelations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Example 1 Curvature Structures and Notes #3/#4 Witnesses (`arXiv:1504.02535v1`, Section 4)

Formalization of geometric properties of Example 1 (`example1Domain`, `example1Metric`,
`main.tex:395–470`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Explicit `1`-parameter family of associated `1`-forms `(example1Pi Θ₁, example1Phi Θ₁,
  example1Psi Θ₁, Θ₁)` witnessing `IsSGKWith` globally (`example1_isSGKWith`) and non-uniqueness
  (`example1_nonunique_associated_forms`).
- Properness at `example1Witness`: `example1_not_isRecurrent`, `example1_not_isHGK`, and
  `example1_not_isWGK`.
- Proper Roter type (`example1_isProperRoterTypeWith`), Ricci generalized recurrency (`S-GK_4`,
  `example1_isRicciGeneralizedRecurrentWith`), failure of Ricci recurrency
  (`example1_not_isRicciRecurrent`), and semisymmetry `R · R = 0` (`example1_isSemisymmetric`).
- Counterexamples to the printed Eq. `(3.5)` (`eq35_printed_false_on_example1`) and to the
  printed `2(n - 2)` denominator in Theorem 3.7(iv) (`th38_iv_printed_false_on_example1`).
  See `ExampleCurvatureWitnesses` for `C`/`W`/`K`/`P`-`SGK_4` properties and Formalization Notes
  #5/#6.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti
  TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

section Example1Properties

local notation "eD" => example1Domain
local notation "gEx" => example1Metric
local notation "cv" => coordVec example1Domain

private theorem cmd_coord (i : Fin 4) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x : eD ↦ x.1 i) :=
  (EuclideanSpace.proj i).contDiff.contMDiff.comp (contMDiff_subtype_val (I := 𝓡 4) (U := eD))

private theorem cmd_sum_coords (i j : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x : eD ↦ x.1 i + x.1 j) :=
  (cmd_coord i).add (cmd_coord j)

private theorem sum_coords_ne_zero (x : eD) (i j : Fin 4) : x.1 i + x.1 j ≠ 0 :=
  (add_pos (example1Domain_coord_pos x i) (example1Domain_coord_pos x j)).ne'

private theorem cmd_form_comp (η : SmoothForm (𝓡 4) eD ℝ 1) (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x : eD ↦ η.1 x ![cv i x]) := by
  have heq : (fun x : eD ↦ η.1 x ![cv i x]) =
      fun x ↦ evalCovTensor0 (oneFormToTensor0 η x) (fun _ ↦ cv i x) := funext fun x ↦ by
    rw [evalCovTensor0_oneFormToTensor0]
  rw [heq]
  exact ((isSmoothTensorField0_iff_eval (oneFormToTensor0 η)).mp
    (isSmoothTensorField0_oneFormToTensor0 η) (fun _ ↦ cv i) fun _ ↦ contMDiff_coordVec eD i)

private def exQ (x : eD) : ℝ :=
  x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3) + (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2

private theorem cmd_exQ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ exQ :=
  ((((cmd_coord 0).pow 2).mul ((cmd_coord 1).pow 2)).mul (cmd_sum_coords 2 3)).add
    (((cmd_sum_coords 0 1).mul ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2))

private theorem exQ_ne_zero (x : eD) : exQ x ≠ 0 := by
  have h0 := example1Domain_coord_pos x 0; have h1 := example1Domain_coord_pos x 1
  have h2 := example1Domain_coord_pos x 2; have h3 := example1Domain_coord_pos x 3
  exact (by dsimp only [exQ]; positivity : 0 < exQ x).ne'

private theorem exPoly_eq_denom_mul_exQ (x : eD) :
    example1Poly x.1 = example1Denom x.1 * exQ x :=
  example1Poly_eq x.1

private theorem exWeights_simp (x : eD) :
    example1Weights 0 x = x.1 1 ∧ example1Weights 1 x = x.1 0 ∧
      example1Weights 2 x = x.1 3 ∧ example1Weights 3 x = x.1 2 := by
  simp only [example1Weights_apply]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private theorem cmd_exDenom :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x : eD ↦ example1Denom x.1) := by
  simp_rw [example1Denom_def]
  exact ((((cmd_coord 0).pow 2).mul ((cmd_coord 1).pow 2)).mul (cmd_sum_coords 2 3)).sub
    (((cmd_sum_coords 0 1).mul ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2))

private theorem cmd_exPoly : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x : eD ↦ example1Poly x.1) := by
  have h : (fun x : eD ↦ example1Poly x.1) = (fun x ↦ example1Denom x.1) * exQ := funext fun x ↦ by
    rw [example1Poly_eq]; rfl
  rw [h]; exact cmd_exDenom.mul cmd_exQ

private theorem exPoly_ne_zero (x : eD) : example1Poly x.1 ≠ 0 :=
  ((mem_example1Domain x.1).mp x.2).2.ne'

/-- Coordinate components of `example1Pi Θ₁` (`main.tex:399–408`). -/
def example1PiCoord (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) (i : Fin 4)
    (x : example1Domain) : ℝ :=
  let ti := Θ₁.1 x ![cv i x]
  let ed := example1Denom x.1
  let dPi := (x.1 0 + x.1 1) * (x.1 2 + x.1 3) * exQ x
  match i with
  | 0 => (-8 * ti * ed ^ 2 -
      x.1 0 * x.1 1 ^ 2 * (x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3) ^ 2) / dPi
  | 1 => (-8 * ti * ed ^ 2 -
      x.1 0 ^ 2 * x.1 1 * (2 * x.1 0 + x.1 1) * (x.1 2 + x.1 3) ^ 2) / dPi
  | 2 => (-8 * ti * ed ^ 2 -
      (x.1 0 + x.1 1) ^ 2 * x.1 2 * x.1 3 ^ 2 * (x.1 2 + 2 * x.1 3)) / dPi
  | 3 => (-8 * ti * ed ^ 2 -
      (x.1 0 + x.1 1) ^ 2 * x.1 2 ^ 2 * x.1 3 * (2 * x.1 2 + x.1 3)) / dPi

private theorem cmd_piCoord (Θ₁ : SmoothForm (𝓡 4) eD ℝ 1) (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (example1PiCoord Θ₁ i) := by
  have hd : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun x : eD ↦ (x.1 0 + x.1 1) * (x.1 2 + x.1 3) * exQ x) :=
    ((cmd_sum_coords 0 1).mul (cmd_sum_coords 2 3)).mul cmd_exQ
  have hdnz (x : eD) : (x.1 0 + x.1 1) * (x.1 2 + x.1 3) * exQ x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sum_coords_ne_zero x 0 1) (sum_coords_ne_zero x 2 3)) (exQ_ne_zero x)
  fin_cases i <;> dsimp only [example1PiCoord]
  · exact (((((contMDiff_const (c := (-8 : ℝ))).mul (cmd_form_comp Θ₁ 0)).mul
      (cmd_exDenom.pow 2))).sub ((((cmd_coord 0).mul ((cmd_coord 1).pow 2)).mul
        ((cmd_coord 0).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 1)))).mul
          ((cmd_sum_coords 2 3).pow 2))).div₀ hd hdnz
  · exact (((((contMDiff_const (c := (-8 : ℝ))).mul (cmd_form_comp Θ₁ 1)).mul
      (cmd_exDenom.pow 2))).sub (((((cmd_coord 0).pow 2).mul (cmd_coord 1)).mul
        (((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 0)).add (cmd_coord 1))).mul
          ((cmd_sum_coords 2 3).pow 2))).div₀ hd hdnz
  · exact (((((contMDiff_const (c := (-8 : ℝ))).mul (cmd_form_comp Θ₁ 2)).mul
      (cmd_exDenom.pow 2))).sub (((((cmd_sum_coords 0 1).pow 2).mul (cmd_coord 2)).mul
        ((cmd_coord 3).pow 2)).mul ((cmd_coord 2).add
          ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 3))))).div₀ hd hdnz
  · exact (((((contMDiff_const (c := (-8 : ℝ))).mul (cmd_form_comp Θ₁ 3)).mul
      (cmd_exDenom.pow 2))).sub (((((cmd_sum_coords 0 1).pow 2).mul ((cmd_coord 2).pow 2)).mul
        (cmd_coord 3)).mul (((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 2)).add
          (cmd_coord 3)))).div₀ hd hdnz

/-- Associated `1`-form `Π(Θ)` of Example 1 (`main.tex:399–408`). -/
def example1Pi (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    SmoothForm (𝓡 4) example1Domain ℝ 1 :=
  mkOneFormOfCoords example1Domain (example1PiCoord Θ₁) (cmd_piCoord Θ₁)

@[simp]
theorem example1Pi_apply_coordVec (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1)
    (x : example1Domain) (i : Fin 4) :
    (example1Pi Θ₁).1 x ![coordVec example1Domain i x] = example1PiCoord Θ₁ i x :=
  mkOneFormOfCoords_apply_coordVec example1Domain (example1PiCoord Θ₁) (cmd_piCoord Θ₁) x i

/-- Coordinate components of `example1Phi Θ₁` (`main.tex:410–420`, Lee-sign adjusted). -/
def example1PhiCoord (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) (i : Fin 4)
    (x : example1Domain) : ℝ :=
  let ti := Θ₁.1 x ![cv i x]
  let ed := example1Denom x.1
  match i with
  | 0 => (2 * x.1 0 * x.1 1 ^ 2 * x.1 2 ^ 2 * x.1 3 ^ 2 *
      ((8 * ti * x.1 0) / (x.1 2 + x.1 3) + (x.1 0 + 2 * x.1 1) / ed)) / (x.1 0 + x.1 1)
  | 1 => (2 * x.1 0 ^ 2 * x.1 1 * x.1 2 ^ 2 * x.1 3 ^ 2 *
      ((8 * ti * x.1 1) / (x.1 2 + x.1 3) + (2 * x.1 0 + x.1 1) / ed)) / (x.1 0 + x.1 1)
  | 2 => (2 * x.1 0 ^ 2 * x.1 1 ^ 2 * x.1 2 * x.1 3 ^ 2 *
      ((8 * ti * x.1 2) / (x.1 0 + x.1 1) - (x.1 2 + 2 * x.1 3) / ed)) / (x.1 2 + x.1 3)
  | 3 => (2 * x.1 0 ^ 2 * x.1 1 ^ 2 * x.1 2 ^ 2 * x.1 3 *
      ((8 * ti * x.1 3) / (x.1 0 + x.1 1) - (2 * x.1 2 + x.1 3) / ed)) / (x.1 2 + x.1 3)

private theorem cmd_phiCoord (Θ₁ : SmoothForm (𝓡 4) eD ℝ 1) (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (example1PhiCoord Θ₁ i) := by
  fin_cases i <;> dsimp only [example1PhiCoord]
  · exact (((((((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 0)).mul
      ((cmd_coord 1).pow 2)).mul ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2)).mul
        (((((contMDiff_const (c := (8 : ℝ))).mul (cmd_form_comp Θ₁ 0)).mul (cmd_coord 0)).div₀
          (cmd_sum_coords 2 3) (fun x ↦ sum_coords_ne_zero x 2 3)).add
            (((cmd_coord 0).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 1))).div₀
              cmd_exDenom example1Denom_ne_zero)))).div₀ (cmd_sum_coords 0 1)
                (fun x ↦ sum_coords_ne_zero x 0 1)
  · exact (((((((contMDiff_const (c := (2 : ℝ))).mul ((cmd_coord 0).pow 2)).mul
      (cmd_coord 1)).mul ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2)).mul
        (((((contMDiff_const (c := (8 : ℝ))).mul (cmd_form_comp Θ₁ 1)).mul (cmd_coord 1)).div₀
          (cmd_sum_coords 2 3) (fun x ↦ sum_coords_ne_zero x 2 3)).add
            ((((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 0)).add (cmd_coord 1)).div₀
              cmd_exDenom example1Denom_ne_zero)))).div₀ (cmd_sum_coords 0 1)
                (fun x ↦ sum_coords_ne_zero x 0 1)
  · exact (((((((contMDiff_const (c := (2 : ℝ))).mul ((cmd_coord 0).pow 2)).mul
      ((cmd_coord 1).pow 2)).mul (cmd_coord 2)).mul ((cmd_coord 3).pow 2)).mul
        (((((contMDiff_const (c := (8 : ℝ))).mul (cmd_form_comp Θ₁ 2)).mul (cmd_coord 2)).div₀
          (cmd_sum_coords 0 1) (fun x ↦ sum_coords_ne_zero x 0 1)).sub
            (((cmd_coord 2).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 3))).div₀
              cmd_exDenom example1Denom_ne_zero)))).div₀ (cmd_sum_coords 2 3)
                (fun x ↦ sum_coords_ne_zero x 2 3)
  · exact (((((((contMDiff_const (c := (2 : ℝ))).mul ((cmd_coord 0).pow 2)).mul
      ((cmd_coord 1).pow 2)).mul ((cmd_coord 2).pow 2)).mul (cmd_coord 3)).mul
        (((((contMDiff_const (c := (8 : ℝ))).mul (cmd_form_comp Θ₁ 3)).mul (cmd_coord 3)).div₀
          (cmd_sum_coords 0 1) (fun x ↦ sum_coords_ne_zero x 0 1)).sub
            ((((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 2)).add (cmd_coord 3)).div₀
              cmd_exDenom example1Denom_ne_zero)))).div₀ (cmd_sum_coords 2 3)
                (fun x ↦ sum_coords_ne_zero x 2 3)

/-- Associated `1`-form `Φ(Θ)` of Example 1 (`main.tex:410–420`, Lee-sign adjusted). -/
def example1Phi (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    SmoothForm (𝓡 4) example1Domain ℝ 1 :=
  mkOneFormOfCoords example1Domain (example1PhiCoord Θ₁) (cmd_phiCoord Θ₁)

@[simp]
theorem example1Phi_apply_coordVec (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1)
    (x : example1Domain) (i : Fin 4) :
    (example1Phi Θ₁).1 x ![coordVec example1Domain i x] = example1PhiCoord Θ₁ i x :=
  mkOneFormOfCoords_apply_coordVec example1Domain (example1PhiCoord Θ₁) (cmd_phiCoord Θ₁) x i

/-- Coordinate components of `example1Psi Θ₁` (`main.tex:422–432`). -/
def example1PsiCoord (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) (i : Fin 4)
    (x : example1Domain) : ℝ :=
  let ti := Θ₁.1 x ![cv i x]
  let ed := example1Denom x.1
  let poly := example1Poly x.1
  match i with
  | 0 => (x.1 0 * (x.1 1 * x.1 2 * x.1 3) ^ 2 *
      ((-16 : ℝ) * ti * x.1 0 * ed - (x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3))) / poly
  | 1 => (x.1 1 * (x.1 0 * x.1 2 * x.1 3) ^ 2 *
      ((-16 : ℝ) * ti * x.1 1 * ed - (2 * x.1 0 + x.1 1) * (x.1 2 + x.1 3))) / poly
  | 2 => (x.1 2 * (x.1 0 * x.1 1 * x.1 3) ^ 2 *
      ((-16 : ℝ) * ti * x.1 2 * ed + (x.1 0 + x.1 1) * (x.1 2 + 2 * x.1 3))) / poly
  | 3 => (x.1 3 * (x.1 0 * x.1 1 * x.1 2) ^ 2 *
      ((-16 : ℝ) * ti * x.1 3 * ed + (x.1 0 + x.1 1) * (2 * x.1 2 + x.1 3))) / poly

private theorem cmd_psiCoord (Θ₁ : SmoothForm (𝓡 4) eD ℝ 1) (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (example1PsiCoord Θ₁ i) := by
  fin_cases i <;> dsimp only [example1PsiCoord]
  · exact (((cmd_coord 0).mul ((((cmd_coord 1).mul (cmd_coord 2)).mul (cmd_coord 3)).pow 2)).mul
      ((((((contMDiff_const (c := (-16 : ℝ))).mul (cmd_form_comp Θ₁ 0)).mul (cmd_coord 0)).mul
        cmd_exDenom).sub (((cmd_coord 0).add ((contMDiff_const (c := (2 : ℝ))).mul
          (cmd_coord 1))).mul (cmd_sum_coords 2 3))))).div₀ cmd_exPoly exPoly_ne_zero
  · exact (((cmd_coord 1).mul ((((cmd_coord 0).mul (cmd_coord 2)).mul (cmd_coord 3)).pow 2)).mul
      ((((((contMDiff_const (c := (-16 : ℝ))).mul (cmd_form_comp Θ₁ 1)).mul (cmd_coord 1)).mul
        cmd_exDenom).sub ((((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 0)).add
          (cmd_coord 1)).mul (cmd_sum_coords 2 3))))).div₀ cmd_exPoly exPoly_ne_zero
  · exact (((cmd_coord 2).mul ((((cmd_coord 0).mul (cmd_coord 1)).mul (cmd_coord 3)).pow 2)).mul
      ((((((contMDiff_const (c := (-16 : ℝ))).mul (cmd_form_comp Θ₁ 2)).mul (cmd_coord 2)).mul
        cmd_exDenom).add ((cmd_sum_coords 0 1).mul ((cmd_coord 2).add
          ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 3))))))).div₀ cmd_exPoly exPoly_ne_zero
  · exact (((cmd_coord 3).mul ((((cmd_coord 0).mul (cmd_coord 1)).mul (cmd_coord 2)).pow 2)).mul
      ((((((contMDiff_const (c := (-16 : ℝ))).mul (cmd_form_comp Θ₁ 3)).mul (cmd_coord 3)).mul
        cmd_exDenom).add ((cmd_sum_coords 0 1).mul (((contMDiff_const (c := (2 : ℝ))).mul
          (cmd_coord 2)).add (cmd_coord 3)))))).div₀ cmd_exPoly exPoly_ne_zero

/-- Associated `1`-form `Ψ(Θ)` of Example 1 (`main.tex:422–432`). -/
def example1Psi (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    SmoothForm (𝓡 4) example1Domain ℝ 1 :=
  mkOneFormOfCoords example1Domain (example1PsiCoord Θ₁) (cmd_psiCoord Θ₁)

@[simp]
theorem example1Psi_apply_coordVec (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1)
    (x : example1Domain) (i : Fin 4) :
    (example1Psi Θ₁).1 x ![coordVec example1Domain i x] = example1PsiCoord Θ₁ i x :=
  mkOneFormOfCoords_apply_coordVec example1Domain (example1PsiCoord Θ₁) (cmd_psiCoord Θ₁) x i


private theorem ex_dR_swap01 (x : eD) (a b c d e : Fin 4) :
    evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv b x, cv a x, cv c x, cv d x, cv e x] =
      -evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x, cv e x] := by
  rw [evalCovTensor0_covDerivField_riemannField_example1,
    evalCovTensor0_covDerivField_riemannField_example1]
  by_cases h01 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hc : (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
      · simp [hc]
    · by_cases hc : (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
      · simp [hc]
  · by_cases h23 : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
    · rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hc : (c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)
        · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
        · simp [hc]
      · by_cases hc : (c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)
        · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
        · simp [hc]
    · have h01' : ¬((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 0)) := fun h ↦ h01 (by tauto)
      have h23' : ¬((b = 2 ∧ a = 3) ∨ (b = 3 ∧ a = 2)) := fun h ↦ h23 (by tauto)
      simp [h01, h23, h01', h23']

private theorem ex_dR_swap23 (x : eD) (a b c d e : Fin 4) :
    evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv a x, cv b x, cv d x, cv c x, cv e x] =
      -evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x, cv e x] := by
  rw [evalCovTensor0_covDerivField_riemannField_example1,
    evalCovTensor0_covDerivField_riemannField_example1]
  by_cases ha01 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  · rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      by_cases hc : (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
    · have hc' : ¬((d = 0 ∧ c = 1) ∨ (d = 1 ∧ c = 0)) := fun h ↦ hc (by tauto)
      simp [hc, hc']
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
    · have hc' : ¬((d = 0 ∧ c = 1) ∨ (d = 1 ∧ c = 0)) := fun h ↦ hc (by tauto)
      simp [hc, hc']
  · by_cases ha23 : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
    · rcases ha23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        by_cases hc : (c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
      · have hc' : ¬((d = 2 ∧ c = 3) ∨ (d = 3 ∧ c = 2)) := fun h ↦ hc (by tauto)
        simp [hc, hc']
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> ring
      · have hc' : ¬((d = 2 ∧ c = 3) ∨ (d = 3 ∧ c = 2)) := fun h ↦ hc (by tauto)
        simp [hc, hc']
    · simp [ha01, ha23]

private theorem ex_kn_swap01 (x : eD) (a b c d : Fin 4) :
    evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
        ![cv b x, cv a x, cv c x, cv d x] =
      -evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x] ∧
    evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
        ![cv b x, cv a x, cv c x, cv d x] =
      -evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x] ∧
    evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
        ![cv b x, cv a x, cv c x, cv d x] =
      -evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x] := by
  have hbd : (b = d ∧ a = c) ↔ (a = c ∧ b = d) := and_comm
  have hbc : (b = c ∧ a = d) ↔ (a = d ∧ b = c) := and_comm
  refine ⟨?_, ?_, ?_⟩
  · rw [evalCovTensor0_kulkarniNomizu_metric_metric_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1]
    simp only [hbd, hbc]; split_ifs <;> ring
  · rw [evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1]
    dsimp only; simp only [hbd, hbc]; split_ifs <;> ring
  · rw [evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_ricci_ricci_example1]
    dsimp only; simp only [hbd, hbc]; split_ifs <;> ring

private theorem ex_kn_swap23 (x : eD) (a b c d : Fin 4) :
    evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
        ![cv a x, cv b x, cv d x, cv c x] =
      -evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x] ∧
    evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
        ![cv a x, cv b x, cv d x, cv c x] =
      -evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x] ∧
    evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
        ![cv a x, cv b x, cv d x, cv c x] =
      -evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evalCovTensor0_kulkarniNomizu_metric_metric_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1]
    split_ifs <;> ring
  · rw [evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1]
    dsimp only; split_ifs <;> ring
  · rw [evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_ricci_ricci_example1]
    dsimp only; split_ifs <;> ring

private theorem ex_sgk_pt_intra (Θ₁ : SmoothForm (𝓡 4) eD ℝ 1) (x : eD) {a b : Fin 4}
    (hab : (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)) (e : Fin 4) :
    evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv a x, cv b x, cv a x, cv b x, cv e x] =
      (example1Pi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (riemannField gEx x) ![cv a x, cv b x, cv a x, cv b x] +
        (example1Phi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] +
        (example1Psi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] +
        Θ₁.1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] := by
  have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
  have hs01 := sum_coords_ne_zero x 0 1; have hs23 := sum_coords_ne_zero x 2 3
  have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
  have hq : exQ x ≠ 0 := exQ_ne_zero x
  rw [evalCovTensor0_covDerivField_riemannField_example1, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
    evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
    evalCovTensor0_kulkarniNomizu_metric_metric_example1,
    example1Pi_apply_coordVec, example1Phi_apply_coordVec, example1Psi_apply_coordVec]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with
      rfl | rfl | rfl | rfl <;>
    (norm_num;
      simp only [example1PiCoord, example1PhiCoord, example1PsiCoord, exWeights_simp,
        exPoly_eq_denom_mul_exQ];
      field_simp [hx 0, hx 1, hx 2, hx 3, hs01, hs23, hed, hq];
      simp only [example1Denom_def, exQ];
      ring)

private theorem ex_sgk_pt_cross (Θ₁ : SmoothForm (𝓡 4) eD ℝ 1) (x : eD) {a b : Fin 4}
    (ha : a = 0 ∨ a = 1) (hb : b = 2 ∨ b = 3) (e : Fin 4) :
    evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv a x, cv b x, cv a x, cv b x, cv e x] =
      (example1Pi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (riemannField gEx x) ![cv a x, cv b x, cv a x, cv b x] +
        (example1Phi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] +
        (example1Psi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] +
        Θ₁.1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] := by
  have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
  have hs01 := sum_coords_ne_zero x 0 1; have hs23 := sum_coords_ne_zero x 2 3
  have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
  have hq : exQ x ≠ 0 := exQ_ne_zero x
  rw [evalCovTensor0_covDerivField_riemannField_example1, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
    evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
    evalCovTensor0_kulkarniNomizu_metric_metric_example1,
    example1Phi_apply_coordVec, example1Psi_apply_coordVec]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with
      rfl | rfl | rfl | rfl <;>
    (norm_num;
      simp only [example1PhiCoord, example1PsiCoord, exWeights_simp,
        exPoly_eq_denom_mul_exQ];
      field_simp [hx 0, hx 1, hx 2, hx 3, hs01, hs23, hed, hq];
      simp only [example1Denom_def, exQ];
      ring)

private theorem ex_sgk_pt_diag_lt (Θ₁ : SmoothForm (𝓡 4) eD ℝ 1) (x : eD) {a b : Fin 4}
    (hab : a < b) (e : Fin 4) :
    evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv a x, cv b x, cv a x, cv b x, cv e x] =
      (example1Pi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (riemannField gEx x) ![cv a x, cv b x, cv a x, cv b x] +
        (example1Phi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] +
        (example1Psi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] +
        Θ₁.1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
            ![cv a x, cv b x, cv a x, cv b x] := by
  rcases (by fin_cases a <;> fin_cases b <;> simp at hab ⊢ :
      (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ ((a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3))) with
    h | h | ⟨ha, hb⟩
  · exact ex_sgk_pt_intra Θ₁ x (Or.inl h) e
  · exact ex_sgk_pt_intra Θ₁ x (Or.inr h) e
  · exact ex_sgk_pt_cross Θ₁ x ha hb e

private theorem ex_sgk_pt_eq (Θ₁ : SmoothForm (𝓡 4) eD ℝ 1) (x : eD) (a b c d e : Fin 4) :
    evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
        ![cv a x, cv b x, cv c x, cv d x, cv e x] =
      (example1Pi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (riemannField gEx x) ![cv a x, cv b x, cv c x, cv d x] +
        (example1Phi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv c x, cv d x] +
        (example1Psi Θ₁).1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x)
            ![cv a x, cv b x, cv c x, cv d x] +
        Θ₁.1 x ![cv e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x)
            ![cv a x, cv b x, cv c x, cv d x] := by
  by_cases hmatch : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  · rcases lt_trichotomy a b with hab | hab | hba
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ex_sgk_pt_diag_lt Θ₁ x hab e
      · have h0 := ex_sgk_pt_diag_lt Θ₁ x hab e
        rw [ex_dR_swap23, coord_riemann_swap23, (ex_kn_swap23 x a b a b).1,
          (ex_kn_swap23 x a b a b).2.1, (ex_kn_swap23 x a b a b).2.2]
        linear_combination -h0
    · subst hab
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [evalCovTensor0_covDerivField_riemannField_example1,
          evalCovTensor0_riemannField_example1,
          evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
          evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
          evalCovTensor0_kulkarniNomizu_metric_metric_example1] <;>
        fin_cases a <;> simp
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h0 := ex_sgk_pt_diag_lt Θ₁ x hba e
        rw [ex_dR_swap01, ex_dR_swap23, coord_riemann_swap01, coord_riemann_swap23,
          (ex_kn_swap01 x b a a b).1, (ex_kn_swap01 x b a a b).2.1,
          (ex_kn_swap01 x b a a b).2.2, (ex_kn_swap23 x b a b a).1,
          (ex_kn_swap23 x b a b a).2.1, (ex_kn_swap23 x b a b a).2.2]
        linear_combination h0
      · have h0 := ex_sgk_pt_diag_lt Θ₁ x hba e
        rw [ex_dR_swap01, coord_riemann_swap01, (ex_kn_swap01 x b a b a).1,
          (ex_kn_swap01 x b a b a).2.1, (ex_kn_swap01 x b a b a).2.2]
        linear_combination -h0
  · rw [evalCovTensor0_covDerivField_riemannField_example1, evalCovTensor0_riemannField_example1,
      evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1]
    have hm1 : ¬(a = c ∧ b = d) := fun h ↦ hmatch (Or.inl h)
    have hm2 : ¬(a = d ∧ b = c) := fun h ↦ hmatch (Or.inr h)
    have h01 : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∨
        ¬((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) := by
      by_cases h1 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      · right; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact hmatch (by tauto)
      · exact Or.inl h1
    have h23 : ¬((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∨
        ¬((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)) := by
      by_cases h1 : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
      · right; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact hmatch (by tauto)
      · exact Or.inl h1
    rcases h01 with h01 | h01 <;> rcases h23 with h23 | h23 <;> simp [h01, h23, hm1, hm2]

/-- Example 1 satisfies `SGK_4` globally on `example1Domain` for any smooth `1`-form `Θ₁`
(`main.tex:395–434`). -/
theorem example1_isSGKWith (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    IsSGKWith example1Metric (example1Pi Θ₁) (example1Phi Θ₁) (example1Psi Θ₁) Θ₁ := by
  rw [isSGKWith_def, isTensorSGKWith_def]
  refine tensorField0_ext_coordVec eD fun x f ↦ ?_
  have h5 : (fun r : Fin 5 ↦ cv (f r) x) =
      Fin.snoc ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x] (cv (f 4) x) := by
    ext i; fin_cases i <;> rfl
  have hcov : evalCovTensor0 (covDerivField gEx (riemannField gEx) x)
      (Fin.snoc ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x] (cv (f 4) x)) =
      evalCovTensor0 ((covTensor0 gEx 4 (riemannField gEx) x) (cv (f 4) x))
        ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x] := by
    rw [evalCovTensor0_covDerivField, Fin.snoc_last, Fin.init_snoc]
  rw [h5, Pi.add_apply, Pi.add_apply, Pi.add_apply, evalCovTensor0_add, evalCovTensor0_add,
    evalCovTensor0_add, hcov, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd, Fin.snoc_last,
    Fin.init_snoc, ← hcov]
  have hsn : Fin.snoc ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x] (cv (f 4) x) =
      ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x, cv (f 4) x] := by
    ext i; fin_cases i <;> rfl
  rw [hsn]; exact ex_sgk_pt_eq Θ₁ x (f 0) (f 1) (f 2) (f 3) (f 4)

/-- Non-uniqueness of associated `1`-forms on Example 1 (`main.tex:434`). -/
theorem example1_nonunique_associated_forms :
    ∃ (π₁ Φ₁ Ψ₁ Θ₁ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm (𝓡 4) example1Domain ℝ 1),
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
      IsSGKWith example1Metric π₁ Φ₁ Ψ₁ Θ₁ ∧ IsSGKWith example1Metric π₁' Φ₁' Ψ₁' Θ₁' := by
  refine ⟨example1Pi 0, example1Phi 0, example1Psi 0, 0, example1Pi (coordDiffForm eD 0),
    example1Phi (coordDiffForm eD 0), example1Psi (coordDiffForm eD 0), coordDiffForm eD 0,
    fun heq ↦ ?_, example1_isSGKWith 0, example1_isSGKWith (coordDiffForm eD 0)⟩
  have hΘ : coordDiffForm eD 0 = 0 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
  have hv := congrArg (fun (α : SmoothForm (𝓡 4) eD ℝ 1) ↦ α.1 example1Witness
    ![cv 0 example1Witness]) hΘ
  rw [coordDiffForm_apply_coordVec] at hv; norm_num at hv

/-- Example 1 is not recurrent (`¬ K_4`) for any `1`-form `π₁` (`main.tex:434`). -/
theorem example1_not_isRecurrent (π₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    ¬ IsRecurrentWith example1Metric π₁ := by
  rw [isRecurrentWith_def, isTensorRecurrentWith_def]; intro h
  have h1 := congrArg (fun T ↦ evalCovTensor0 (T example1Witness)
    ![cv 0 example1Witness, cv 1 example1Witness, cv 0 example1Witness, cv 1 example1Witness,
      cv 0 example1Witness]) h
  have h2 := congrArg (fun T ↦ evalCovTensor0 (T example1Witness)
    ![cv 2 example1Witness, cv 3 example1Witness, cv 2 example1Witness, cv 3 example1Witness,
      cv 0 example1Witness]) h
  have hs1 : ![cv 0 example1Witness, cv 1 example1Witness, cv 0 example1Witness,
      cv 1 example1Witness, cv 0 example1Witness] =
      Fin.snoc ![cv 0 example1Witness, cv 1 example1Witness, cv 0 example1Witness,
        cv 1 example1Witness] (cv 0 example1Witness) := by ext i; fin_cases i <;> rfl
  have hs2 : ![cv 2 example1Witness, cv 3 example1Witness, cv 2 example1Witness,
      cv 3 example1Witness, cv 0 example1Witness] =
      Fin.snoc ![cv 2 example1Witness, cv 3 example1Witness, cv 2 example1Witness,
        cv 3 example1Witness] (cv 0 example1Witness) := by ext i; fin_cases i <;> rfl
  rw [hs1, evalCovTensor0_oneFormTensorProd, Fin.snoc_last, Fin.init_snoc, ← hs1,
    evalCovTensor0_covDerivField_riemannField_example1, evalCovTensor0_riemannField_example1] at h1
  rw [hs2, evalCovTensor0_oneFormTensorProd, Fin.snoc_last, Fin.init_snoc, ← hs2,
    evalCovTensor0_covDerivField_riemannField_example1, evalCovTensor0_riemannField_example1] at h2
  simp only [example1Witness_val] at h1 h2; norm_num at h1 h2; linarith

/-- Example 1 is not hyper generalized recurrent (`¬ HGK_4`) for any `(π₁, Ψ₁)`
(`main.tex:434`). -/
theorem example1_not_isHGK (π₁ Ψ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    ¬ IsHGKWith example1Metric π₁ Ψ₁ := by
  rw [isHGKWith_def, isTensorHGKWith_def]; intro h
  have ev_at (a b c d : Fin 4) := congrArg (fun T ↦ evalCovTensor0 (T example1Witness)
    ![cv a example1Witness, cv b example1Witness, cv c example1Witness, cv d example1Witness,
      cv 0 example1Witness]) h
  have h12 := ev_at 0 1 0 1; have h13 := ev_at 0 2 0 2; have h34 := ev_at 2 3 2 3
  have hs (a b c d : Fin 4) : ![cv a example1Witness, cv b example1Witness, cv c example1Witness,
      cv d example1Witness, cv 0 example1Witness] =
      Fin.snoc ![cv a example1Witness, cv b example1Witness, cv c example1Witness,
        cv d example1Witness] (cv 0 example1Witness) := by ext i; fin_cases i <;> rfl
  simp_rw [Pi.add_apply, evalCovTensor0_add,
    evalCovTensor0_covDerivField_riemannField_example1] at h12 h13 h34
  rw [hs 0 1 0 1, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    Fin.snoc_last, Fin.init_snoc, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_metric_ricci_example1] at h12
  rw [hs 0 2 0 2, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    Fin.snoc_last, Fin.init_snoc, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_metric_ricci_example1] at h13
  rw [hs 2 3 2 3, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    Fin.snoc_last, Fin.init_snoc, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_metric_ricci_example1] at h34
  simp only [example1Witness_val, example1Weights_apply] at h12 h13 h34
  norm_num at h12 h13 h34; linarith

/-- Example 1 is not weakly generalized recurrent (`¬ WGK_4`) for any `(π₁, Ψ₁)`
(`main.tex:434`). -/
theorem example1_not_isWGK (π₁ Ψ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    ¬ IsWGKWith example1Metric π₁ Ψ₁ := by
  rw [isWGKWith_def, isTensorWGKWith_def]; intro h
  have ev_at (a b c d : Fin 4) := congrArg (fun T ↦ evalCovTensor0 (T example1Witness)
    ![cv a example1Witness, cv b example1Witness, cv c example1Witness, cv d example1Witness,
      cv 0 example1Witness]) h
  have h12 := ev_at 0 1 0 1; have h13 := ev_at 0 2 0 2; have h34 := ev_at 2 3 2 3
  have hs (a b c d : Fin 4) : ![cv a example1Witness, cv b example1Witness, cv c example1Witness,
      cv d example1Witness, cv 0 example1Witness] =
      Fin.snoc ![cv a example1Witness, cv b example1Witness, cv c example1Witness,
        cv d example1Witness] (cv 0 example1Witness) := by ext i; fin_cases i <;> rfl
  simp_rw [Pi.add_apply, evalCovTensor0_add,
    evalCovTensor0_covDerivField_riemannField_example1] at h12 h13 h34
  rw [hs 0 1 0 1, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    Fin.snoc_last, Fin.init_snoc, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_ricci_ricci_example1] at h12
  rw [hs 0 2 0 2, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    Fin.snoc_last, Fin.init_snoc, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_ricci_ricci_example1] at h13
  rw [hs 2 3 2 3, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    Fin.snoc_last, Fin.init_snoc, evalCovTensor0_riemannField_example1,
    evalCovTensor0_kulkarniNomizu_ricci_ricci_example1] at h34
  simp only [example1Witness_val] at h12 h13 h34; norm_num at h12 h13 h34; linarith

/-- Smooth Roter coefficient `N₁` of Example 1 (`main.tex:438`, Lee-sign adjusted). -/
def example1N1 (x : example1Domain) : ℝ :=
  ((x.1 0 + x.1 1) * (x.1 2 + x.1 3) * exQ x) / (8 * example1Denom x.1 ^ 2)

/-- Smooth Roter coefficient `N₂` of Example 1 (`main.tex:439`). -/
def example1N2 (x : example1Domain) : ℝ :=
  -(2 * x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2 * (x.1 2 + x.1 3)) /
    example1Denom x.1 ^ 2

/-- Smooth Roter coefficient `N₃` of Example 1 (`main.tex:440`, Lee-sign adjusted). -/
def example1N3 (x : example1Domain) : ℝ :=
  (2 * x.1 0 ^ 2 * x.1 1 ^ 2 * x.1 2 ^ 2 * x.1 3 ^ 2 * exQ x) / example1Denom x.1 ^ 2

/-- Example 1 is a proper Roter type manifold (`main.tex:436–441`). -/
theorem example1_isProperRoterTypeWith :
    IsProperRoterTypeWith example1Metric example1N1 example1N2 example1N3 := by
  have hdnz (x : eD) : example1Denom x.1 ^ 2 ≠ 0 := pow_ne_zero 2 (example1Denom_ne_zero x)
  have hN1 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ example1N1 :=
    (((cmd_sum_coords 0 1).mul (cmd_sum_coords 2 3)).mul cmd_exQ).div₀
      ((contMDiff_const (c := (8 : ℝ))).mul (cmd_exDenom.pow 2))
      (fun x ↦ mul_ne_zero (by norm_num) (hdnz x))
  have hN2 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ example1N2 :=
    ((((((((contMDiff_const (c := (2 : ℝ))).mul ((cmd_coord 0).pow 2)).mul
      ((cmd_coord 1).pow 2)).mul (cmd_sum_coords 0 1)).mul ((cmd_coord 2).pow 2)).mul
        ((cmd_coord 3).pow 2)).mul (cmd_sum_coords 2 3)).neg).div₀ (cmd_exDenom.pow 2) hdnz
  have hN3 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ example1N3 :=
    ((((((contMDiff_const (c := (2 : ℝ))).mul ((cmd_coord 0).pow 2)).mul
      ((cmd_coord 1).pow 2)).mul ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2)).mul
        cmd_exQ).div₀ (cmd_exDenom.pow 2) hdnz
  rw [isProperRoterTypeWith_def, isRoterTypeWith_def]
  refine ⟨⟨hN1, hN2, hN3, tensorField0_ext_coordVec eD fun x f ↦ ?_⟩, fun x ↦ ?_⟩
  · have hfn : (fun r ↦ cv (f r) x) = ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x] := by
      ext i; fin_cases i <;> rfl
    rw [hfn, Pi.add_apply, Pi.add_apply, Pi.smul_apply', Pi.smul_apply', Pi.smul_apply',
      evalCovTensor0_add, evalCovTensor0_add, evalCovTensor0_smul, evalCovTensor0_smul,
      evalCovTensor0_smul, evalCovTensor0_riemannField_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_ricci_ricci_example1]
    generalize f 0 = a; generalize f 1 = b; generalize f 2 = c; generalize f 3 = d
    have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
    have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
    by_cases hmatch : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hab : a = b
        · subst hab; fin_cases a <;> simp
        · rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
              rfl | rfl | rfl | rfl <;>
            rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with
              rfl | rfl | rfl | rfl <;>
            try (exact absurd rfl hab)
          all_goals
            (norm_num;
              simp only [example1N1, example1N2, example1N3, exWeights_simp];
              field_simp [hx 0, hx 1, hx 2, hx 3, hed];
              simp only [example1Denom_def, exQ];
              ring)
      · by_cases hab : a = b
        · subst hab; fin_cases a <;> simp
        · rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
              rfl | rfl | rfl | rfl <;>
            rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with
              rfl | rfl | rfl | rfl <;>
            try (exact absurd rfl hab)
          all_goals
            (norm_num;
              simp only [example1N1, example1N2, example1N3, exWeights_simp];
              field_simp [hx 0, hx 1, hx 2, hx 3, hed];
              simp only [example1Denom_def, exQ];
              ring)
    · have hm1 : ¬(a = c ∧ b = d) := fun h ↦ hmatch (Or.inl h)
      have hm2 : ¬(a = d ∧ b = c) := fun h ↦ hmatch (Or.inr h)
      have h01 : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∨
          ¬((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) := by
        by_cases h1 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
        · right; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hmatch (by tauto)
        · exact Or.inl h1
      have h23 : ¬((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∨
          ¬((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)) := by
        by_cases h1 : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
        · right; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hmatch (by tauto)
        · exact Or.inl h1
      rcases h01 with h01 | h01 <;> rcases h23 with h23 | h23 <;> simp [h01, h23, hm1, hm2]
  · refine div_ne_zero ?_ (hdnz x)
    have h0 := example1Domain_coord_pos x 0; have h1 := example1Domain_coord_pos x 1
    have h2 := example1Domain_coord_pos x 2; have h3 := example1Domain_coord_pos x 3
    dsimp only [exQ]
    exact (mul_pos (by positivity) (by positivity)).ne'

/-- Coordinate components of `example1RicciPi` (`main.tex:446–455`). -/
def example1RicciPiCoord (i : Fin 4) (x : example1Domain) : ℝ :=
  let ed := example1Denom x.1
  match i with
  | 0 => ((x.1 0 + 2 * x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2) / (x.1 0 * ed)
  | 1 => ((2 * x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2) / (x.1 1 * ed)
  | 2 => -(x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + 2 * x.1 3)) / (x.1 2 * ed)
  | 3 => -(x.1 0 ^ 2 * x.1 1 ^ 2 * (2 * x.1 2 + x.1 3)) / (x.1 3 * ed)

private theorem cmd_ricciPiCoord (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (example1RicciPiCoord i) := by
  have hdnz (k : Fin 4) (x : eD) : x.1 k * example1Denom x.1 ≠ 0 :=
    mul_ne_zero (example1Domain_coord_pos x k).ne' (example1Denom_ne_zero x)
  fin_cases i <;> dsimp only [example1RicciPiCoord]
  · exact ((((cmd_coord 0).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 1))).mul
      ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2)).div₀
        ((cmd_coord 0).mul cmd_exDenom) (hdnz 0)
  · exact (((((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 0)).add (cmd_coord 1)).mul
      ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2)).div₀
        ((cmd_coord 1).mul cmd_exDenom) (hdnz 1)
  · exact (((((cmd_coord 0).pow 2).mul ((cmd_coord 1).pow 2)).mul
      ((cmd_coord 2).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 3)))).neg).div₀
        ((cmd_coord 2).mul cmd_exDenom) (hdnz 2)
  · exact (((((cmd_coord 0).pow 2).mul ((cmd_coord 1).pow 2)).mul
      (((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 2)).add (cmd_coord 3))).neg).div₀
        ((cmd_coord 3).mul cmd_exDenom) (hdnz 3)

/-- Associated `1`-form `\overline{Π}` for `S-GK_4` of Example 1 (`main.tex:446–455`). -/
def example1RicciPi : SmoothForm (𝓡 4) example1Domain ℝ 1 :=
  mkOneFormOfCoords example1Domain example1RicciPiCoord cmd_ricciPiCoord

@[simp]
theorem example1RicciPi_apply_coordVec (x : example1Domain) (i : Fin 4) :
    example1RicciPi.1 x ![coordVec example1Domain i x] = example1RicciPiCoord i x :=
  mkOneFormOfCoords_apply_coordVec example1Domain example1RicciPiCoord cmd_ricciPiCoord x i

/-- Coordinate components of `example1RicciPhi` (`main.tex:457–467`, Lee-sign adjusted). -/
def example1RicciPhiCoord (i : Fin 4) (x : example1Domain) : ℝ :=
  let ed := example1Denom x.1
  match i with
  | 0 => -((x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3)) / (4 * x.1 0 * ed)
  | 1 => -((2 * x.1 0 + x.1 1) * (x.1 2 + x.1 3)) / (4 * x.1 1 * ed)
  | 2 => ((x.1 0 + x.1 1) * (x.1 2 + 2 * x.1 3)) / (4 * x.1 2 * ed)
  | 3 => ((x.1 0 + x.1 1) * (2 * x.1 2 + x.1 3)) / (4 * x.1 3 * ed)

private theorem cmd_ricciPhiCoord (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (example1RicciPhiCoord i) := by
  have hdnz (k : Fin 4) (x : eD) : 4 * x.1 k * example1Denom x.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (example1Domain_coord_pos x k).ne')
      (example1Denom_ne_zero x)
  fin_cases i <;> dsimp only [example1RicciPhiCoord]
  · exact ((((cmd_coord 0).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 1))).mul
      (cmd_sum_coords 2 3)).neg).div₀
        (((contMDiff_const (c := (4 : ℝ))).mul (cmd_coord 0)).mul cmd_exDenom) (hdnz 0)
  · exact (((((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 0)).add (cmd_coord 1)).mul
      (cmd_sum_coords 2 3)).neg).div₀
        (((contMDiff_const (c := (4 : ℝ))).mul (cmd_coord 1)).mul cmd_exDenom) (hdnz 1)
  · exact ((cmd_sum_coords 0 1).mul
      ((cmd_coord 2).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 3)))).div₀
        (((contMDiff_const (c := (4 : ℝ))).mul (cmd_coord 2)).mul cmd_exDenom) (hdnz 2)
  · exact ((cmd_sum_coords 0 1).mul
      (((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 2)).add (cmd_coord 3))).div₀
        (((contMDiff_const (c := (4 : ℝ))).mul (cmd_coord 3)).mul cmd_exDenom) (hdnz 3)

/-- Associated `1`-form `\overline{Φ}` for `S-GK_4` of Example 1 (`main.tex:457–467`,
Lee-sign adjusted). -/
def example1RicciPhi : SmoothForm (𝓡 4) example1Domain ℝ 1 :=
  mkOneFormOfCoords example1Domain example1RicciPhiCoord cmd_ricciPhiCoord

@[simp]
theorem example1RicciPhi_apply_coordVec (x : example1Domain) (i : Fin 4) :
    example1RicciPhi.1 x ![coordVec example1Domain i x] = example1RicciPhiCoord i x :=
  mkOneFormOfCoords_apply_coordVec example1Domain example1RicciPhiCoord cmd_ricciPhiCoord x i

/-- Example 1 is Ricci generalized recurrent (`S-GK_4`, `main.tex:442–467`). -/
theorem example1_isRicciGeneralizedRecurrentWith :
    IsRicciGeneralizedRecurrentWith example1Metric example1RicciPi example1RicciPhi := by
  rw [isRicciGeneralizedRecurrentWith_def, isTensorGeneralizedRecurrentWith_def]
  refine tensorField0_ext_coordVec eD fun x f ↦ ?_
  have h3 : (fun r : Fin 3 ↦ cv (f r) x) =
      Fin.snoc ![cv (f 0) x, cv (f 1) x] (cv (f 2) x) := by ext i; fin_cases i <;> rfl
  have hcov : evalCovTensor0 (covDerivField gEx (ricciField gEx) x)
      (Fin.snoc ![cv (f 0) x, cv (f 1) x] (cv (f 2) x)) =
      evalCovTensor0 ((covTensor0 gEx 2 (ricciField gEx) x) (cv (f 2) x))
        ![cv (f 0) x, cv (f 1) x] := by
    rw [evalCovTensor0_covDerivField, Fin.snoc_last, Fin.init_snoc]
  rw [h3, Pi.add_apply, evalCovTensor0_add, hcov, evalCovTensor0_oneFormTensorProd,
    evalCovTensor0_oneFormTensorProd, Fin.snoc_last, Fin.init_snoc, ← hcov]
  have hsn : Fin.snoc ![cv (f 0) x, cv (f 1) x] (cv (f 2) x) =
      ![cv (f 0) x, cv (f 1) x, cv (f 2) x] := by ext i; fin_cases i <;> rfl
  rw [hsn, evalCovTensor0_covDerivField_ricciField_example1, evalCovTensor0_ricciField_example1,
    show evalCovTensor0 (metricField gEx x) ![cv (f 0) x, cv (f 1) x] =
      if f 0 = f 1 then example1Weights (f 0) x else 0 by
      simp only [evalCovTensor0_metricField, Matrix.cons_val_zero, Matrix.cons_val_one,
        example1Metric_apply_coordVec],
    example1RicciPi_apply_coordVec, example1RicciPhi_apply_coordVec]
  generalize f 0 = a; generalize f 1 = b; generalize f 2 = c
  by_cases hab : a = b
  · subst hab
    have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
    have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
        rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with
        rfl | rfl | rfl | rfl <;>
      (norm_num;
        simp only [example1RicciPiCoord, example1RicciPhiCoord, exWeights_simp];
        field_simp [hx 0, hx 1, hx 2, hx 3, hed];
        simp only [example1Denom_def];
        ring)
  · simp [hab]

/-- Example 1 is not Ricci recurrent (`¬ S-K_4`, `main.tex:470`). -/
theorem example1_not_isRicciRecurrent (π₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    ¬ IsRicciRecurrentWith example1Metric π₁ := by
  rw [isRicciRecurrentWith_def, isTensorRecurrentWith_def]; intro h
  have ev_at (a : Fin 4) := congrArg (fun T ↦ evalCovTensor0 (T example1Witness)
    ![cv a example1Witness, cv a example1Witness, cv 0 example1Witness]) h
  have h0 := ev_at 0; have h2 := ev_at 2
  have hs (a : Fin 4) : ![cv a example1Witness, cv a example1Witness, cv 0 example1Witness] =
      Fin.snoc ![cv a example1Witness, cv a example1Witness] (cv 0 example1Witness) := by
    ext i; fin_cases i <;> rfl
  rw [evalCovTensor0_covDerivField_ricciField_example1] at h0 h2
  rw [hs 0, evalCovTensor0_oneFormTensorProd, Fin.snoc_last, Fin.init_snoc,
    evalCovTensor0_ricciField_example1] at h0
  rw [hs 2, evalCovTensor0_oneFormTensorProd, Fin.snoc_last, Fin.init_snoc,
    evalCovTensor0_ricciField_example1] at h2
  simp only [example1Witness_val] at h0 h2; norm_num at h0 h2; linarith

private theorem diagMetric_tensor04Endo_coordVec
    (w : Fin 4 → eD → ℝ) (hw : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w i)) (hnz : ∀ i x, w i x ≠ 0)
    (D : TensorField0 (𝓡 4) eD 4) (x : eD) (u v a : Fin 4) :
    tensor04Endo (diagMetric eD w hw hnz) D x (cv u x) (cv v x) (cv a x) =
      ∑ m : Fin 4, ((w m x)⁻¹ * evalCovTensor0 (D x)
        ![cv u x, cv v x, cv a x, cv m x]) • cv m x := by
  refine metric_ext_left (diagMetric eD w hw hnz) fun z ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → ℝ, z = ∑ j : Fin 4, r j • cv j x :=
    ⟨fun j ↦ (coordBasis eD x).repr z j, by
      simpa only [coordBasis_apply] using ((coordBasis eD x).sum_repr z).symm⟩
  rw [hr, map_sum, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [apply_tensor04Endo_apply, map_sum]
  simp_rw [_root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, diagMetric_apply_coordVec]
  rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte]; field_simp [hnz j x]

private theorem ex_endo_pair01 (x : eD) (k : Fin 4) :
    tensor04Endo gEx (riemannField gEx) x (cv 0 x) (cv 1 x) (cv k x) =
      match k with
      | 0 => ((example1Weights 1 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 0 x, cv 1 x, cv 0 x, cv 1 x]) • cv 1 x
      | 1 => ((example1Weights 0 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 0 x, cv 1 x, cv 1 x, cv 0 x]) • cv 0 x
      | 2 => 0
      | 3 => 0 := by
  rw [example1Metric_def, diagMetric_tensor04Endo_coordVec, ← example1Metric_def]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    (rw [Fin.sum_univ_four]; simp_rw [evalCovTensor0_riemannField_example1]; simp)

private theorem ex_endo_pair23 (x : eD) (k : Fin 4) :
    tensor04Endo gEx (riemannField gEx) x (cv 2 x) (cv 3 x) (cv k x) =
      match k with
      | 0 => 0
      | 1 => 0
      | 2 => ((example1Weights 3 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 2 x, cv 3 x, cv 2 x, cv 3 x]) • cv 3 x
      | 3 => ((example1Weights 2 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 2 x, cv 3 x, cv 3 x, cv 2 x]) • cv 2 x := by
  rw [example1Metric_def, diagMetric_tensor04Endo_coordVec, ← example1Metric_def]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    (rw [Fin.sum_univ_four]; simp_rw [evalCovTensor0_riemannField_example1]; simp)

private theorem ex_riemann_vanish (x : eD) {u v s t : Fin 4}
    (h : ¬(((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))) ∧
      ¬(((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) ∧ ((s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 2)))) :
    evalCovTensor0 (riemannField gEx x) ![cv u x, cv v x, cv s x, cv t x] = 0 := by
  rw [evalCovTensor0_riemannField_example1]
  by_cases h1 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  · have h1' : ¬((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := fun hs ↦ h.1 ⟨h1, hs⟩
    simp [h1, h1']
  · by_cases h2 : (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
    · have h2' : ¬((s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 2)) := fun hs ↦ h.2 ⟨h2, hs⟩
      simp [h1, h2, h2']
    · simp [h1, h2]

private theorem fin4_not_pair {p q a b c d : Fin 4}
    (h : ¬(((a = p ∨ a = q) ∧ (b = p ∨ b = q)) ∧ ((c = p ∨ c = q) ∧ (d = p ∨ d = q))))
    {u v s t : Fin 4}
    (hu : u = p ∨ u = q → a = p ∨ a = q) (hv : v = p ∨ v = q → b = p ∨ b = q)
    (hs : s = p ∨ s = q → c = p ∨ c = q) (ht : t = p ∨ t = q → d = p ∨ d = q) :
    ¬(((u = p ∧ v = q) ∨ (u = q ∧ v = p)) ∧ ((s = p ∧ t = q) ∨ (s = q ∧ t = p))) := by
  rintro ⟨h1, h2⟩
  exact h ⟨⟨hu (by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp),
    hv (by rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)⟩,
    ⟨hs (by rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp),
    ht (by rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)⟩⟩

private theorem ex_upd0 {x : eD} (v₀ v₁ v₂ v₃ z : TangentSpace (𝓡 4) x) :
    Function.update ![v₀, v₁, v₂, v₃] 0 z = ![z, v₁, v₂, v₃] := by ext i; fin_cases i <;> rfl

private theorem ex_upd1 {x : eD} (v₀ v₁ v₂ v₃ z : TangentSpace (𝓡 4) x) :
    Function.update ![v₀, v₁, v₂, v₃] 1 z = ![v₀, z, v₂, v₃] := by ext i; fin_cases i <;> rfl

private theorem ex_upd2 {x : eD} (v₀ v₁ v₂ v₃ z : TangentSpace (𝓡 4) x) :
    Function.update ![v₀, v₁, v₂, v₃] 2 z = ![v₀, v₁, z, v₃] := by ext i; fin_cases i <;> rfl

private theorem ex_upd3 {x : eD} (v₀ v₁ v₂ v₃ z : TangentSpace (𝓡 4) x) :
    Function.update ![v₀, v₁, v₂, v₃] 3 z = ![v₀, v₁, v₂, z] := by ext i; fin_cases i <;> rfl

private theorem ex_semisym_01_good (x : eD) {a b c d : Fin 4}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    ∑ i : Fin 4, evalCovTensor0 (riemannField gEx x)
      (Function.update ![cv a x, cv b x, cv c x, cv d x] i
        (tensor04Endo gEx (riemannField gEx) x (cv 0 x) (cv 1 x)
          (![cv a x, cv b x, cv c x, cv d x] i))) = 0 := by
  have hsm (s : Fin 4) (v : Fin 4 → TangentSpace (𝓡 4) x) (i : Fin 4) (r : ℝ) :
      evalCovTensor0 (riemannField gEx x) (Function.update v i (r • cv s x)) =
        r * evalCovTensor0 (riemannField gEx x) (Function.update v i (cv s x)) :=
    evalCovTensor0_update_smul (riemannField gEx x) v i r (cv s x)
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ex_endo_pair01]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    (dsimp only; simp only [hsm]; simp only [ex_upd0, ex_upd1, ex_upd2, ex_upd3];
      simp_rw [evalCovTensor0_riemannField_example1]; norm_num) <;> ring

private theorem ex_match01_eq (x : eD) (k : Fin 4) :
    (match k with
    | 0 => ((example1Weights 1 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
        ![cv 0 x, cv 1 x, cv 0 x, cv 1 x]) • cv 1 x
    | 1 => ((example1Weights 0 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
        ![cv 0 x, cv 1 x, cv 1 x, cv 0 x]) • cv 0 x
    | 2 => 0 | 3 => 0) =
      if k = 0 then ((example1Weights 1 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 0 x, cv 1 x, cv 0 x, cv 1 x]) • cv 1 x
      else if k = 1 then ((example1Weights 0 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 0 x, cv 1 x, cv 1 x, cv 0 x]) • cv 0 x
      else 0 := by
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem ex_semisym_01_term (x : eD) (v : Fin 4 → TangentSpace (𝓡 4) x) (i k : Fin 4)
    (h0 : k = 0 → evalCovTensor0 (riemannField gEx x) (Function.update v i (cv 1 x)) = 0)
    (h1 : k = 1 → evalCovTensor0 (riemannField gEx x) (Function.update v i (cv 0 x)) = 0) :
    evalCovTensor0 (riemannField gEx x) (Function.update v i
      (if k = 0 then ((example1Weights 1 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 0 x, cv 1 x, cv 0 x, cv 1 x]) • cv 1 x
      else if k = 1 then ((example1Weights 0 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 0 x, cv 1 x, cv 1 x, cv 0 x]) • cv 0 x
      else 0)) = 0 := by
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl, evalCovTensor0_update_smul, h0 rfl, mul_zero]
  · rw [ite_eq_right (by decide), ite_eq_left rfl, evalCovTensor0_update_smul, h1 rfl, mul_zero]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simpa only [zero_smul, zero_mul] using
      evalCovTensor0_update_smul (riemannField gEx x) v i 0 (cv 0 x)
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simpa only [zero_smul, zero_mul] using
      evalCovTensor0_update_smul (riemannField gEx x) v i 0 (cv 0 x)

private theorem ex_semisym_01 (x : eD) (a b c d : Fin 4) :
    ∑ i : Fin 4, evalCovTensor0 (riemannField gEx x)
      (Function.update ![cv a x, cv b x, cv c x, cv d x] i
        (tensor04Endo gEx (riemannField gEx) x (cv 0 x) (cv 1 x)
          (![cv a x, cv b x, cv c x, cv d x] i))) = 0 := by
  by_cases hgood : ((a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)) ∧ ((c = 0 ∨ c = 1) ∧ (d = 0 ∨ d = 1))
  · exact ex_semisym_01_good x hgood.1.1 hgood.1.2 hgood.2.1 hgood.2.2
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ex_endo_pair01,
      ex_match01_eq]
    rw [ex_semisym_01_term x ![cv a x, cv b x, cv c x, cv d x] 0 a
        (fun ha ↦ by
          rw [ex_upd0]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood (fun _ ↦ Or.inl ha) id id id, by simp⟩)
        (fun ha ↦ by
          rw [ex_upd0]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood (fun _ ↦ Or.inr ha) id id id, by simp⟩),
      ex_semisym_01_term x ![cv a x, cv b x, cv c x, cv d x] 1 b
        (fun hb ↦ by
          rw [ex_upd1]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood id (fun _ ↦ Or.inl hb) id id, by simp⟩)
        (fun hb ↦ by
          rw [ex_upd1]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood id (fun _ ↦ Or.inr hb) id id, by simp⟩),
      ex_semisym_01_term x ![cv a x, cv b x, cv c x, cv d x] 2 c
        (fun hc ↦ by
          rw [ex_upd2]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood id id (fun _ ↦ Or.inl hc) id, by simp⟩)
        (fun hc ↦ by
          rw [ex_upd2]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood id id (fun _ ↦ Or.inr hc) id, by simp⟩),
      ex_semisym_01_term x ![cv a x, cv b x, cv c x, cv d x] 3 d
        (fun hd ↦ by
          rw [ex_upd3]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood id id id (fun _ ↦ Or.inl hd), by simp⟩)
        (fun hd ↦ by
          rw [ex_upd3]
          exact ex_riemann_vanish x
            ⟨fin4_not_pair hgood id id id (fun _ ↦ Or.inr hd), by simp⟩),
      add_zero, add_zero, add_zero]

private theorem ex_semisym_23_good (x : eD) {a b c d : Fin 4}
    (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) (hc : c = 2 ∨ c = 3) (hd : d = 2 ∨ d = 3) :
    ∑ i : Fin 4, evalCovTensor0 (riemannField gEx x)
      (Function.update ![cv a x, cv b x, cv c x, cv d x] i
        (tensor04Endo gEx (riemannField gEx) x (cv 2 x) (cv 3 x)
          (![cv a x, cv b x, cv c x, cv d x] i))) = 0 := by
  have hsm (s : Fin 4) (v : Fin 4 → TangentSpace (𝓡 4) x) (i : Fin 4) (r : ℝ) :
      evalCovTensor0 (riemannField gEx x) (Function.update v i (r • cv s x)) =
        r * evalCovTensor0 (riemannField gEx x) (Function.update v i (cv s x)) :=
    evalCovTensor0_update_smul (riemannField gEx x) v i r (cv s x)
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ex_endo_pair23]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    (dsimp only; simp only [hsm]; simp only [ex_upd0, ex_upd1, ex_upd2, ex_upd3];
      simp_rw [evalCovTensor0_riemannField_example1]; norm_num) <;> ring

private theorem ex_match23_eq (x : eD) (k : Fin 4) :
    (match k with
    | 0 => 0 | 1 => 0
    | 2 => ((example1Weights 3 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
        ![cv 2 x, cv 3 x, cv 2 x, cv 3 x]) • cv 3 x
    | 3 => ((example1Weights 2 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
        ![cv 2 x, cv 3 x, cv 3 x, cv 2 x]) • cv 2 x) =
      if k = 2 then ((example1Weights 3 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 2 x, cv 3 x, cv 2 x, cv 3 x]) • cv 3 x
      else if k = 3 then ((example1Weights 2 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 2 x, cv 3 x, cv 3 x, cv 2 x]) • cv 2 x
      else 0 := by
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_left rfl]

private theorem ex_semisym_23_term (x : eD) (v : Fin 4 → TangentSpace (𝓡 4) x) (i k : Fin 4)
    (h2 : k = 2 → evalCovTensor0 (riemannField gEx x) (Function.update v i (cv 3 x)) = 0)
    (h3 : k = 3 → evalCovTensor0 (riemannField gEx x) (Function.update v i (cv 2 x)) = 0) :
    evalCovTensor0 (riemannField gEx x) (Function.update v i
      (if k = 2 then ((example1Weights 3 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 2 x, cv 3 x, cv 2 x, cv 3 x]) • cv 3 x
      else if k = 3 then ((example1Weights 2 x)⁻¹ * evalCovTensor0 (riemannField gEx x)
          ![cv 2 x, cv 3 x, cv 3 x, cv 2 x]) • cv 2 x
      else 0)) = 0 := by
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simpa only [zero_smul, zero_mul] using
      evalCovTensor0_update_smul (riemannField gEx x) v i 0 (cv 0 x)
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simpa only [zero_smul, zero_mul] using
      evalCovTensor0_update_smul (riemannField gEx x) v i 0 (cv 0 x)
  · rw [ite_eq_left rfl, evalCovTensor0_update_smul, h2 rfl, mul_zero]
  · rw [ite_eq_right (by decide), ite_eq_left rfl, evalCovTensor0_update_smul, h3 rfl, mul_zero]

private theorem ex_semisym_23 (x : eD) (a b c d : Fin 4) :
    ∑ i : Fin 4, evalCovTensor0 (riemannField gEx x)
      (Function.update ![cv a x, cv b x, cv c x, cv d x] i
        (tensor04Endo gEx (riemannField gEx) x (cv 2 x) (cv 3 x)
          (![cv a x, cv b x, cv c x, cv d x] i))) = 0 := by
  by_cases hgood : ((a = 2 ∨ a = 3) ∧ (b = 2 ∨ b = 3)) ∧ ((c = 2 ∨ c = 3) ∧ (d = 2 ∨ d = 3))
  · exact ex_semisym_23_good x hgood.1.1 hgood.1.2 hgood.2.1 hgood.2.2
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ex_endo_pair23,
      ex_match23_eq]
    rw [ex_semisym_23_term x ![cv a x, cv b x, cv c x, cv d x] 0 a
        (fun ha ↦ by
          rw [ex_upd0]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood (fun _ ↦ Or.inl ha) id id id⟩)
        (fun ha ↦ by
          rw [ex_upd0]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood (fun _ ↦ Or.inr ha) id id id⟩),
      ex_semisym_23_term x ![cv a x, cv b x, cv c x, cv d x] 1 b
        (fun hb ↦ by
          rw [ex_upd1]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood id (fun _ ↦ Or.inl hb) id id⟩)
        (fun hb ↦ by
          rw [ex_upd1]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood id (fun _ ↦ Or.inr hb) id id⟩),
      ex_semisym_23_term x ![cv a x, cv b x, cv c x, cv d x] 2 c
        (fun hc ↦ by
          rw [ex_upd2]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood id id (fun _ ↦ Or.inl hc) id⟩)
        (fun hc ↦ by
          rw [ex_upd2]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood id id (fun _ ↦ Or.inr hc) id⟩),
      ex_semisym_23_term x ![cv a x, cv b x, cv c x, cv d x] 3 d
        (fun hd ↦ by
          rw [ex_upd3]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood id id id (fun _ ↦ Or.inl hd)⟩)
        (fun hd ↦ by
          rw [ex_upd3]
          exact ex_riemann_vanish x
            ⟨by simp, fin4_not_pair hgood id id id (fun _ ↦ Or.inr hd)⟩),
      add_zero, add_zero, add_zero]

/-- Example 1 is semisymmetric (`R · R = 0`, `main.tex:469`). -/
theorem example1_isSemisymmetric : IsSemisymmetric example1Metric := by
  rw [isSemisymmetric_def, isTensorSemisymmetric_def]
  refine tensorField0_ext_coordVec eD fun x f ↦ ?_
  rw [Pi.zero_apply, evalCovTensor0_zero, evalCovTensor0_tensor04Act, neg_eq_zero]
  have hcast : (fun j : Fin 4 ↦ cv (f (Fin.castAdd 2 j)) x) =
      ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x] := by
    ext j; fin_cases j <;> rfl
  have hcasti (i : Fin 4) : cv (f (Fin.castAdd 2 i)) x =
      ![cv (f 0) x, cv (f 1) x, cv (f 2) x, cv (f 3) x] i := by
    fin_cases i <;> rfl
  have hn0 : f (Fin.natAdd 4 0) = f 4 := rfl
  have hn1 : f (Fin.natAdd 4 1) = f 5 := rfl
  rw [hcast, hn0, hn1]; simp_rw [hcasti]
  have hswap (u w : Fin 4) : tensor04Endo gEx (riemannField gEx) x (cv u x) (cv w x) =
      -tensor04Endo gEx (riemannField gEx) x (cv w x) (cv u x) := by
    ext z
    refine metric_ext_left gEx fun y ↦ ?_
    rw [LinearMap.neg_apply, map_neg, _root_.neg_apply, apply_tensor04Endo_apply,
      apply_tensor04Endo_apply, evalCovTensor0_riemannField, evalCovTensor0_riemannField]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply, map_neg,
      _root_.neg_apply]
  have h_zero (u w : Fin 4) (h0 : ¬((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨
      (u = 2 ∧ w = 3) ∨ (u = 3 ∧ w = 2))) :
      tensor04Endo gEx (riemannField gEx) x (cv u x) (cv w x) = 0 := by
    ext z
    refine metric_ext_left gEx fun y ↦ ?_
    rw [LinearMap.zero_apply, map_zero, _root_.zero_apply]
    obtain ⟨r, hr⟩ : ∃ r : Fin 4 → ℝ, y = ∑ j : Fin 4, r j • cv j x :=
      ⟨fun j ↦ (coordBasis eD x).repr y j, by
        simpa only [coordBasis_apply] using ((coordBasis eD x).sum_repr y).symm⟩
    obtain ⟨s, hs⟩ : ∃ s : Fin 4 → ℝ, z = ∑ k : Fin 4, s k • cv k x :=
      ⟨fun k ↦ (coordBasis eD x).repr z k, by
        simpa only [coordBasis_apply] using ((coordBasis eD x).sum_repr z).symm⟩
    rw [hr, hs]
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
      apply_tensor04Endo_apply]
    refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    have h01 : ¬((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)) :=
      fun h ↦ h0 (h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h')))
    have h23 : ¬((u = 2 ∧ w = 3) ∨ (u = 3 ∧ w = 2)) := fun h ↦ h0 (Or.inr (Or.inr h))
    rw [evalCovTensor0_riemannField_example1]; simp only [h01, h23, ↓reduceIte, mul_zero]
  generalize f 4 = u; generalize f 5 = w
  generalize f 0 = a; generalize f 1 = b; generalize f 2 = c; generalize f 3 = d
  rcases em ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 2 ∧ w = 3) ∨ (u = 3 ∧ w = 2)) with
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hother
  · exact ex_semisym_01 x a b c d
  · rw [show tensor04Endo gEx (riemannField gEx) x (cv 1 x) (cv 0 x) =
        -tensor04Endo gEx (riemannField gEx) x (cv 0 x) (cv 1 x) from hswap 1 0]
    simp only [LinearMap.neg_apply, show ∀ v i p,
        evalCovTensor0 (riemannField gEx x) (Function.update v i (-p)) =
        -evalCovTensor0 (riemannField gEx x) (Function.update v i p) from fun v i p ↦ by
          simpa using evalCovTensor0_update_smul (riemannField gEx x) v i (-1) p,
      Finset.sum_neg_distrib, neg_eq_zero]
    exact ex_semisym_01 x a b c d
  · exact ex_semisym_23 x a b c d
  · rw [show tensor04Endo gEx (riemannField gEx) x (cv 3 x) (cv 2 x) =
        -tensor04Endo gEx (riemannField gEx) x (cv 2 x) (cv 3 x) from hswap 3 2]
    simp only [LinearMap.neg_apply, show ∀ v i p,
        evalCovTensor0 (riemannField gEx x) (Function.update v i (-p)) =
        -evalCovTensor0 (riemannField gEx x) (Function.update v i p) from fun v i p ↦ by
          simpa using evalCovTensor0_update_smul (riemannField gEx x) v i (-1) p,
      Finset.sum_neg_distrib, neg_eq_zero]
    exact ex_semisym_23 x a b c d
  · rw [h_zero u w hother]
    simp only [LinearMap.zero_apply, show ∀ v i, evalCovTensor0 (riemannField gEx x)
        (Function.update v i (0 : TangentSpace (𝓡 4) x)) = 0 from fun v i ↦ by
      simpa using evalCovTensor0_update_smul (riemannField gEx x) v i 0 (cv 0 x),
      Finset.sum_const_zero]

private theorem sf_sub_apply (α β : SmoothForm (𝓡 4) eD ℝ 1) (x : eD)
    (v : Fin 1 → TangentSpace (𝓡 4) x) : (α - β).1 x v = α.1 x v - β.1 x v := rfl

private theorem sf_add_apply (α β : SmoothForm (𝓡 4) eD ℝ 1) (x : eD)
    (v : Fin 1 → TangentSpace (𝓡 4) x) : (α + β).1 x v = α.1 x v + β.1 x v := rfl

private theorem sf_smul_apply (k : ℝ) (α : SmoothForm (𝓡 4) eD ℝ 1) (x : eD)
    (v : Fin 1 → TangentSpace (𝓡 4) x) : (k • α).1 x v = k * α.1 x v := rfl

/-- **Erratum #3 witness (`main.tex:310–311`)**: the printed Eq. `(3.5)` signs fail on Example 1
for `Θ₁ = dx¹`. -/
theorem eq35_printed_false_on_example1 :
    let Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1 := coordDiffForm example1Domain 0
    let π₁ := example1Pi Θ₁
    let Φ₁ := example1Phi Θ₁
    let Ψ₁ := example1Psi Θ₁
    let n : ℝ := Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
    let π_s := π₁ - (2 * (n - 2)) • Ψ₁
    let π_g := π₁ + (2 * (n - 1)) • Ψ₁
    ¬ ∀ (x : example1Domain) (v : Fin 4 → TangentSpace (𝓡 4) x)
        (X Y : TangentSpace (𝓡 4) x),
      evalCovTensor0 (tensor04Act example1Metric (riemannField example1Metric)
          (riemannField example1Metric) x) (Fin.snoc (Fin.snoc v X) Y) =
        (mextDerivₗ (𝓡 4) 1 π₁).1 x ![X, Y] *
            evalCovTensor0 (riemannField example1Metric x) v -
          4 * (oneFormWedge Φ₁ Ψ₁).1 x ![X, Y] *
            evalCovTensor0 (kulkarniNomizuTensor0 (metricField example1Metric)
              (ricciSqField example1Metric) x) v +
          ((mextDerivₗ (𝓡 4) 1 Φ₁).1 x ![X, Y] - 2 * (oneFormWedge Φ₁ π_s).1 x ![X, Y]) *
            evalCovTensor0 (kulkarniNomizuTensor0 (ricciField example1Metric)
              (ricciField example1Metric) x) v +
          ((mextDerivₗ (𝓡 4) 1 Ψ₁).1 x ![X, Y] -
              8 * (n - 1) * (oneFormWedge Φ₁ Θ₁).1 x ![X, Y]) *
            evalCovTensor0 (kulkarniNomizuTensor0 (metricField example1Metric)
              (ricciField example1Metric) x) v +
          ((mextDerivₗ (𝓡 4) 1 Θ₁).1 x ![X, Y] - 2 * (oneFormWedge Θ₁ π_g).1 x ![X, Y]) *
            evalCovTensor0 (kulkarniNomizuTensor0 (metricField example1Metric)
              (metricField example1Metric) x) v := by
  intro Θ₁ π₁ Φ₁ Ψ₁ n π_s π_g hprint
  have hn4 : n = 4 := by dsimp [n]; rw [finrank_euclideanSpace_fin]; norm_num
  have diff_at (a b c d : Fin 4) :
      (8 * (n - 2)) * ((oneFormWedge Φ₁ Ψ₁).1 example1Witness
          ![cv 0 example1Witness, cv 2 example1Witness] *
        evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) example1Witness)
          ![cv a example1Witness, cv b example1Witness, cv c example1Witness,
            cv d example1Witness]) -
      4 * ((oneFormWedge Θ₁ π_g).1 example1Witness
          ![cv 0 example1Witness, cv 2 example1Witness] *
        evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) example1Witness)
          ![cv a example1Witness, cv b example1Witness, cv c example1Witness,
            cv d example1Witness]) = 0 := by
    have hpr := hprint example1Witness ![cv a example1Witness, cv b example1Witness,
      cv c example1Witness, cv d example1Witness] (cv 0 example1Witness) (cv 2 example1Witness)
    have hrep := eq35_repaired gEx (example1_isSGKWith Θ₁) example1Witness
      ![cv a example1Witness, cv b example1Witness, cv c example1Witness,
        cv d example1Witness] (cv 0 example1Witness) (cv 2 example1Witness)
    have hid (α β γ : SmoothForm (𝓡 4) eD ℝ 1) (k : ℝ) :
        (oneFormWedge α (β - k • γ)).1 example1Witness ![cv 0 example1Witness,
          cv 2 example1Witness] =
        (oneFormWedge α β).1 example1Witness ![cv 0 example1Witness, cv 2 example1Witness] -
          k * (oneFormWedge α γ).1 example1Witness ![cv 0 example1Witness,
            cv 2 example1Witness] := by
      simp only [oneFormWedge_apply, sf_sub_apply, sf_smul_apply]; ring
    have hid' (α β γ : SmoothForm (𝓡 4) eD ℝ 1) (k : ℝ) :
        (oneFormWedge α (β + k • γ)).1 example1Witness ![cv 0 example1Witness,
          cv 2 example1Witness] =
        (oneFormWedge α β).1 example1Witness ![cv 0 example1Witness, cv 2 example1Witness] +
          k * (oneFormWedge α γ).1 example1Witness ![cv 0 example1Witness,
            cv 2 example1Witness] := by
      simp only [oneFormWedge_apply, sf_add_apply, sf_smul_apply]; ring
    dsimp only [π_s] at hpr; dsimp only at hrep
    rw [show (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) = n from rfl] at hrep
    rw [show π₁ + (2 * (n - 1)) • Ψ₁ = π_g from rfl] at hrep
    simp_rw [hid] at hpr; simp_rw [hid'] at hrep
    linear_combination hrep - hpr
  have h02 := diff_at 0 2 0 2
  have h23 := diff_at 2 3 2 3
  rw [evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
    evalCovTensor0_kulkarniNomizu_metric_metric_example1] at h02 h23
  simp only [example1Witness_val, example1Weights_apply, hn4] at h02 h23
  norm_num at h02 h23
  have hG : (oneFormWedge Θ₁ π_g).1 example1Witness ![cv 0 example1Witness,
      cv 2 example1Witness] = 0 := by rw [oneFormWedge_apply]; linarith
  simp only [oneFormWedge_apply, sf_add_apply, sf_smul_apply, π_g, Θ₁, π₁, Ψ₁,
    coordDiffForm_apply_coordVec, example1Pi_apply_coordVec, example1Psi_apply_coordVec,
    example1PiCoord, example1PsiCoord, example1Denom_def, example1Poly_eq, exQ,
    example1Witness_val, hn4] at hG
  norm_num at hG

/-- Coordinate components of `example1ThetaSp` (witness for Erratum #4). -/
def example1ThetaSpCoord (i : Fin 4) (x : example1Domain) : ℝ :=
  let a := x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3)
  let b := (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2
  let s := a ^ 2 + b ^ 2
  let den := 8 * x.1 i * example1Denom x.1 ^ 3
  match i with
  | 0 => -((x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3) * s) / den
  | 1 => -((2 * x.1 0 + x.1 1) * (x.1 2 + x.1 3) * s) / den
  | 2 => ((x.1 0 + x.1 1) * (x.1 2 + 2 * x.1 3) * s) / den
  | 3 => ((x.1 0 + x.1 1) * (2 * x.1 2 + x.1 3) * s) / den

private theorem cmd_thetaSpCoord (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (example1ThetaSpCoord i) := by
  have ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun x : eD ↦ x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3)) :=
    (((cmd_coord 0).pow 2).mul ((cmd_coord 1).pow 2)).mul (cmd_sum_coords 2 3)
  have hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun x : eD ↦ (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2) :=
    ((cmd_sum_coords 0 1).mul ((cmd_coord 2).pow 2)).mul ((cmd_coord 3).pow 2)
  have hs := (ha.pow 2).add (hb.pow 2)
  have hdnz (k : Fin 4) (x : eD) : 8 * x.1 k * example1Denom x.1 ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (example1Domain_coord_pos x k).ne')
      (pow_ne_zero 3 (example1Denom_ne_zero x))
  fin_cases i <;> dsimp only [example1ThetaSpCoord]
  · exact ((((cmd_coord 0).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 1))).mul
      (cmd_sum_coords 2 3)).mul hs).neg.div₀
        (((contMDiff_const (c := (8 : ℝ))).mul (cmd_coord 0)).mul (cmd_exDenom.pow 3)) (hdnz 0)
  · exact (((((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 0)).add (cmd_coord 1)).mul
      (cmd_sum_coords 2 3)).mul hs).neg.div₀
        (((contMDiff_const (c := (8 : ℝ))).mul (cmd_coord 1)).mul (cmd_exDenom.pow 3)) (hdnz 1)
  · exact (((cmd_sum_coords 0 1).mul
      ((cmd_coord 2).add ((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 3)))).mul hs).div₀
        (((contMDiff_const (c := (8 : ℝ))).mul (cmd_coord 2)).mul (cmd_exDenom.pow 3)) (hdnz 2)
  · exact (((cmd_sum_coords 0 1).mul
      (((contMDiff_const (c := (2 : ℝ))).mul (cmd_coord 2)).add (cmd_coord 3))).mul hs).div₀
        (((contMDiff_const (c := (8 : ℝ))).mul (cmd_coord 3)).mul (cmd_exDenom.pow 3)) (hdnz 3)

/-- Special smooth `1`-form `Θ_sp` on `example1Domain` satisfying `Π(Θ_sp) = \overline{Π}`. -/
def example1ThetaSp : SmoothForm (𝓡 4) example1Domain ℝ 1 :=
  mkOneFormOfCoords example1Domain example1ThetaSpCoord cmd_thetaSpCoord

@[simp]
theorem example1ThetaSp_apply_coordVec (x : example1Domain) (i : Fin 4) :
    example1ThetaSp.1 x ![coordVec example1Domain i x] = example1ThetaSpCoord i x :=
  mkOneFormOfCoords_apply_coordVec example1Domain example1ThetaSpCoord cmd_thetaSpCoord x i

/-- Explicit coordinate formula for `example1PiCoord`. -/
theorem example1PiCoord_def (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) (i : Fin 4)
    (x : example1Domain) :
    example1PiCoord Θ₁ i x =
      let ti := Θ₁.1 x ![coordVec example1Domain i x]
      let ed := example1Denom x.1
      let dPi := (x.1 0 + x.1 1) * (x.1 2 + x.1 3) *
        (x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3) + (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2)
      match i with
      | 0 => (-8 * ti * ed ^ 2 -
          x.1 0 * x.1 1 ^ 2 * (x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3) ^ 2) / dPi
      | 1 => (-8 * ti * ed ^ 2 -
          x.1 0 ^ 2 * x.1 1 * (2 * x.1 0 + x.1 1) * (x.1 2 + x.1 3) ^ 2) / dPi
      | 2 => (-8 * ti * ed ^ 2 -
          (x.1 0 + x.1 1) ^ 2 * x.1 2 * x.1 3 ^ 2 * (x.1 2 + 2 * x.1 3)) / dPi
      | 3 => (-8 * ti * ed ^ 2 -
          (x.1 0 + x.1 1) ^ 2 * x.1 2 ^ 2 * x.1 3 * (2 * x.1 2 + x.1 3)) / dPi := by rfl

/-- Explicit coordinate formula for `example1RicciPiCoord`. -/
theorem example1RicciPiCoord_def (i : Fin 4) (x : example1Domain) :
    example1RicciPiCoord i x =
      let ed := example1Denom x.1
      match i with
      | 0 => ((x.1 0 + 2 * x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2) / (x.1 0 * ed)
      | 1 => ((2 * x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2) / (x.1 1 * ed)
      | 2 => -(x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + 2 * x.1 3)) / (x.1 2 * ed)
      | 3 => -(x.1 0 ^ 2 * x.1 1 ^ 2 * (2 * x.1 2 + x.1 3)) / (x.1 3 * ed) := by rfl

/-- Explicit coordinate formula for `example1RicciPhiCoord`. -/
theorem example1RicciPhiCoord_def (i : Fin 4) (x : example1Domain) :
    example1RicciPhiCoord i x =
      let ed := example1Denom x.1
      match i with
      | 0 => -((x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3)) / (4 * x.1 0 * ed)
      | 1 => -((2 * x.1 0 + x.1 1) * (x.1 2 + x.1 3)) / (4 * x.1 1 * ed)
      | 2 => ((x.1 0 + x.1 1) * (x.1 2 + 2 * x.1 3)) / (4 * x.1 2 * ed)
      | 3 => ((x.1 0 + x.1 1) * (2 * x.1 2 + x.1 3)) / (4 * x.1 3 * ed) := by rfl

/-- Explicit coordinate formula for `example1ThetaSpCoord`. -/
theorem example1ThetaSpCoord_def (i : Fin 4) (x : example1Domain) :
    example1ThetaSpCoord i x =
      let a := x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3)
      let b := (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2
      let s := a ^ 2 + b ^ 2
      let den := 8 * x.1 i * example1Denom x.1 ^ 3
      match i with
      | 0 => -((x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3) * s) / den
      | 1 => -((2 * x.1 0 + x.1 1) * (x.1 2 + x.1 3) * s) / den
      | 2 => ((x.1 0 + x.1 1) * (x.1 2 + 2 * x.1 3) * s) / den
      | 3 => ((x.1 0 + x.1 1) * (2 * x.1 2 + x.1 3) * s) / den := by rfl

/-- `example1ThetaSp` satisfies `Π(Θ_sp) = \overline{Π}`. -/
theorem example1Pi_thetaSp : example1Pi example1ThetaSp = example1RicciPi := by
  refine oneForm_ext_coordVec eD fun x i ↦ ?_
  rw [example1Pi_apply_coordVec, example1RicciPi_apply_coordVec]
  have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
  have hs01 := sum_coords_ne_zero x 0 1; have hs23 := sum_coords_ne_zero x 2 3
  have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
  have hq : exQ x ≠ 0 := exQ_ne_zero x
  have hth (k : Fin 4) : example1ThetaSp.1 x ![cv k x] = example1ThetaSpCoord k x :=
    mkOneFormOfCoords_apply_coordVec eD example1ThetaSpCoord cmd_thetaSpCoord x k
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    (simp only [example1PiCoord, example1RicciPiCoord, hth, example1ThetaSpCoord];
      field_simp [hx 0, hx 1, hx 2, hx 3, hs01, hs23, hed, hq];
      simp only [example1Denom_def, exQ];
      ring)

/-- **Formalization Note #4 witness (`main.tex:333`)**: Theorem 3.7(iv)'s printed `2(n - 2)`
denominator fails on Example 1 for `Θ_sp` satisfying `Π(Θ_sp) = \overline{Π}` (the true
denominator is `2(n - 1)`, verified in `CurvatureRelations`). -/
theorem th38_iv_printed_false_on_example1 :
    let n : ℝ := Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
    let Θ₁ := example1ThetaSp
    ∃ (π₁ Φ₁ Ψ₁ piBar phiBar : SmoothForm (𝓡 4) example1Domain ℝ 1),
      IsRicciGeneralizedRecurrentWith example1Metric piBar phiBar ∧
      IsSGKWith example1Metric π₁ Φ₁ Ψ₁ Θ₁ ∧
      π₁ = piBar ∧
      ¬ IsTensorSGKWith example1Metric (projectiveCurvature example1Metric) π₁ Φ₁ Ψ₁
          (Θ₁ - ((2 * (n - 2))⁻¹ : ℝ) • phiBar) := by
  refine ⟨example1RicciPi, example1Phi example1ThetaSp, example1Psi example1ThetaSp,
    example1RicciPi, example1RicciPhi, example1_isRicciGeneralizedRecurrentWith,
    example1Pi_thetaSp ▸ example1_isSGKWith example1ThetaSp, rfl, fun hbad ↦ ?_⟩
  have hdim4 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hgood := isTensorSGKWith_projectiveCurvature_of_isRicciGeneralizedRecurrentWith gEx hdim4
    example1_isRicciGeneralizedRecurrentWith (example1_isSGKWith example1ThetaSp)
    example1Pi_thetaSp
  rw [example1Pi_thetaSp] at hgood
  rw [isTensorSGKWith_def] at hbad hgood
  let w : Fin 5 → TangentSpace (𝓡 4) example1Witness :=
    ![cv 0 example1Witness, cv 1 example1Witness, cv 0 example1Witness,
      cv 1 example1Witness, cv 0 example1Witness]
  have hwbad := congrArg (fun T ↦ evalCovTensor0 (T example1Witness) w) hbad
  have hwgood := congrArg (fun T ↦ evalCovTensor0 (T example1Witness) w) hgood
  have hsn : w = Fin.snoc ![cv 0 example1Witness, cv 1 example1Witness,
      cv 0 example1Witness, cv 1 example1Witness] (cv 0 example1Witness) := by
    ext i; fin_cases i <;> rfl
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, evalCovTensor0_add, evalCovTensor0_add,
    evalCovTensor0_add] at hwbad hwgood
  rw [hsn, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd, Fin.snoc_last,
    Fin.init_snoc] at hwbad hwgood
  have hn4 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) = 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hdiff : (((2 * (4 - 1 : ℝ))⁻¹ - (2 * (4 - 2 : ℝ))⁻¹) *
      example1RicciPhi.1 example1Witness ![cv 0 example1Witness]) *
      evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) example1Witness)
        ![cv 0 example1Witness, cv 1 example1Witness, cv 0 example1Witness,
          cv 1 example1Witness] = 0 := by
    have heq := hwgood.symm.trans hwbad
    simp only [sf_sub_apply, sf_smul_apply, hn4] at heq
    linear_combination -heq
  rw [example1RicciPhi_apply_coordVec,
    evalCovTensor0_kulkarniNomizu_metric_metric_example1] at hdiff
  simp only [example1RicciPhiCoord, example1Denom_def, example1Witness_val,
    example1Weights_apply] at hdiff
  norm_num at hdiff

end Example1Properties

end

end Papers.arxiv_1504_02535
