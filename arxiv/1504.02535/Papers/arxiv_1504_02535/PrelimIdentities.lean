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

public import Papers.arxiv_1504_02535.Structures
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Preliminary Tensor Calculus Identities, Proposition 2.1, Contractions, and Theorem 3.2

Smooth `1`-form scaling and `oneFormTensorProd` algebra, `dΠ` via Levi-Civita (`main.tex:72`),
curvature symmetries, smoothness, and metric parallelism, linearity/Leibniz rules, Proposition
2.1 (`main.tex:130–134`), traces, contractions, injectivity, commutation with
`∇`, Eq. `(3.2)` (`main.tex:222–225`), and Theorem 3.2 (`main.tex:255–259`) under
standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:1504.02535v1`)
- `dΠ` (`line 72`): `mextDeriv_oneForm_eq_covTensor0`, `isClosed_oneForm_iff_covTensor0_symm`.
- Proposition 2.1 (`lines 130–134`): `covDerivField_wedgeTensor04`,
  `covDerivField_kulkarniNomizuTensor0_metricField`, `tensor04Act_wedgeTensor04`,
  `tensor04Act_kulkarniNomizuTensor0_metricField`.
- Eq. `(3.2)` (`lines 222–225`): `covDerivField_ricciField_of_isSGKWith`.
- Theorem 3.2 (`lines 255–259`): `scalarDiffForm_scalarCurv_of_isSGKWith`.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem smoothForm_one_ext {α β : SmoothForm I M ℝ 1}
    (h : ∀ (x : M) (X : TangentSpace I x), α.1 x ![X] = β.1 x ![X]) : α = β := by
  ext x v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, h x (v 0)]

private theorem vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private theorem vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private theorem vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private theorem upd2_0 {α : Type*} (a b z : α) :
    Function.update ![a, b] 0 z = ![z, b] := by ext i; fin_cases i <;> rfl
private theorem upd2_1 {α : Type*} (a b z : α) :
    Function.update ![a, b] 1 z = ![a, z] := by ext i; fin_cases i <;> rfl
private theorem upd4_0 {α : Type*} (a b c d z : α) :
    Function.update ![a, b, c, d] 0 z = ![z, b, c, d] := by ext i; fin_cases i <;> rfl
private theorem upd4_1 {α : Type*} (a b c d z : α) :
    Function.update ![a, b, c, d] 1 z = ![a, z, c, d] := by ext i; fin_cases i <;> rfl
private theorem upd4_2 {α : Type*} (a b c d z : α) :
    Function.update ![a, b, c, d] 2 z = ![a, b, z, d] := by ext i; fin_cases i <;> rfl
private theorem upd4_3 {α : Type*} (a b c d z : α) :
    Function.update ![a, b, c, d] 3 z = ![a, b, c, z] := by ext i; fin_cases i <;> rfl
private theorem ca2_0 : (Fin.castAdd 2 (0 : Fin 2) : Fin 4) = 0 := by ext; simp
private theorem ca2_1 : (Fin.castAdd 2 (1 : Fin 2) : Fin 4) = 1 := by ext; simp
private theorem na2_0 : (Fin.natAdd 2 (0 : Fin 2) : Fin 4) = 2 := by ext; simp
private theorem na2_1 : (Fin.natAdd 2 (1 : Fin 2) : Fin 4) = 3 := by ext; simp

private theorem evalCovTensor0_pair_fun {A : TensorField0 I M 2}
    (U V : (y : M) → TangentSpace I y) (y : M) :
    evalCovTensor0 (A y) (fun r ↦ ![U, V] r y) = evalCovTensor0 (A y) ![U y, V y] := by
  congr 1; ext r; fin_cases r <;> rfl

private theorem pair_mdiffAt [FiniteDimensional ℝ E] [T2Space M] {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) {U W : (y : M) → TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (x : M) :
    MDiffAt (fun y ↦ evalCovTensor0 (A y) ![U y, W y]) x := by
  simpa only [evalCovTensor0_pair_fun] using (((isSmoothTensorField0_iff_eval A).mp hA
    ![U, W] (fun r ↦ by fin_cases r <;> [exact hU; exact hW])) x).mdifferentiableAt (by simp)

private theorem evalCovTensor0_metricField_pair [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u w : TangentSpace I x) :
    evalCovTensor0 (metricField g x) ![u, w] = g x u w := by
  rw [evalCovTensor0_metricField]; rfl

/-! ### 1. Smooth-Function Scaling of `1`-Forms and `oneFormTensorProd` Algebra -/

/-- Multiply a smooth `1`-form `π₁` pointwise by a smooth scalar function `f : M → ℝ`. -/
def smulOneForm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (π₁ : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ f x • SmoothForm.degreeOneEquiv π₁ x,
      hf.smul_section (SmoothForm.degreeOneEquiv π₁).contMDiff⟩

@[simp]
theorem smulOneForm_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (π₁ : SmoothForm I M ℝ 1) (x : M) (X : TangentSpace I x) :
    (smulOneForm f hf π₁).1 x ![X] = f x * π₁.1 x ![X] := by
  rw [smulOneForm, SmoothForm.degreeOneEquiv_symm_apply_apply]
  change (f x • SmoothForm.degreeOneEquiv π₁ x) X = _
  rw [_root_.smul_apply, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec]

theorem oneFormTensorProd_add_left (π₁ Φ₁ : SmoothForm I M ℝ 1) {k : ℕ} (T : TensorField0 I M k) :
    oneFormTensorProd (π₁ + Φ₁) T = oneFormTensorProd π₁ T + oneFormTensorProd Φ₁ T :=
  tensorField0_ext fun x _ ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, evalCovTensor0_add, Pi.add_apply]
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]; ring
theorem oneFormTensorProd_sub_left (π₁ Φ₁ : SmoothForm I M ℝ 1) {k : ℕ} (T : TensorField0 I M k) :
    oneFormTensorProd (π₁ - Φ₁) T = oneFormTensorProd π₁ T - oneFormTensorProd Φ₁ T :=
  tensorField0_ext fun x v ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, evalCovTensor0_sub, Pi.sub_apply]
    change (π₁.1 x - Φ₁.1 x) ![v (Fin.last k)] * evalCovTensor0 (T x) (Fin.init v) = _
    rw [ContinuousAlternatingMap.sub_apply]; ring
theorem oneFormTensorProd_neg_left (π₁ : SmoothForm I M ℝ 1) {k : ℕ} (T : TensorField0 I M k) :
    oneFormTensorProd (-π₁) T = -oneFormTensorProd π₁ T := tensorField0_ext fun x _ ↦ by
  simp only [evalCovTensor0_oneFormTensorProd, evalCovTensor0_neg, Pi.neg_apply]
  rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]; ring
theorem oneFormTensorProd_zero_left {k : ℕ} (T : TensorField0 I M k) :
    oneFormTensorProd (0 : SmoothForm I M ℝ 1) T = 0 := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_oneFormTensorProd, evalCovTensor0_zero, Pi.zero_apply]
  change (0 : ℝ) * _ = 0; rw [zero_mul]
theorem oneFormTensorProd_const_smul_left (c : ℝ) (π₁ : SmoothForm I M ℝ 1) {k : ℕ}
    (T : TensorField0 I M k) : oneFormTensorProd (c • π₁) T = c • oneFormTensorProd π₁ T :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, evalCovTensor0_smul, Pi.smul_apply,
      SmoothForm.smul_toRoughForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
theorem oneFormTensorProd_smulOneForm_left (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (π₁ : SmoothForm I M ℝ 1) {k : ℕ} (T : TensorField0 I M k) :
    oneFormTensorProd (smulOneForm f hf π₁) T = f • oneFormTensorProd π₁ T :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, smulOneForm_apply, Pi.smul_apply',
      evalCovTensor0_smul]; ring

theorem oneFormTensorProd_add_right (π₁ : SmoothForm I M ℝ 1) {k : ℕ} (S T : TensorField0 I M k) :
    oneFormTensorProd π₁ (S + T) = oneFormTensorProd π₁ S + oneFormTensorProd π₁ T :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, Pi.add_apply, evalCovTensor0_add]; ring
theorem oneFormTensorProd_sub_right (π₁ : SmoothForm I M ℝ 1) {k : ℕ} (S T : TensorField0 I M k) :
    oneFormTensorProd π₁ (S - T) = oneFormTensorProd π₁ S - oneFormTensorProd π₁ T :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, Pi.sub_apply, evalCovTensor0_sub]; ring
theorem oneFormTensorProd_neg_right (π₁ : SmoothForm I M ℝ 1) {k : ℕ} (T : TensorField0 I M k) :
    oneFormTensorProd π₁ (-T) = -oneFormTensorProd π₁ T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_oneFormTensorProd, Pi.neg_apply, evalCovTensor0_neg]; ring
theorem oneFormTensorProd_zero_right (π₁ : SmoothForm I M ℝ 1) {k : ℕ} :
    oneFormTensorProd π₁ (0 : TensorField0 I M k) = 0 := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_oneFormTensorProd, Pi.zero_apply, evalCovTensor0_zero, mul_zero]
theorem oneFormTensorProd_const_smul_right (c : ℝ) (π₁ : SmoothForm I M ℝ 1) {k : ℕ}
    (T : TensorField0 I M k) : oneFormTensorProd π₁ (c • T) = c • oneFormTensorProd π₁ T :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, Pi.smul_apply, evalCovTensor0_smul]; ring
theorem oneFormTensorProd_smul_right (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (π₁ : SmoothForm I M ℝ 1) {k : ℕ} (T : TensorField0 I M k) :
    oneFormTensorProd π₁ (f • T) = oneFormTensorProd (smulOneForm f hf π₁) T :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_oneFormTensorProd, Pi.smul_apply', evalCovTensor0_smul,
      smulOneForm_apply]; ring
theorem smul_oneFormTensorProd (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (π₁ : SmoothForm I M ℝ 1) {k : ℕ} (T : TensorField0 I M k) :
    f • oneFormTensorProd π₁ T = oneFormTensorProd (smulOneForm f hf π₁) T :=
  (oneFormTensorProd_smulOneForm_left f hf π₁ T).symm

/-! ### 2. Exterior Derivative via Torsion-Free Levi-Civita Connection -/

/-- Exterior derivative of a smooth `1`-form expressed via the torsion-free Levi-Civita
connection: `dΠ(X, Y) = (∇_X Π)(Y) - (∇_Y Π)(X)` (`main.tex:72`). -/
theorem mextDeriv_oneForm_eq_covTensor0 [FiniteDimensional ℝ E] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (π₁ : SmoothForm I M ℝ 1) (x : M) (X Y : TangentSpace I x) :
    (mextDerivₗ I 1 π₁).1 x ![X, Y] =
      evalCovTensor0 (covTensor0 g 1 (oneFormToTensor0 π₁) x X) ![Y] -
        evalCovTensor0 (covTensor0 g 1 (oneFormToTensor0 π₁) x Y) ![X] := by
  let α : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦ SmoothForm.degreeOneEquiv π₁ y
  have hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) := (SmoothForm.degreeOneEquiv π₁).contMDiff
  have hpi : π₁.1 = fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (α y) := by
    ext y v; rw [show v = ![v 0] from by ext i; fin_cases i; rfl,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    exact (SmoothForm.degreeOneEquiv_apply_apply_vec π₁ y (v 0)).symm
  rw [TauCeti.mextDerivₗ_apply, hpi, CovariantDerivative.mextDeriv_ofSubsingleton_of_torsion_eq_zero
    g.leviCivitaConnection (by rw [g.isLeviCivitaConnection_leviCivitaConnection.torsion]; rfl)
    ((hα x).mdifferentiableAt (by simp)) X Y]
  obtain ⟨VX, hVX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X
  obtain ⟨VY, hVY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ Y
  have hpair (U W : (y : M) → TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α x (U x) (W x) =
        evalCovTensor0 (covTensor0 g 1 (oneFormToTensor0 π₁) x (U x)) ![W x] := by
    rw [g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ)
      ((hα x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp)) (U x),
      CovariantDerivative.trivial_apply]
    have heval := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_oneFormToTensor0 π₁)
      (V := ![W]) (fun i ↦ by fin_cases i; exact hW) x (U x)
    have hfun : (fun y ↦ evalCovTensor0 (oneFormToTensor0 π₁ y) (fun i ↦ ![W] i y)) =
        fun y ↦ α y (W y) := funext fun y ↦ by
      rw [show (fun i : Fin 1 ↦ ![W] i y) = ![W y] from by ext i; fin_cases i; rfl,
        evalCovTensor0_oneFormToTensor0]
      exact (SmoothForm.degreeOneEquiv_apply_apply_vec π₁ y (W y)).symm
    rw [Fin.sum_univ_one,
      show (fun i : Fin 1 ↦ ![W] i x) = ![W x] from by ext i; fin_cases i; rfl, hfun,
      show Function.update ![W x] 0 (g.leviCivitaConnection (![W] 0) x (U x)) =
        ![g.leviCivitaConnection W x (U x)] from by ext i; fin_cases i; simp,
      evalCovTensor0_oneFormToTensor0] at heval
    dsimp only [α]; rw [heval]; congr 1
    exact SmoothForm.degreeOneEquiv_apply_apply_vec π₁ x (g.leviCivitaConnection W x (U x))
  rw [hpair VX VY hVY, hpair VY VX hVX]

/-- A smooth `1`-form `Π` is closed iff `∇Π` is symmetric (`(∇_X Π)(Y) = (∇_Y Π)(X)`). -/
theorem isClosed_oneForm_iff_covTensor0_symm [FiniteDimensional ℝ E] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (π₁ : SmoothForm I M ℝ 1) :
    SmoothForm.IsClosed π₁ ↔
      ∀ (x : M) (X Y : TangentSpace I x),
        evalCovTensor0 (covTensor0 g 1 (oneFormToTensor0 π₁) x X) ![Y] =
          evalCovTensor0 (covTensor0 g 1 (oneFormToTensor0 π₁) x Y) ![X] := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]; refine ⟨fun h x X Y ↦ ?_, fun h ↦ ?_⟩
  · have hx : (mextDerivₗ I 1 π₁).1 x ![X, Y] = 0 := by rw [h]; rfl
    rwa [mextDeriv_oneForm_eq_covTensor0 g π₁ x X Y, sub_eq_zero] at hx
  · ext x v; rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl,
      mextDeriv_oneForm_eq_covTensor0 g π₁ x (v 0) (v 1), h x (v 0) (v 1), sub_self]; rfl

/-! ### 3. Symmetries, Smoothness, Local Dual Frames, and Parallelism -/

theorem evalCovTensor0_metricField_swap [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    evalCovTensor0 (metricField g x) ![X, Y] = evalCovTensor0 (metricField g x) ![Y, X] := by
  rw [evalCovTensor0_metricField, evalCovTensor0_metricField]; exact g.apply_comm x X Y

section T2Curvature

variable [FiniteDimensional ℝ E] [T2Space M]

theorem evalCovTensor0_ricciField_swap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    evalCovTensor0 (ricciField g x) ![X, Y] = evalCovTensor0 (ricciField g x) ![Y, X] := by
  simp only [evalCovTensor0_ricciField, vec2_0, vec2_1]
  exact g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x X Y
theorem evalCovTensor0_ricciSqField_swap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    evalCovTensor0 (ricciSqField g x) ![X, Y] = evalCovTensor0 (ricciSqField g x) ![Y, X] := by
  have hc := g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x
  simp only [evalCovTensor0_ricciSqField, vec2_0, vec2_1]
  rw [hc (g.ricciOp g.leviCivitaConnection x X) Y, hc (g.ricciOp g.leviCivitaConnection x Y) X,
    ← g.apply_ricciOp_apply _ x Y _, ← g.apply_ricciOp_apply _ x X _]; exact g.apply_comm x _ _
theorem evalCovTensor0_riemannField_swap01
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (X₁ X₂ X₃ X₄ : TangentSpace I x) :
    evalCovTensor0 (riemannField g x) ![X₁, X₂, X₃, X₄] =
      -evalCovTensor0 (riemannField g x) ![X₂, X₁, X₃, X₄] := by
  simp only [evalCovTensor0_riemannField, vec4_0, vec4_1, vec4_2, vec4_3]
  rw [g.leviCivitaConnection.curvatureTensor_antisymm x X₁ X₂, LinearMap.neg_apply,
    map_neg, _root_.neg_apply]
theorem evalCovTensor0_riemannField_swap23
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (X₁ X₂ X₃ X₄ : TangentSpace I x) :
    evalCovTensor0 (riemannField g x) ![X₁, X₂, X₃, X₄] =
      -evalCovTensor0 (riemannField g x) ![X₁, X₂, X₄, X₃] := by
  simp only [evalCovTensor0_riemannField, vec4_0, vec4_1, vec4_2, vec4_3]
  rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x X₁ X₂ X₃ X₄,
    g.apply_comm x X₃]
theorem evalCovTensor0_riemannField_swap_pairs
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (X₁ X₂ X₃ X₄ : TangentSpace I x) :
    evalCovTensor0 (riemannField g x) ![X₁, X₂, X₃, X₄] =
      evalCovTensor0 (riemannField g x) ![X₃, X₄, X₁, X₂] := by
  simp only [evalCovTensor0_riemannField, vec4_0, vec4_1, vec4_2, vec4_3]
  exact g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs
    x X₁ X₂ X₃ X₄

theorem isSmoothTensorField0_riemannField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (riemannField g) := by
  rw [isSmoothTensorField0_iff_eval]; intro V hV; simp only [evalCovTensor0_riemannField]
  have hcurv : CMDiff ∞ (T% (fun x ↦ g.leviCivitaConnection.curvatureTensor x
      (V 0 x) (V 1 x) (V 2 x))) :=
    (g.leviCivitaConnection.contMDiff_curvatureOperator (hV 0) (hV 1) (hV 2)).congr fun x ↦
      congrArg (TotalSpace.mk' E x)
        (g.leviCivitaConnection.curvatureTensor_apply x (hV 0) (hV 1) (hV 2))
  intro x; simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply] using ((g.contMDiff x).clm_bundle_apply₂ (hcurv x) (hV 3 x))
theorem isSmoothTensorField0_ricciField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (ricciField g) := by
  rw [isSmoothTensorField0_iff_eval]; intro V hV x
  simpa only [evalCovTensor0_ricciField] using
    g.leviCivitaConnection.contMDiffAt_ricciTensor_apply ((hV 0 x).of_le le_rfl)
      ((hV 1 x).of_le le_rfl)

private theorem contMDiff_metricEndo_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) {s : (x : M) → TangentSpace I x} (hs : CMDiff ∞ (T% s)) :
    CMDiff ∞ (T% (fun x ↦ metricEndo g A x (s x))) := by
  let Φ : (x : M) → TangentSpace I x →L[ℝ] ℝ := fun x ↦ g x (metricEndo g A x (s x))
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (Φ x)) :=
    (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I) (W := Bundle.Trivial M ℝ) Φ).2
      fun w hw x ↦ by
        simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply, show (fun x ↦ Φ x (w x)) =
            fun x ↦ evalCovTensor0 (A x) (fun i ↦ ![s, w] i x) from funext fun x ↦ by
              rw [evalCovTensor0_pair_fun]; exact apply_metricEndo_apply g A x (s x) (w x)] using
          (isSmoothTensorField0_iff_eval A).mp hA ![s, w] (fun i ↦ by fin_cases i <;> assumption) x
  exact (g.contMDiff_sharp le_rfl hΦ).congr fun x ↦ congrArg (TotalSpace.mk' E x)
    ((g.eq_sharp_iff x (metricEndo g A x (s x)) (Φ x)).2 (fun _ ↦ rfl))

theorem IsSmoothTensorField0.secondLevelTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) :
    IsSmoothTensorField0 (Papers.arxiv_1504_02535.secondLevelTensor g A) := by
  rw [isSmoothTensorField0_iff_eval]; intro V hV; simp only [evalCovTensor0_secondLevelTensor]
  exact ((isSmoothTensorField0_iff_eval A).mp hA ![fun x ↦ metricEndo g A x (V 0 x), V 1]
    (fun i ↦ by fin_cases i <;> [exact contMDiff_metricEndo_apply g hA (hV 0); exact hV 1])).congr
      fun x ↦ (evalCovTensor0_pair_fun (A := A) (fun x ↦ metricEndo g A x (V 0 x)) (V 1) x).symm
theorem isSmoothTensorField0_ricciSqField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (ricciSqField g) := by
  rw [ricciSqField_def]; exact (isSmoothTensorField0_ricciField g).secondLevelTensor g
theorem IsSmoothTensorField0.wedgeTensor04
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) :
    IsSmoothTensorField0 (Papers.arxiv_1504_02535.wedgeTensor04 g A) := by
  rw [isSmoothTensorField0_iff_eval]; intro V hV; simp only [evalCovTensor0_wedgeTensor04]
  have hAe (i j : Fin 4) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ evalCovTensor0 (A x) ![V i x, V j x]) := by
    simpa only [evalCovTensor0_pair_fun] using (isSmoothTensorField0_iff_eval A).mp hA ![V i, V j]
      (fun r ↦ by fin_cases r <;> [exact hV i; exact hV j])
  have hge (i j : Fin 4) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ g x (V i x) (V j x)) := fun x ↦ by
    simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using
      ((g.contMDiff.clm_bundle_apply (hV i)).clm_bundle_apply (hV j) x)
  exact ((hAe 1 2).mul (hge 0 3)).sub ((hAe 0 2).mul (hge 1 3))

private theorem exists_local_dualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M) :
    ∃ (D F : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y),
      (∀ i, CMDiff ∞ (T% (D i))) ∧ (∀ i, CMDiff ∞ (T% (F i))) ∧
      ∀ᶠ y in 𝓝 x₀,
        (∀ i j, g y (D i y) (F j y) = if j = i then 1 else 0) ∧
        (∀ (B : LinearMap.BilinForm ℝ (TangentSpace I y)),
          (g y).toBilinForm.metricTrace (g.nondegenerate y) B = ∑ i, B (D i y) (F i y)) ∧
        (∀ (W : TangentSpace I y), W = ∑ i, g y W (F i y) • D i y) ∧
        (∀ (W : TangentSpace I y), W = ∑ i, g y (D i y) W • F i y) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀; let b₀ := Module.finBasis ℝ E
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b₀
    (FiberBundle.mem_baseSet_trivializationAt' x₀)
  obtain ⟨ρ⟩ := (inferInstance : Nonempty (SmoothBumpFunction I x₀))
  let α : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y →L[ℝ] ℝ := fun i y ↦
    LinearMap.toContinuousLinearMap (ρ y • e.localFrameCoeff I b₀ i y)
  have hα (i) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α i y)) :=
    (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I) (W := Bundle.Trivial M ℝ)
      (α i)).2 fun s hs x ↦ by
        have hc : CMDiff[(chartAt H x₀).source] ∞
            (fun y ↦ e.localFrameCoeff I b₀ i y (s y)) := by
          rw [← TangentBundle.trivializationAt_baseSet (I := I) x₀]
          exact contMDiffOn_baseSet_localFrameCoeff (I := I) b₀ hs.contMDiffOn i
        have hsmul : CMDiff ∞ (fun y ↦ (α i y) (s y)) := (ρ.contMDiff_smul hc).congr fun _ ↦ rfl
        simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply] using hsmul x
  let D : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y := fun i y ↦ g.sharp y (α i y)
  refine ⟨D, F, fun i ↦ g.contMDiff_sharp le_rfl (hα i), hF, ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀),
    ρ.eventuallyEq_one, Filter.eventually_all.mpr hFeq] with y hy hρy hFy
  let by_ := e.basisAt b₀ hy; let dy_ := (g y).toBilinForm.dualBasis (g.nondegenerate y) by_
  have hFy_b (i) : F i y = by_ i := by rw [hFy i, e.localFrame_apply_of_mem_baseSet b₀ hy]
  have hDy_d (i) : D i y = dy_ i := metric_ext_left g fun w ↦ by
    have hdual (j) : g y (D i y) (by_ j) = if i = j then 1 else 0 := by
      change g y (g.sharp y (α i y)) (by_ j) = _; rw [g.apply_sharp_apply]
      change ρ y * e.localFrameCoeff I b₀ i y (by_ j) = _
      rw [hρy, Pi.one_apply, one_mul, localFrameCoeff_basisAt b₀ hy]
    rw [← by_.sum_repr w]; simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    change g y (D i y) (by_ j) = (g y).toBilinForm (dy_ i) (by_ j)
    rw [LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate y) by_ i j, hdual j]
    simp only [@eq_comm _ i j]
  refine ⟨fun i j ↦ ?_, fun B ↦ ?_, fun W ↦ ?_, fun W ↦ ?_⟩
  · rw [hDy_d i, hFy_b j]
    exact LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate y) by_ i j
  · rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate y) B by_]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hDy_d i, hFy_b i]
  · conv_lhs => rw [← dy_.sum_repr W]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.BilinForm.dualBasis_repr_apply, hDy_d i, hFy_b i]; rfl
  · have hdd := LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate y) (g.symm y) by_
    conv_lhs => rw [← by_.sum_repr W]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hcoeff : by_.repr W i = g y (D i y) W := by
        rw [← hdd, LinearMap.BilinForm.dualBasis_repr_apply, hDy_d i]
        exact g.apply_comm y W (dy_ i)
      rw [hcoeff, hFy_b i]

private theorem contMDiff_metricTrace_of_isSmoothTensorField0
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (bilinFormOfTensor02 (A x))) := by
  intro x₀; obtain ⟨D, F, hD, hF, hev⟩ := exists_local_dualFrame g x₀
  have hsum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ i, evalCovTensor0 (A y) ![D i y, F i y]) x₀ :=
    contMDiffAt_finsetSum fun i _ ↦ by
      simpa only [evalCovTensor0_pair_fun] using (isSmoothTensorField0_iff_eval A).mp hA
        ![D i, F i] (fun r ↦ by fin_cases r <;> [exact hD i; exact hF i]) x₀
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y ⟨_, htr, _⟩
  rw [htr (bilinFormOfTensor02 (A y))]; simp only [bilinFormOfTensor02_apply]

theorem contMDiff_scalarCurv (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCurv g) :=
  (contMDiff_metricTrace_of_isSmoothTensorField0 g (isSmoothTensorField0_ricciField g)).congr
    fun x ↦ by rw [scalarCurv_apply, ContMDiffNondegenerateMetric.scalarCurvature_def,
      bilinFormOfTensor02_ricciField]
theorem contMDiff_ricciSqTrace (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (ricciSqTrace g) :=
  (contMDiff_metricTrace_of_isSmoothTensorField0 g (isSmoothTensorField0_ricciSqField g)).congr
    fun x ↦ ricciSqTrace_apply g x

theorem isSmoothTensorField0_conformalCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (conformalCurvature g) := by
  rw [conformalCurvature_def]; have hm := isSmoothTensorField0_metricField g
  exact ((isSmoothTensorField0_riemannField g).sub
    ((hm.kulkarniNomizuTensor0 (isSmoothTensorField0_ricciField g)).const_smul _)).add
    ((hm.kulkarniNomizuTensor0 hm).smul ((contMDiff_scalarCurv g).div_const _))
theorem isSmoothTensorField0_projectiveCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (projectiveCurvature g) := by
  rw [projectiveCurvature_def]; exact (isSmoothTensorField0_riemannField g).sub
    (((isSmoothTensorField0_ricciField g).wedgeTensor04 g).const_smul _)
theorem isSmoothTensorField0_concircularCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (concircularCurvature g) := by
  rw [concircularCurvature_def]; have hm := isSmoothTensorField0_metricField g
  exact (isSmoothTensorField0_riemannField g).sub
    ((hm.kulkarniNomizuTensor0 hm).smul ((contMDiff_scalarCurv g).div_const _))
theorem isSmoothTensorField0_conharmonicCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (conharmonicCurvature g) := by
  rw [conharmonicCurvature_def]; exact (isSmoothTensorField0_riemannField g).sub
    (((isSmoothTensorField0_metricField g).kulkarniNomizuTensor0
      (isSmoothTensorField0_ricciField g)).const_smul _)

/-! ### Metric Parallelism and Skew-Symmetry -/

theorem covTensor0_metricField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (X : TangentSpace I x) : covTensor0 g 2 (metricField g) x X = 0 := by
  refine covTensor0_ext fun v ↦ ?_; rw [evalCovTensor0_zero]
  obtain ⟨V₀, hV₀, hV₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  obtain ⟨V₁, hV₁, hV₁x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
  rw [show v = (fun i ↦ ![V₀, V₁] i x) from by
      ext i; fin_cases i <;> [exact hV₀x.symm; exact hV₁x.symm],
    evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_metricField g)
      (fun i ↦ by fin_cases i <;> [exact hV₀; exact hV₁]) x X,
    show (fun y ↦ evalCovTensor0 (metricField g y) (fun i ↦ ![V₀, V₁] i y)) =
      fun y ↦ g y (V₀ y) (V₁ y) from funext fun y ↦ by rw [evalCovTensor0_metricField]; rfl,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      ((hV₀ x).mdifferentiableAt (by simp)) ((hV₁ x).mdifferentiableAt (by simp)) X,
    Fin.sum_univ_two]; simp only [evalCovTensor0_metricField]; exact sub_self _

theorem covDerivField_metricField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    covDerivField g (metricField g) = 0 := tensorField0_ext fun _ _ ↦ by
  rw [evalCovTensor0_covDerivField, covTensor0_metricField, evalCovTensor0_zero,
    Pi.zero_apply, evalCovTensor0_zero]

theorem tensor04Act_riemannField_metricField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    tensor04Act g (riemannField g) (metricField g) = 0 := tensorField0_ext fun x v ↦ by
  rw [evalCovTensor0_tensor04Act, Pi.zero_apply, evalCovTensor0_zero, Fin.sum_univ_two,
    show (fun j : Fin 2 ↦ v (Fin.castAdd 2 j)) = ![v 0, v 1] from by
      ext i; fin_cases i <;> [simp [ca2_0]; simp [ca2_1]],
    ca2_0, ca2_1, na2_0, na2_1, upd2_0, upd2_1, evalCovTensor0_metricField_pair,
    evalCovTensor0_metricField_pair, tensor04Endo_riemannField,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg
      x (v 2) (v 3) (v 0) (v 1)]; ring

end T2Curvature

/-! ### 4. Linearity and Leibniz Rules -/

section LinearityAndLeibniz

variable [FiniteDimensional ℝ E]

theorem covDerivField_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ} :
    covDerivField g (0 : TensorField0 I M k) = 0 := tensorField0_ext fun _ _ ↦ by
  rw [evalCovTensor0_covDerivField, (covTensor0 g k).zero, Pi.zero_apply, _root_.zero_apply,
    evalCovTensor0_zero, Pi.zero_apply, evalCovTensor0_zero]
theorem covDerivField_add (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    {S T : TensorField0 I M k} (hS : IsSmoothTensorField0 S) (hT : IsSmoothTensorField0 T) :
    covDerivField g (S + T) = covDerivField g S + covDerivField g T := by
  rw [isSmoothTensorField0_def] at hS hT; refine tensorField0_ext fun x _ ↦ ?_
  simp only [evalCovTensor0_covDerivField, Pi.add_apply, evalCovTensor0_add]
  rw [(covTensor0 g k).isCovariantDerivativeOn.add ((hS x).mdifferentiableAt (by simp))
    ((hT x).mdifferentiableAt (by simp)) (Set.mem_univ x), _root_.add_apply, evalCovTensor0_add]
theorem covDerivField_neg (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T) :
    covDerivField g (-T) = -covDerivField g T := by
  rw [isSmoothTensorField0_def] at hT; refine tensorField0_ext fun x _ ↦ ?_
  simp only [evalCovTensor0_covDerivField, Pi.neg_apply, evalCovTensor0_neg]
  rw [(covTensor0 g k).isCovariantDerivativeOn.neg ((hT x).mdifferentiableAt (by simp))
    (Set.mem_univ x), _root_.neg_apply, evalCovTensor0_neg]
theorem covDerivField_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    {S T : TensorField0 I M k} (hS : IsSmoothTensorField0 S) (hT : IsSmoothTensorField0 T) :
    covDerivField g (S - T) = covDerivField g S - covDerivField g T := by
  rw [isSmoothTensorField0_def] at hS hT; refine tensorField0_ext fun x _ ↦ ?_
  simp only [evalCovTensor0_covDerivField, Pi.sub_apply, evalCovTensor0_sub]
  rw [(covTensor0 g k).isCovariantDerivativeOn.sub ((hS x).mdifferentiableAt (by simp))
    ((hT x).mdifferentiableAt (by simp)) (Set.mem_univ x), _root_.sub_apply, evalCovTensor0_sub]
theorem covDerivField_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) {k : ℕ} {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T) :
    covDerivField g (c • T) = c • covDerivField g T := by
  rw [isSmoothTensorField0_def] at hT; refine tensorField0_ext fun x _ ↦ ?_
  simp only [evalCovTensor0_covDerivField, Pi.smul_apply, evalCovTensor0_smul]
  rw [(covTensor0 g k).isCovariantDerivativeOn.smul_const c ((hT x).mdifferentiableAt (by simp))
    (Set.mem_univ x), _root_.smul_apply, evalCovTensor0_smul]
theorem covDerivField_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {k : ℕ} {T : TensorField0 I M k}
    (hT : IsSmoothTensorField0 T) :
    covDerivField g (f • T) =
      oneFormTensorProd (scalarDiffForm f hf) T + f • covDerivField g T := by
  rw [isSmoothTensorField0_def] at hT; refine tensorField0_ext fun x v ↦ ?_
  rw [evalCovTensor0_covDerivField, Pi.add_apply, evalCovTensor0_add,
    evalCovTensor0_oneFormTensorProd, scalarDiffForm_apply, Pi.smul_apply', evalCovTensor0_smul,
    evalCovTensor0_covDerivField, (covTensor0 g k).covariantDerivative_smul_section_apply
    ((hf x).mdifferentiableAt (by simp)) ((hT x).mdifferentiableAt (by simp)) (v (Fin.last k)),
    evalCovTensor0_add, evalCovTensor0_smul, evalCovTensor0_smul]; ring

theorem kulkarniNomizuTensor0_comm (A B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 A B = kulkarniNomizuTensor0 B A :=
  tensorField0_ext fun _ _ ↦ by simp only [evalCovTensor0_kulkarniNomizuTensor0]; ring
theorem kulkarniNomizuTensor0_add_left (A₁ A₂ B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 (A₁ + A₂) B =
      kulkarniNomizuTensor0 A₁ B + kulkarniNomizuTensor0 A₂ B := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuTensor0, Pi.add_apply, evalCovTensor0_add]; ring
theorem kulkarniNomizuTensor0_add_right (A B₁ B₂ : TensorField0 I M 2) :
    kulkarniNomizuTensor0 A (B₁ + B₂) =
      kulkarniNomizuTensor0 A B₁ + kulkarniNomizuTensor0 A B₂ := by
  simp_rw [kulkarniNomizuTensor0_comm A]; exact kulkarniNomizuTensor0_add_left B₁ B₂ A
theorem kulkarniNomizuTensor0_sub_left (A₁ A₂ B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 (A₁ - A₂) B =
      kulkarniNomizuTensor0 A₁ B - kulkarniNomizuTensor0 A₂ B := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuTensor0, Pi.sub_apply, evalCovTensor0_sub]; ring
theorem kulkarniNomizuTensor0_sub_right (A B₁ B₂ : TensorField0 I M 2) :
    kulkarniNomizuTensor0 A (B₁ - B₂) =
      kulkarniNomizuTensor0 A B₁ - kulkarniNomizuTensor0 A B₂ := by
  simp_rw [kulkarniNomizuTensor0_comm A]; exact kulkarniNomizuTensor0_sub_left B₁ B₂ A
theorem kulkarniNomizuTensor0_smul_left (f : M → ℝ) (A B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 (f • A) B = f • kulkarniNomizuTensor0 A B := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuTensor0, Pi.smul_apply', evalCovTensor0_smul]; ring
theorem kulkarniNomizuTensor0_smul_right (f : M → ℝ) (A B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 A (f • B) = f • kulkarniNomizuTensor0 A B := by
  rw [kulkarniNomizuTensor0_comm, kulkarniNomizuTensor0_smul_left, kulkarniNomizuTensor0_comm]
theorem kulkarniNomizuTensor0_const_smul_left (c : ℝ) (A B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 (c • A) B = c • kulkarniNomizuTensor0 A B := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuTensor0, Pi.smul_apply, evalCovTensor0_smul]; ring
theorem kulkarniNomizuTensor0_const_smul_right (c : ℝ) (A B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 A (c • B) = c • kulkarniNomizuTensor0 A B := by
  rw [kulkarniNomizuTensor0_comm, kulkarniNomizuTensor0_const_smul_left, kulkarniNomizuTensor0_comm]
theorem kulkarniNomizuTensor0_zero_left (B : TensorField0 I M 2) :
    kulkarniNomizuTensor0 (0 : TensorField0 I M 2) B = 0 := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuTensor0, Pi.zero_apply, evalCovTensor0_zero]; ring
theorem kulkarniNomizuTensor0_zero_right (A : TensorField0 I M 2) :
    kulkarniNomizuTensor0 A (0 : TensorField0 I M 2) = 0 := by
  rw [kulkarniNomizuTensor0_comm, kulkarniNomizuTensor0_zero_left]

theorem wedgeTensor04_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : TensorField0 I M 2) : wedgeTensor04 g (A + B) = wedgeTensor04 g A + wedgeTensor04 g B :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_wedgeTensor04, Pi.add_apply, evalCovTensor0_add]; ring
theorem wedgeTensor04_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : TensorField0 I M 2) : wedgeTensor04 g (A - B) = wedgeTensor04 g A - wedgeTensor04 g B :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_wedgeTensor04, Pi.sub_apply, evalCovTensor0_sub]; ring
theorem wedgeTensor04_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (A : TensorField0 I M 2) : wedgeTensor04 g (f • A) = f • wedgeTensor04 g A :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_wedgeTensor04, Pi.smul_apply', evalCovTensor0_smul]; ring
theorem wedgeTensor04_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (A : TensorField0 I M 2) : wedgeTensor04 g (c • A) = c • wedgeTensor04 g A :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_wedgeTensor04, Pi.smul_apply, evalCovTensor0_smul]; ring
theorem wedgeTensor04_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    wedgeTensor04 g (0 : TensorField0 I M 2) = 0 := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_wedgeTensor04, Pi.zero_apply, evalCovTensor0_zero]; ring

theorem tensor04Act_add_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) {k : ℕ} (S T : TensorField0 I M k) :
    tensor04Act g D (S + T) = tensor04Act g D S + tensor04Act g D T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_tensor04Act, Pi.add_apply, evalCovTensor0_add,
    Finset.sum_add_distrib]; ring
theorem tensor04Act_sub_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) {k : ℕ} (S T : TensorField0 I M k) :
    tensor04Act g D (S - T) = tensor04Act g D S - tensor04Act g D T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_tensor04Act, Pi.sub_apply, evalCovTensor0_sub,
    Finset.sum_sub_distrib]; ring
theorem tensor04Act_smul_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (f : M → ℝ) {k : ℕ} (T : TensorField0 I M k) :
    tensor04Act g D (f • T) = f • tensor04Act g D T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_tensor04Act, Pi.smul_apply', evalCovTensor0_smul, ← Finset.mul_sum]
  ring
theorem tensor04Act_const_smul_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (c : ℝ) {k : ℕ} (T : TensorField0 I M k) :
    tensor04Act g D (c • T) = c • tensor04Act g D T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_tensor04Act, Pi.smul_apply, evalCovTensor0_smul, ← Finset.mul_sum]; ring
theorem tensor04Act_zero_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) {k : ℕ} : tensor04Act g D (0 : TensorField0 I M k) = 0 :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_tensor04Act, Pi.zero_apply, evalCovTensor0_zero,
      Finset.sum_const_zero, neg_zero]

private theorem covTensor0_pair_eval
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) {U W : (y : M) → TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (x : M) (Z : TangentSpace I x) :
    mvfderiv I (fun y ↦ evalCovTensor0 (A y) ![U y, W y]) x Z =
      evalCovTensor0 (covTensor0 g 2 A x Z) ![U x, W x] +
        evalCovTensor0 (A x) ![g.leviCivitaConnection U x Z, W x] +
        evalCovTensor0 (A x) ![U x, g.leviCivitaConnection W x Z] := by
  have he := evalCovTensor0_covTensor0_apply g hA (V := ![U, W])
    (fun r ↦ by fin_cases r <;> [exact hU; exact hW]) x Z
  rw [funext fun y ↦ evalCovTensor0_pair_fun U W y,
    show (fun r ↦ ![U, W] r x) = ![U x, W x] from by ext r; fin_cases r <;> rfl,
    Fin.sum_univ_two] at he; simp only [vec2_0, vec2_1, upd2_0, upd2_1] at he; linarith

private theorem covTensor0_quad_eval
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {T : TensorField0 I M 4}
    (hT : IsSmoothTensorField0 T) {V₀ V₁ V₂ V₃ : (y : M) → TangentSpace I y}
    (hV₀ : CMDiff ∞ (T% V₀)) (hV₁ : CMDiff ∞ (T% V₁))
    (hV₂ : CMDiff ∞ (T% V₂)) (hV₃ : CMDiff ∞ (T% V₃)) (x : M) (Z : TangentSpace I x) :
    mvfderiv I (fun y ↦ evalCovTensor0 (T y) ![V₀ y, V₁ y, V₂ y, V₃ y]) x Z =
      evalCovTensor0 (covTensor0 g 4 T x Z) ![V₀ x, V₁ x, V₂ x, V₃ x] +
        evalCovTensor0 (T x) ![g.leviCivitaConnection V₀ x Z, V₁ x, V₂ x, V₃ x] +
        evalCovTensor0 (T x) ![V₀ x, g.leviCivitaConnection V₁ x Z, V₂ x, V₃ x] +
        evalCovTensor0 (T x) ![V₀ x, V₁ x, g.leviCivitaConnection V₂ x Z, V₃ x] +
        evalCovTensor0 (T x) ![V₀ x, V₁ x, V₂ x, g.leviCivitaConnection V₃ x Z] := by
  have he := evalCovTensor0_covTensor0_apply g hT (V := ![V₀, V₁, V₂, V₃])
    (fun r ↦ by fin_cases r <;> assumption) x Z
  rw [show (fun y ↦ evalCovTensor0 (T y) (fun r ↦ ![V₀, V₁, V₂, V₃] r y)) =
      fun y ↦ evalCovTensor0 (T y) ![V₀ y, V₁ y, V₂ y, V₃ y] from
      funext fun y ↦ by congr 1; ext r; fin_cases r <;> rfl,
    show (fun r ↦ ![V₀, V₁, V₂, V₃] r x) = ![V₀ x, V₁ x, V₂ x, V₃ x] from by
      ext r; fin_cases r <;> rfl, Fin.sum_univ_four] at he
  simp only [vec4_0, vec4_1, vec4_2, vec4_3, upd4_0, upd4_1, upd4_2, upd4_3] at he; linarith

theorem covTensor0_kulkarniNomizuTensor0 [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A B : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) (hB : IsSmoothTensorField0 B) (x : M) (Z : TangentSpace I x)
    (v : Fin 4 → TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 4 (kulkarniNomizuTensor0 A B) x Z) v =
      LinearMap.BilinForm.kulkarniNomizu
          (bilinFormOfTensor02 (covTensor0 g 2 A x Z)) (bilinFormOfTensor02 (B x))
          (v 0) (v 1) (v 2) (v 3) +
        LinearMap.BilinForm.kulkarniNomizu
          (bilinFormOfTensor02 (A x)) (bilinFormOfTensor02 (covTensor0 g 2 B x Z))
          (v 0) (v 1) (v 2) (v 3) := by
  obtain ⟨V₀, hV₀, hV₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  obtain ⟨V₁, hV₁, hV₁x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
  obtain ⟨V₂, hV₂, hV₂x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 2)
  obtain ⟨V₃, hV₃, hV₃x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 3)
  rw [show v = ![V₀ x, V₁ x, V₂ x, V₃ x] from by
    ext i; fin_cases i <;> [exact hV₀x.symm; exact hV₁x.symm; exact hV₂x.symm; exact hV₃x.symm]]
  have hq := covTensor0_quad_eval g (hA.kulkarniNomizuTensor0 hB) hV₀ hV₁ hV₂ hV₃ x Z
  let a (U W : (y : M) → TangentSpace I y) : M → ℝ := fun y ↦ evalCovTensor0 (A y) ![U y, W y]
  let b (U W : (y : M) → TangentSpace I y) : M → ℝ := fun y ↦ evalCovTensor0 (B y) ![U y, W y]
  have hfun : (fun y ↦ evalCovTensor0 (kulkarniNomizuTensor0 A B y) ![V₀ y, V₁ y, V₂ y, V₃ y]) =
      (a V₀ V₃ * b V₁ V₂ + a V₁ V₂ * b V₀ V₃) - a V₀ V₂ * b V₁ V₃ - a V₁ V₃ * b V₀ V₂ := by
    ext y; simp only [evalCovTensor0_kulkarniNomizuTensor0, vec4_0, vec4_1, vec4_2, vec4_3,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, a, b]
  have m1 := (pair_mdiffAt hA hV₀ hV₃ x).mul (pair_mdiffAt hB hV₁ hV₂ x)
  have m2 := (pair_mdiffAt hA hV₁ hV₂ x).mul (pair_mdiffAt hB hV₀ hV₃ x)
  have m3 := (pair_mdiffAt hA hV₀ hV₂ x).mul (pair_mdiffAt hB hV₁ hV₃ x)
  have m4 := (pair_mdiffAt hA hV₁ hV₃ x).mul (pair_mdiffAt hB hV₀ hV₂ x)
  rw [hfun, mvfderiv_sub ((m1.add m2).sub m3) m4, mvfderiv_sub (m1.add m2) m3, mvfderiv_add m1 m2,
    mvfderiv_mul (pair_mdiffAt hA hV₀ hV₃ x) (pair_mdiffAt hB hV₁ hV₂ x),
    mvfderiv_mul (pair_mdiffAt hA hV₁ hV₂ x) (pair_mdiffAt hB hV₀ hV₃ x),
    mvfderiv_mul (pair_mdiffAt hA hV₀ hV₂ x) (pair_mdiffAt hB hV₁ hV₃ x),
    mvfderiv_mul (pair_mdiffAt hA hV₁ hV₃ x) (pair_mdiffAt hB hV₀ hV₂ x)] at hq
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hq
  have hcovA {U W : (y : M) → TangentSpace I y} (hU : CMDiff ∞ (T% U))
      (hW : CMDiff ∞ (T% W)) := covTensor0_pair_eval g hA hU hW x Z
  have hcovB {U W : (y : M) → TangentSpace I y} (hU : CMDiff ∞ (T% U))
      (hW : CMDiff ∞ (T% W)) := covTensor0_pair_eval g hB hU hW x Z
  simp only [hcovA hV₀ hV₃, hcovA hV₁ hV₂, hcovA hV₀ hV₂, hcovA hV₁ hV₃,
    hcovB hV₀ hV₃, hcovB hV₁ hV₂, hcovB hV₀ hV₂, hcovB hV₁ hV₃,
    evalCovTensor0_kulkarniNomizuTensor0, LinearMap.BilinForm.kulkarniNomizu_apply,
    bilinFormOfTensor02_apply, vec4_0, vec4_1, vec4_2, vec4_3] at hq ⊢; linarith

end LinearityAndLeibniz

/-! ### 5. Proposition 2.1 (`main.tex:130–134`) -/

section Proposition2_1

variable [FiniteDimensional ℝ E]

private theorem evalCovTensor0_covDerivField_cons2
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : TensorField0 I M 2)
    {x : M} (v : Fin 5 → TangentSpace I x) (r s : Fin 5) :
    evalCovTensor0 (covDerivField g A x)
        (Fin.cons (v r) (Fin.cons (v s) fun j : Fin 1 ↦ v ⟨j.1 + 4, by omega⟩)) =
      evalCovTensor0 (covTensor0 g 2 A x (v (Fin.last 4))) ![v r, v s] := by
  rw [evalCovTensor0_covDerivField]; congr 1; ext i; fin_cases i <;> rfl

/-- Proposition 2.1(i): `∇(∧_A) = ∧_{∇A}` (`main.tex:132`). -/
theorem covDerivField_wedgeTensor04 [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) :
    covDerivField g (wedgeTensor04 g A) = wedgeHigherField g (covDerivField g A) := by
  refine tensorField0_ext fun x v ↦ ?_
  rw [evalCovTensor0_covDerivField, evalCovTensor0_wedgeHigherField]
  obtain ⟨V₀, hV₀, hV₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  obtain ⟨V₁, hV₁, hV₁x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
  obtain ⟨V₂, hV₂, hV₂x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 2)
  obtain ⟨V₃, hV₃, hV₃x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 3)
  have hq := covTensor0_quad_eval g (hA.wedgeTensor04 g) hV₀ hV₁ hV₂ hV₃ x (v (Fin.last 4))
  let a (U W : (y : M) → TangentSpace I y) : M → ℝ := fun y ↦ evalCovTensor0 (A y) ![U y, W y]
  let m (U W : (y : M) → TangentSpace I y) : M → ℝ := fun y ↦ g y (U y) (W y)
  have hMm {U W : (y : M) → TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
      MDiffAt (m U W) x := g.mdifferentiableAt_apply ((hU x).mdifferentiableAt (by simp))
    ((hW x).mdifferentiableAt (by simp))
  have hfun : (fun y ↦ evalCovTensor0 (wedgeTensor04 g A y) ![V₀ y, V₁ y, V₂ y, V₃ y]) =
      a V₁ V₂ * m V₀ V₃ - a V₀ V₂ * m V₁ V₃ := by
    ext y; simp only [evalCovTensor0_wedgeTensor04, vec4_0, vec4_1, vec4_2, vec4_3,
      Pi.sub_apply, Pi.mul_apply, a, m]
  rw [hfun, mvfderiv_sub ((pair_mdiffAt hA hV₁ hV₂ x).mul (hMm hV₀ hV₃))
      ((pair_mdiffAt hA hV₀ hV₂ x).mul (hMm hV₁ hV₃)),
    mvfderiv_mul (pair_mdiffAt hA hV₁ hV₂ x) (hMm hV₀ hV₃),
    mvfderiv_mul (pair_mdiffAt hA hV₀ hV₂ x) (hMm hV₁ hV₃)] at hq
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hq
  have hcovA {U W : (y : M) → TangentSpace I y} (hU : CMDiff ∞ (T% U))
      (hW : CMDiff ∞ (T% W)) := covTensor0_pair_eval g hA hU hW x (v (Fin.last 4))
  have hcovM {U W : (y : M) → TangentSpace I y} (hU : CMDiff ∞ (T% U))
      (hW : CMDiff ∞ (T% W)) :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      ((hU x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp)) (v (Fin.last 4))
  simp only [evalCovTensor0_wedgeTensor04, vec4_0, vec4_1, vec4_2, vec4_3,
    hcovA hV₁ hV₂, hcovA hV₀ hV₂, hcovM hV₀ hV₃, hcovM hV₁ hV₃, m] at hq
  rw [hV₀x, hV₁x, hV₂x, hV₃x] at hq
  rw [show Fin.init v = ![v 0, v 1, v 2, v 3] from by ext i; fin_cases i <;> rfl,
    evalCovTensor0_covDerivField_cons2, evalCovTensor0_covDerivField_cons2]; linarith

/-- Proposition 2.1(i): `∇(g ∧ A) = g ∧ (∇A)` (`main.tex:132`). -/
theorem covDerivField_kulkarniNomizuTensor0_metricField [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) :
    covDerivField g (kulkarniNomizuTensor0 (metricField g) A) =
      kulkarniNomizuHigher (metricField g) (covDerivField g A) := tensorField0_ext fun x v ↦ by
  rw [evalCovTensor0_covDerivField,
    covTensor0_kulkarniNomizuTensor0 g (isSmoothTensorField0_metricField g) hA,
    covTensor0_metricField, evalCovTensor0_kulkarniNomizuHigher,
    show LinearMap.BilinForm.kulkarniNomizu (bilinFormOfTensor02 (0 : CovTensor0 I M 2 x))
      (bilinFormOfTensor02 (A x)) (Fin.init v 0) (Fin.init v 1) (Fin.init v 2) (Fin.init v 3)
      = 0 from by simp [LinearMap.BilinForm.kulkarniNomizu_apply],
    zero_add, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [bilinFormOfTensor02_apply, evalCovTensor0_covDerivField_cons2]; rfl

private theorem tensor04Act_metricField_skew
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (D : TensorField0 I M 4)
    (hDg : tensor04Act g D (metricField g) = 0) {x : M} (u w Z₁ Z₂ : TangentSpace I x) :
    g x (tensor04Endo g D x Z₁ Z₂ u) w + g x u (tensor04Endo g D x Z₁ Z₂ w) = 0 := by
  have h0 : evalCovTensor0 (tensor04Act g D (metricField g) x) ![u, w, Z₁, Z₂] = 0 := by
    rw [hDg, Pi.zero_apply, evalCovTensor0_zero]
  rw [evalCovTensor0_tensor04Act, Fin.sum_univ_two] at h0
  have hcast : (fun j : Fin 2 ↦ ![u, w, Z₁, Z₂] (Fin.castAdd 2 j)) = ![u, w] := by
    ext i; fin_cases i <;> [simp [ca2_0]; simp [ca2_1]]
  simp only [hcast, ca2_0, ca2_1, na2_0, na2_1, vec4_0, vec4_1, vec4_2, vec4_3, upd2_0, upd2_1,
    evalCovTensor0_metricField_pair] at h0; linarith

private theorem evalCovTensor0_tensor04Act_pair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (D : TensorField0 I M 4)
    (A : TensorField0 I M 2) {x : M} (v : Fin 6 → TangentSpace I x) (r s : Fin 6) :
    evalCovTensor0 (tensor04Act g D A x)
        (Fin.cons (v r) (Fin.cons (v s) fun j : Fin 2 ↦ v ⟨j.1 + 4, by omega⟩)) =
      -(evalCovTensor0 (A x) ![tensor04Endo g D x (v 4) (v 5) (v r), v s] +
        evalCovTensor0 (A x) ![v r, tensor04Endo g D x (v 4) (v 5) (v s)]) := by
  set w : Fin 4 → TangentSpace I x :=
    Fin.cons (v r) (Fin.cons (v s) fun j : Fin 2 ↦ v ⟨j.1 + 4, by omega⟩)
  rw [evalCovTensor0_tensor04Act, Fin.sum_univ_two]
  have hcast : (fun j : Fin 2 ↦ w (Fin.castAdd 2 j)) = ![v r, v s] := by
    ext i; fin_cases i <;> rfl
  rw [hcast, upd2_0, upd2_1]; rfl

private theorem evalCovTensor0_tensor04Act_four
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D T : TensorField0 I M 4) {x : M} (v : Fin 6 → TangentSpace I x) :
    evalCovTensor0 (tensor04Act g D T x) v =
      -(evalCovTensor0 (T x) ![tensor04Endo g D x (v 4) (v 5) (v 0), v 1, v 2, v 3] +
        evalCovTensor0 (T x) ![v 0, tensor04Endo g D x (v 4) (v 5) (v 1), v 2, v 3] +
        evalCovTensor0 (T x) ![v 0, v 1, tensor04Endo g D x (v 4) (v 5) (v 2), v 3] +
        evalCovTensor0 (T x) ![v 0, v 1, v 2, tensor04Endo g D x (v 4) (v 5) (v 3)]) := by
  rw [evalCovTensor0_tensor04Act, Fin.sum_univ_four]
  have hcast : (fun j : Fin 4 ↦ v (Fin.castAdd 2 j)) = ![v 0, v 1, v 2, v 3] := by
    ext i; fin_cases i <;> rfl
  rw [hcast, upd4_0, upd4_1, upd4_2, upd4_3]; rfl

/-- Proposition 2.1(ii): `D · (∧_A) = ∧_{D · A}` whenever `D · g = 0` (`main.tex:133`). -/
theorem tensor04Act_wedgeTensor04 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (A : TensorField0 I M 2)
    (hDg : tensor04Act g D (metricField g) = 0) :
    tensor04Act g D (wedgeTensor04 g A) = wedgeHigherField g (tensor04Act g D A) :=
  tensorField0_ext fun x v ↦ by
    have h03 := tensor04Act_metricField_skew g D hDg (v 0) (v 3) (v 4) (v 5)
    have h13 := tensor04Act_metricField_skew g D hDg (v 1) (v 3) (v 4) (v 5)
    rw [evalCovTensor0_tensor04Act_four, evalCovTensor0_wedgeHigherField,
      evalCovTensor0_tensor04Act_pair, evalCovTensor0_tensor04Act_pair]
    simp only [evalCovTensor0_wedgeTensor04, vec4_0, vec4_1, vec4_2, vec4_3]
    linear_combination -evalCovTensor0 (A x) ![v 1, v 2] * h03 +
      evalCovTensor0 (A x) ![v 0, v 2] * h13

/-- Proposition 2.1(ii): `D · (g ∧ A) = g ∧ (D · A)` whenever `D · g = 0` (`main.tex:133`). -/
theorem tensor04Act_kulkarniNomizuTensor0_metricField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (A : TensorField0 I M 2)
    (hDg : tensor04Act g D (metricField g) = 0) :
    tensor04Act g D (kulkarniNomizuTensor0 (metricField g) A) =
      kulkarniNomizuHigher (metricField g) (tensor04Act g D A) := tensorField0_ext fun x v ↦ by
  have h03 := tensor04Act_metricField_skew g D hDg (v 0) (v 3) (v 4) (v 5)
  have h12 := tensor04Act_metricField_skew g D hDg (v 1) (v 2) (v 4) (v 5)
  have h02 := tensor04Act_metricField_skew g D hDg (v 0) (v 2) (v 4) (v 5)
  have h13 := tensor04Act_metricField_skew g D hDg (v 1) (v 3) (v 4) (v 5)
  rw [evalCovTensor0_tensor04Act_four, evalCovTensor0_kulkarniNomizuHigher,
    evalCovTensor0_tensor04Act_pair, evalCovTensor0_tensor04Act_pair,
    evalCovTensor0_tensor04Act_pair, evalCovTensor0_tensor04Act_pair]
  simp only [evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair,
    vec4_0, vec4_1, vec4_2, vec4_3]
  linear_combination -evalCovTensor0 (A x) ![v 1, v 2] * h03 -
    evalCovTensor0 (A x) ![v 0, v 3] * h12 +
    evalCovTensor0 (A x) ![v 1, v 3] * h02 + evalCovTensor0 (A x) ![v 0, v 2] * h13

theorem kulkarniNomizuHigher_add_right (A : TensorField0 I M 2) {m : ℕ}
    (T₁ T₂ : TensorField0 I M (m + 2)) :
    kulkarniNomizuHigher A (T₁ + T₂) =
      kulkarniNomizuHigher A T₁ + kulkarniNomizuHigher A T₂ := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuHigher, Pi.add_apply, evalCovTensor0_add]; ring
theorem kulkarniNomizuHigher_sub_right (A : TensorField0 I M 2) {m : ℕ}
    (T₁ T₂ : TensorField0 I M (m + 2)) :
    kulkarniNomizuHigher A (T₁ - T₂) =
      kulkarniNomizuHigher A T₁ - kulkarniNomizuHigher A T₂ := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuHigher, Pi.sub_apply, evalCovTensor0_sub]; ring
theorem kulkarniNomizuHigher_smul_right (A : TensorField0 I M 2) (f : M → ℝ) {m : ℕ}
    (T : TensorField0 I M (m + 2)) :
    kulkarniNomizuHigher A (f • T) = f • kulkarniNomizuHigher A T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuHigher, Pi.smul_apply', evalCovTensor0_smul]; ring
theorem kulkarniNomizuHigher_const_smul_right (A : TensorField0 I M 2) (c : ℝ) {m : ℕ}
    (T : TensorField0 I M (m + 2)) :
    kulkarniNomizuHigher A (c • T) = c • kulkarniNomizuHigher A T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuHigher, Pi.smul_apply, evalCovTensor0_smul]; ring
theorem kulkarniNomizuHigher_zero_right (A : TensorField0 I M 2) {m : ℕ} :
    kulkarniNomizuHigher A (0 : TensorField0 I M (m + 2)) = 0 := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_kulkarniNomizuHigher, Pi.zero_apply, evalCovTensor0_zero]; ring

omit [FiniteDimensional ℝ E] in
private theorem evalCovTensor0_oneFormTensorProd_cons (π₁ : SmoothForm I M ℝ 1)
    (B : TensorField0 I M 2) {x : M} (v : Fin 5 → TangentSpace I x) (r s : Fin 5) :
    evalCovTensor0 (oneFormTensorProd π₁ B x)
        (Fin.cons (v r) (Fin.cons (v s) fun j : Fin 1 ↦ v ⟨j.1 + 4, by omega⟩)) =
      π₁.1 x ![v (Fin.last 4)] * evalCovTensor0 (B x) ![v r, v s] := by
  set w : Fin 3 → TangentSpace I x :=
    Fin.cons (v r) (Fin.cons (v s) fun j : Fin 1 ↦ v ⟨j.1 + 4, by omega⟩)
  rw [evalCovTensor0_oneFormTensorProd, show w (Fin.last 2) = v (Fin.last 4) from rfl,
    show Fin.init w = ![v r, v s] from by ext i; fin_cases i <;> rfl]

theorem kulkarniNomizuHigher_oneFormTensorProd (A : TensorField0 I M 2)
    (π₁ : SmoothForm I M ℝ 1) (B : TensorField0 I M 2) :
    kulkarniNomizuHigher A (oneFormTensorProd π₁ B) =
      oneFormTensorProd π₁ (kulkarniNomizuTensor0 A B) := tensorField0_ext fun x v ↦ by
  rw [evalCovTensor0_kulkarniNomizuHigher]; simp only [evalCovTensor0_oneFormTensorProd_cons]
  rw [evalCovTensor0_oneFormTensorProd, evalCovTensor0_kulkarniNomizuTensor0,
    show Fin.init v = ![v 0, v 1, v 2, v 3] from by ext i; fin_cases i <;> rfl]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]; ring

theorem wedgeHigherField_add (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ}
    (T₁ T₂ : TensorField0 I M (m + 2)) :
    wedgeHigherField g (T₁ + T₂) = wedgeHigherField g T₁ + wedgeHigherField g T₂ :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_wedgeHigherField, Pi.add_apply, evalCovTensor0_add]; ring
theorem wedgeHigherField_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ}
    (T₁ T₂ : TensorField0 I M (m + 2)) :
    wedgeHigherField g (T₁ - T₂) = wedgeHigherField g T₁ - wedgeHigherField g T₂ :=
  tensorField0_ext fun _ _ ↦ by
    simp only [evalCovTensor0_wedgeHigherField, Pi.sub_apply, evalCovTensor0_sub]; ring
theorem wedgeHigherField_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) {m : ℕ} (T : TensorField0 I M (m + 2)) :
    wedgeHigherField g (f • T) = f • wedgeHigherField g T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_wedgeHigherField, Pi.smul_apply', evalCovTensor0_smul]; ring
theorem wedgeHigherField_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) {m : ℕ} (T : TensorField0 I M (m + 2)) :
    wedgeHigherField g (c • T) = c • wedgeHigherField g T := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_wedgeHigherField, Pi.smul_apply, evalCovTensor0_smul]; ring
theorem wedgeHigherField_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ} :
    wedgeHigherField g (0 : TensorField0 I M (m + 2)) = 0 := tensorField0_ext fun _ _ ↦ by
  simp only [evalCovTensor0_wedgeHigherField, Pi.zero_apply, evalCovTensor0_zero]; ring

theorem wedgeHigherField_oneFormTensorProd
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (π₁ : SmoothForm I M ℝ 1)
    (A : TensorField0 I M 2) :
    wedgeHigherField g (oneFormTensorProd π₁ A) =
      oneFormTensorProd π₁ (wedgeTensor04 g A) := tensorField0_ext fun x v ↦ by
  rw [evalCovTensor0_wedgeHigherField]; simp only [evalCovTensor0_oneFormTensorProd_cons]
  rw [evalCovTensor0_oneFormTensorProd, evalCovTensor0_wedgeTensor04,
    show Fin.init v = ![v 0, v 1, v 2, v 3] from by ext i; fin_cases i <;> rfl]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]; ring

end Proposition2_1

/-! ### 6. Metric Contractions, Injectivity, Eq. `(3.2)`, and Theorem 3.2 -/

section Contractions

variable [FiniteDimensional ℝ E]

/-- Metric trace `Tr_g(A) = g^{ij} A_{ij}` of a `(0, 2)`-tensor field `A`. -/
def traceTensor02 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) : M → ℝ :=
  fun x ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (bilinFormOfTensor02 (A x))

@[simp]
theorem traceTensor02_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) (x : M) :
    traceTensor02 g A x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (bilinFormOfTensor02 (A x)) := by rfl

theorem traceTensor02_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : TensorField0 I M 2) :
    traceTensor02 g (A + B) = traceTensor02 g A + traceTensor02 g B := funext fun x ↦ by
  simp only [traceTensor02_apply, Pi.add_apply, ← LinearMap.BilinForm.metricTrace_add]
  congr 1; ext X Y; simp
theorem traceTensor02_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : TensorField0 I M 2) :
    traceTensor02 g (A - B) = traceTensor02 g A - traceTensor02 g B := funext fun x ↦ by
  simp only [traceTensor02_apply, Pi.sub_apply, ← LinearMap.BilinForm.metricTrace_sub]
  congr 1; ext X Y; simp
theorem traceTensor02_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (A : TensorField0 I M 2) :
    traceTensor02 g (f • A) = f * traceTensor02 g A := funext fun x ↦ by
  simp only [traceTensor02_apply, Pi.mul_apply, ← LinearMap.BilinForm.metricTrace_smul]
  congr 1; ext X Y; simp [Pi.smul_apply']
theorem traceTensor02_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (A : TensorField0 I M 2) :
    traceTensor02 g (c • A) = c • traceTensor02 g A := funext fun x ↦ by
  simp only [traceTensor02_apply, Pi.smul_apply, smul_eq_mul,
    ← LinearMap.BilinForm.metricTrace_smul]
  congr 1; ext X Y; simp
theorem traceTensor02_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    traceTensor02 g (0 : TensorField0 I M 2) = 0 := funext fun x ↦ by
  simp only [traceTensor02_apply, Pi.zero_apply]
  rw [show bilinFormOfTensor02 (0 : CovTensor0 I M 2 x) = 0 from by ext X Y; simp,
    LinearMap.BilinForm.metricTrace_zero]
theorem traceTensor02_metricField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    traceTensor02 g (metricField g) = fun _ ↦ (Module.finrank ℝ E : ℝ) := funext fun x ↦ by
  rw [traceTensor02_apply, bilinFormOfTensor02_metricField,
    LinearMap.BilinForm.metricTrace_self]; rfl
theorem traceTensor02_ricciField [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    traceTensor02 g (ricciField g) = scalarCurv g := funext fun x ↦ by
  rw [traceTensor02_apply, bilinFormOfTensor02_ricciField, scalarCurv_apply,
    ContMDiffNondegenerateMetric.scalarCurvature_def]
theorem traceTensor02_ricciSqField [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    traceTensor02 g (ricciSqField g) = ricciSqTrace g := funext fun x ↦ by
  rw [traceTensor02_apply, ricciSqTrace_apply]

theorem IsSmoothTensorField0.contMDiff_traceTensor02 [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (traceTensor02 g A) :=
  contMDiff_metricTrace_of_isSmoothTensorField0 g hA

private def contractSlice03 {x : M} (D : CovTensor0 I M 4 x)
    (X Y : TangentSpace I x) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun U V ↦ evalCovTensor0 D ![U, X, Y, V])
    (fun U₁ U₂ V ↦ by simpa only [upd4_0] using evalCovTensor0_update_add D ![0, X, Y, V] 0 U₁ U₂)
    (fun c U V ↦ by
      simpa only [upd4_0, smul_eq_mul] using evalCovTensor0_update_smul D ![0, X, Y, V] 0 c U)
    (fun U V₁ V₂ ↦ by simpa only [upd4_3] using evalCovTensor0_update_add D ![U, X, Y, 0] 3 V₁ V₂)
    (fun c U V ↦ by
      simpa only [upd4_3, smul_eq_mul] using evalCovTensor0_update_smul D ![U, X, Y, 0] 3 c V)

/-- Metric contraction `(contractTensor04 g D)(X, Y) = g^{ad} D(e_a, X, Y, e_d)` of a
`(0, 4)`-tensor field `D` in slots `0` and `3`. -/
def contractTensor04 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) : TensorField0 I M 2 :=
  fun x ↦ tensor02OfBilinForm <| LinearMap.mk₂ ℝ
    (fun X Y ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (contractSlice03 (D x) X Y))
    (fun X₁ X₂ Y ↦ by
      rw [← LinearMap.BilinForm.metricTrace_add]; congr 1; ext U V
      simpa only [contractSlice03, LinearMap.mk₂_apply, LinearMap.add_apply, upd4_1] using
        evalCovTensor0_update_add (D x) ![U, 0, Y, V] 1 X₁ X₂)
    (fun c X Y ↦ by
      rw [smul_eq_mul, ← LinearMap.BilinForm.metricTrace_smul]; congr 1; ext U V
      simpa only [contractSlice03, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul,
        upd4_1] using evalCovTensor0_update_smul (D x) ![U, 0, Y, V] 1 c X)
    (fun X Y₁ Y₂ ↦ by
      rw [← LinearMap.BilinForm.metricTrace_add]; congr 1; ext U V
      simpa only [contractSlice03, LinearMap.mk₂_apply, LinearMap.add_apply, upd4_2] using
        evalCovTensor0_update_add (D x) ![U, X, 0, V] 2 Y₁ Y₂)
    (fun c X Y ↦ by
      rw [smul_eq_mul, ← LinearMap.BilinForm.metricTrace_smul]; congr 1; ext U V
      simpa only [contractSlice03, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul,
        upd4_2] using evalCovTensor0_update_smul (D x) ![U, X, 0, V] 2 c Y)

theorem evalCovTensor0_contractTensor04_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (D : TensorField0 I M 4) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (v : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (contractTensor04 g D x) v =
      ∑ i, evalCovTensor0 (D x)
        ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i, v 0, v 1, b i] := by
  change evalCovTensor0 (tensor02OfBilinForm _) v = _
  rw [evalCovTensor0_tensor02OfBilinForm, LinearMap.mk₂_apply,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl

theorem contractTensor04_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D₁ D₂ : TensorField0 I M 4) :
    contractTensor04 g (D₁ + D₂) = contractTensor04 g D₁ + contractTensor04 g D₂ :=
  tensorField0_ext fun x _ ↦ by
    simp only [evalCovTensor0_contractTensor04_eq_sum_dualBasis g _ x (Module.finBasis ℝ _),
      Pi.add_apply, evalCovTensor0_add, Finset.sum_add_distrib]
theorem contractTensor04_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D₁ D₂ : TensorField0 I M 4) :
    contractTensor04 g (D₁ - D₂) = contractTensor04 g D₁ - contractTensor04 g D₂ :=
  tensorField0_ext fun x _ ↦ by
    simp only [evalCovTensor0_contractTensor04_eq_sum_dualBasis g _ x (Module.finBasis ℝ _),
      Pi.sub_apply, evalCovTensor0_sub, Finset.sum_sub_distrib]
theorem contractTensor04_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (D : TensorField0 I M 4) :
    contractTensor04 g (f • D) = f • contractTensor04 g D := tensorField0_ext fun x _ ↦ by
  simp only [evalCovTensor0_contractTensor04_eq_sum_dualBasis g _ x (Module.finBasis ℝ _),
    Pi.smul_apply', evalCovTensor0_smul, ← Finset.mul_sum]
theorem contractTensor04_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (D : TensorField0 I M 4) :
    contractTensor04 g (c • D) = c • contractTensor04 g D := tensorField0_ext fun x _ ↦ by
  simp only [evalCovTensor0_contractTensor04_eq_sum_dualBasis g _ x (Module.finBasis ℝ _),
    Pi.smul_apply, evalCovTensor0_smul, ← Finset.mul_sum]
theorem contractTensor04_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    contractTensor04 g (0 : TensorField0 I M 4) = 0 := tensorField0_ext fun x _ ↦ by
  simp only [evalCovTensor0_contractTensor04_eq_sum_dualBasis g _ x (Module.finBasis ℝ _),
    Pi.zero_apply, evalCovTensor0_zero, Finset.sum_const_zero]

private def slice03Field (D : TensorField0 I M 4) (U₁ U₂ : (x : M) → TangentSpace I x) :
    TensorField0 I M 2 := fun x ↦ tensor02OfBilinForm (contractSlice03 (D x) (U₁ x) (U₂ x))
private theorem evalCovTensor0_slice03Field (D : TensorField0 I M 4)
    (U₁ U₂ : (x : M) → TangentSpace I x) (x : M) (w : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (slice03Field D U₁ U₂ x) w = evalCovTensor0 (D x) ![w 0, U₁ x, U₂ x, w 1] := by
  rw [slice03Field, evalCovTensor0_tensor02OfBilinForm, contractSlice03, LinearMap.mk₂_apply]
private theorem isSmoothTensorField0_slice03Field [T2Space M] {D : TensorField0 I M 4}
    (hD : IsSmoothTensorField0 D) {U₁ U₂ : (x : M) → TangentSpace I x}
    (hU₁ : CMDiff ∞ (T% U₁)) (hU₂ : CMDiff ∞ (T% U₂)) :
    IsSmoothTensorField0 (slice03Field D U₁ U₂) := by
  rw [isSmoothTensorField0_iff_eval]; intro W hW; simp only [evalCovTensor0_slice03Field]
  exact ((isSmoothTensorField0_iff_eval D).mp hD ![W 0, U₁, U₂, W 1]
    (fun r ↦ by fin_cases r <;> [exact hW 0; exact hU₁; exact hU₂; exact hW 1])).congr
      fun x ↦ by congr 1; ext r; fin_cases r <;> rfl
private theorem traceTensor02_slice03Field (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (U₁ U₂ : (x : M) → TangentSpace I x) :
    traceTensor02 g (slice03Field D U₁ U₂) =
      fun x ↦ evalCovTensor0 (contractTensor04 g D x) ![U₁ x, U₂ x] := funext fun x ↦ by
  rw [traceTensor02_apply, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _
      (Module.finBasis ℝ _), evalCovTensor0_contractTensor04_eq_sum_dualBasis g D x
      (Module.finBasis ℝ _)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [bilinFormOfTensor02_apply, evalCovTensor0_slice03Field]; rfl

theorem IsSmoothTensorField0.contractTensor04 [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {D : TensorField0 I M 4}
    (hD : IsSmoothTensorField0 D) :
    IsSmoothTensorField0 (Papers.arxiv_1504_02535.contractTensor04 g D) := by
  rw [isSmoothTensorField0_iff_eval]; intro U hU
  refine ((isSmoothTensorField0_slice03Field hD (hU 0) (hU 1)).contMDiff_traceTensor02 g).congr
    fun x ↦ ?_
  rw [traceTensor02_slice03Field]; congr 1; ext i; fin_cases i <;> rfl

theorem contractTensor04_riemannField [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    contractTensor04 g (riemannField g) = ricciField g := tensorField0_ext fun x v ↦ by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [evalCovTensor0_contractTensor04_eq_sum_dualBasis g (riemannField g) x b,
    evalCovTensor0_ricciField,
    ContMDiffNondegenerateMetric.ricciTensor_eq_metricTrace g g.leviCivitaConnection x (v 0) (v 1),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [evalCovTensor0_riemannField]; rfl

private theorem sum_dualBasis_mul_eq_compRight
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A B : TensorField0 I M 2)
    (hAsymm : ∀ (x : M) (X Y : TangentSpace I x),
      evalCovTensor0 (A x) ![X, Y] = evalCovTensor0 (A x) ![Y, X])
    {x : M} (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (v : Fin 2 → TangentSpace I x) :
    (∑ i, evalCovTensor0 (A x) ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i, v 1] *
        evalCovTensor0 (B x) ![v 0, b i]) =
      evalCovTensor0 (tensor02OfBilinForm ((bilinFormOfTensor02 (B x)).compRight
        (metricEndo g A x))) v := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hdd := LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
  have hrep : ∑ i, g x (metricEndo g A x (v 1)) (d i) • b i = metricEndo g A x (v 1) := by
    conv_rhs => rw [← b.sum_repr (metricEndo g A x (v 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← hdd, LinearMap.BilinForm.dualBasis_repr_apply]; rfl
  rw [evalCovTensor0_tensor02OfBilinForm, LinearMap.BilinForm.compRight_apply,
    bilinFormOfTensor02_apply, show (∑ i, evalCovTensor0 (A x) ![d i, v 1] *
      evalCovTensor0 (B x) ![v 0, b i]) = ∑ i, bilinFormOfTensor02 (B x) (v 0)
        (g x (metricEndo g A x (v 1)) (d i) • b i) from Finset.sum_congr rfl fun i _ ↦ by
      rw [hAsymm x (d i) (v 1), ← apply_metricEndo_apply g A x (v 1) (d i),
        (bilinFormOfTensor02 (B x) (v 0)).map_smul, smul_eq_mul, bilinFormOfTensor02_apply,
        mul_comm], ← map_sum, hrep, bilinFormOfTensor02_apply]

private theorem sum_dualBasis_trace_mul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : TensorField0 I M 2) {x : M}
    (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x)) (c : ℝ) :
    (∑ i, evalCovTensor0 (A x) ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i, b i] * c) =
      traceTensor02 g A x * c := by
  rw [← Finset.sum_mul, traceTensor02_apply,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  simp only [bilinFormOfTensor02_apply]

theorem contractTensor04_kulkarniNomizuTensor0_symm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A B : TensorField0 I M 2)
    (hAsymm : ∀ (x : M) (X Y : TangentSpace I x),
      evalCovTensor0 (A x) ![X, Y] = evalCovTensor0 (A x) ![Y, X])
    (hBsymm : ∀ (x : M) (X Y : TangentSpace I x),
      evalCovTensor0 (B x) ![X, Y] = evalCovTensor0 (B x) ![Y, X]) :
    contractTensor04 g (kulkarniNomizuTensor0 A B) =
      traceTensor02 g A • B + traceTensor02 g B • A -
        (fun x ↦ tensor02OfBilinForm ((bilinFormOfTensor02 (B x)).compRight (metricEndo g A x))) -
        (fun x ↦ tensor02OfBilinForm
          ((bilinFormOfTensor02 (A x)).compRight (metricEndo g B x))) := by
  refine tensorField0_ext fun x v ↦ ?_
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [evalCovTensor0_contractTensor04_eq_sum_dualBasis g (kulkarniNomizuTensor0 A B) x b]
  simp only [evalCovTensor0_kulkarniNomizuTensor0, vec4_0, vec4_1, vec4_2, vec4_3,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  have h1 := sum_dualBasis_trace_mul g A b (evalCovTensor0 (B x) v)
  have h2 := sum_dualBasis_trace_mul g B b (evalCovTensor0 (A x) v)
  simp only [mul_comm _ (evalCovTensor0 (A x) v)] at h2
  have h3 := sum_dualBasis_mul_eq_compRight g A B hAsymm b v
  have h4 := sum_dualBasis_mul_eq_compRight g B A hBsymm b v
  simp only [mul_comm (evalCovTensor0 (B x) _)] at h4
  rw [hv, h1, h2, h3, h4]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply',
    evalCovTensor0_sub, evalCovTensor0_add, evalCovTensor0_smul]; ring

theorem contractTensor04_ricci_wedge_ricci [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    contractTensor04 g (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) =
      (fun x ↦ 2 * scalarCurv g x) • ricciField g - (2 : ℝ) • ricciSqField g := by
  rw [contractTensor04_kulkarniNomizuTensor0_symm g (ricciField g) (ricciField g)
    (evalCovTensor0_ricciField_swap g) (evalCovTensor0_ricciField_swap g)]
  refine tensorField0_ext fun x v ↦ ?_
  have hs := (evalCovTensor0_secondLevelTensor g (ricciField g) x ![v 1, v 0]).symm
  simp only [vec2_0, vec2_1] at hs
  have hcomp : evalCovTensor0 (tensor02OfBilinForm ((bilinFormOfTensor02 (ricciField g x)).compRight
      (metricEndo g (ricciField g) x))) v = evalCovTensor0 (ricciSqField g x) v := by
    rw [evalCovTensor0_tensor02OfBilinForm, LinearMap.BilinForm.compRight_apply,
      bilinFormOfTensor02_apply, evalCovTensor0_ricciField_swap g x (v 0), hs, ← ricciSqField_def,
      evalCovTensor0_ricciSqField_swap g x]; congr 1; ext i; fin_cases i <;> rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.smul_apply, evalCovTensor0_sub,
    evalCovTensor0_add, evalCovTensor0_smul, hcomp, traceTensor02_ricciField]; ring

theorem contractTensor04_metric_wedge_symm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : TensorField0 I M 2)
    (hAsymm : ∀ (x : M) (X Y : TangentSpace I x),
      evalCovTensor0 (A x) ![X, Y] = evalCovTensor0 (A x) ![Y, X]) :
    contractTensor04 g (kulkarniNomizuTensor0 (metricField g) A) =
      ((Module.finrank ℝ E : ℝ) - 2) • A + traceTensor02 g A • metricField g := by
  rw [contractTensor04_kulkarniNomizuTensor0_symm g (metricField g) A
    (evalCovTensor0_metricField_swap g) hAsymm]
  refine tensorField0_ext fun x v ↦ ?_
  have hc1 : evalCovTensor0 (tensor02OfBilinForm ((bilinFormOfTensor02 (A x)).compRight
      (metricEndo g (metricField g) x))) v = evalCovTensor0 (A x) v := by
    rw [evalCovTensor0_tensor02OfBilinForm, LinearMap.BilinForm.compRight_apply,
      bilinFormOfTensor02_apply, metricEndo_def, bilinFormOfTensor02_metricField,
      LinearMap.BilinForm.metricOp_self, LinearMap.id_apply]; congr 1; ext i; fin_cases i <;> rfl
  have hc2 : evalCovTensor0 (tensor02OfBilinForm ((bilinFormOfTensor02 (metricField g x)).compRight
      (metricEndo g A x))) v = evalCovTensor0 (A x) v := by
    rw [evalCovTensor0_tensor02OfBilinForm, LinearMap.BilinForm.compRight_apply,
      bilinFormOfTensor02_apply, evalCovTensor0_metricField_swap g x (v 0),
      evalCovTensor0_metricField_pair, apply_metricEndo_apply, hAsymm]
    congr 1; ext i; fin_cases i <;> rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.smul_apply, evalCovTensor0_sub,
    evalCovTensor0_add, evalCovTensor0_smul, hc1, hc2, traceTensor02_metricField]; ring

theorem contractTensor04_metric_wedge_ricci [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    contractTensor04 g (kulkarniNomizuTensor0 (metricField g) (ricciField g)) =
      ((Module.finrank ℝ E : ℝ) - 2) • ricciField g + scalarCurv g • metricField g := by
  rw [contractTensor04_metric_wedge_symm g (ricciField g) (evalCovTensor0_ricciField_swap g),
    traceTensor02_ricciField]

theorem contractTensor04_metric_wedge_metric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    contractTensor04 g (kulkarniNomizuTensor0 (metricField g) (metricField g)) =
      (2 * ((Module.finrank ℝ E : ℝ) - 1)) • metricField g := by
  rw [contractTensor04_metric_wedge_symm g (metricField g) (evalCovTensor0_metricField_swap g),
    traceTensor02_metricField]; exact tensorField0_ext fun _ _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply', Pi.smul_apply, evalCovTensor0_add,
      evalCovTensor0_smul]; ring

theorem contractTensor04_wedgeTensor04
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : TensorField0 I M 2) :
    contractTensor04 g (wedgeTensor04 g A) = ((Module.finrank ℝ E : ℝ) - 1) • A := by
  refine tensorField0_ext fun x v ↦ ?_
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [evalCovTensor0_contractTensor04_eq_sum_dualBasis g (wedgeTensor04 g A) x b]
  simp only [evalCovTensor0_wedgeTensor04, vec4_0, vec4_1, vec4_2, vec4_3,
    Finset.sum_sub_distrib, Pi.smul_apply, evalCovTensor0_smul]
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  have h1 : (∑ i, evalCovTensor0 (A x) ![v 0, v 1] * g x (d i) (b i)) =
      (Module.finrank ℝ E : ℝ) * evalCovTensor0 (A x) v := by
    have hs := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (g x).toBilinForm
      (g.nondegenerate x) (g x).toBilinForm b
    rw [LinearMap.BilinForm.metricTrace_self] at hs; rw [← Finset.mul_sum, hv, mul_comm]; congr 1
    change ∑ i, (g x).toBilinForm (d i) (b i) = _; rw [← hs]; rfl
  have h2 : (∑ i, evalCovTensor0 (A x) ![d i, v 1] * g x (v 0) (b i)) = evalCovTensor0 (A x) v := by
    have hrep : v 0 = ∑ i, g x (v 0) (b i) • d i := by
      conv_lhs => rw [← d.sum_repr (v 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.BilinForm.dualBasis_repr_apply]; rfl
    rw [show (∑ i, evalCovTensor0 (A x) ![d i, v 1] * g x (v 0) (b i)) =
        ∑ i, bilinFormOfTensor02 (A x) (g x (v 0) (b i) • d i) (v 1) from Finset.sum_congr rfl
          fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, bilinFormOfTensor02_apply,
            mul_comm], ← LinearMap.sum_apply, ← map_sum, ← hrep, bilinFormOfTensor02_apply, hv]
  rw [h1, h2]; ring

/-! ### Injectivity Corollaries -/

omit [FiniteDimensional ℝ E] in
private theorem eq_zero_of_const_smul_eq_zero {k : ℕ} {c : ℝ} (hc : c ≠ 0)
    {A : TensorField0 I M k} (h : c • A = 0) : A = 0 := tensorField0_ext fun x v ↦ by
  have hv := congrArg (fun T ↦ evalCovTensor0 (T x) v) h
  simp only [Pi.smul_apply, evalCovTensor0_smul, Pi.zero_apply, evalCovTensor0_zero,
    mul_eq_zero] at hv; rw [Pi.zero_apply, evalCovTensor0_zero]; exact hv.resolve_left hc

theorem wedgeTensor04_eq_zero_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 2 ≤ Module.finrank ℝ E) (A : TensorField0 I M 2) :
    wedgeTensor04 g A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact wedgeTensor04_zero g⟩
  have h2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  exact eq_zero_of_const_smul_eq_zero (c := (Module.finrank ℝ E : ℝ) - 1) (by linarith)
    (by rw [← contractTensor04_wedgeTensor04 g A, h, contractTensor04_zero])

theorem kulkarniNomizuTensor0_metricField_eq_zero_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) {A : TensorField0 I M 2}
    (hAsymm : ∀ (x : M) (X Y : TangentSpace I x),
      evalCovTensor0 (A x) ![X, Y] = evalCovTensor0 (A x) ![Y, X]) :
    kulkarniNomizuTensor0 (metricField g) A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact kulkarniNomizuTensor0_zero_right (metricField g)⟩
  have hc : ((Module.finrank ℝ E : ℝ) - 2) • A + traceTensor02 g A • metricField g = 0 := by
    rw [← contractTensor04_metric_wedge_symm g A hAsymm, h, contractTensor04_zero]
  have htr := congrArg (traceTensor02 g) hc
  rw [traceTensor02_zero, traceTensor02_add, traceTensor02_const_smul, traceTensor02_smul,
    traceTensor02_metricField] at htr
  have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have htr0 : traceTensor02 g A = 0 := funext fun x ↦ by
    have htx := congrFun htr x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul] at htx
    exact (mul_eq_zero.mp (by linarith :
      2 * ((Module.finrank ℝ E : ℝ) - 1) * traceTensor02 g A x = 0)).resolve_left (by linarith)
  rw [htr0, zero_smul, add_zero] at hc
  exact eq_zero_of_const_smul_eq_zero (c := (Module.finrank ℝ E : ℝ) - 2) (by linarith) hc

/-! ### Commutation with Levi-Civita Covariant Differentiation -/

theorem mvfderiv_traceTensor02_eq [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {A : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) (x : M) (Z : TangentSpace I x) :
    mvfderiv I (traceTensor02 g A) x Z =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (bilinFormOfTensor02 (covTensor0 g 2 A x Z)) := by
  obtain ⟨D, F, hD, hF, hev⟩ := exists_local_dualFrame g x
  have htr_ev : traceTensor02 g A =ᶠ[𝓝 x] fun y ↦ ∑ i, evalCovTensor0 (A y) ![D i y, F i y] := by
    filter_upwards [hev] with y ⟨_, htr, _⟩
    rw [traceTensor02_apply, htr (bilinFormOfTensor02 (A y))]; simp only [bilinFormOfTensor02_apply]
  rw [htr_ev.mvfderiv_eq,
    TauCeti.mvfderiv_fun_sum (u := Finset.univ) fun i _ ↦ pair_mdiffAt hA (hD i) (hF i) x]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rcases hev.self_of_nhds with ⟨_, htr_x, hrepD_x, hrepF_x⟩
  simp_rw [fun i ↦ covTensor0_pair_eval g hA (hD i) (hF i) x Z]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    htr_x (bilinFormOfTensor02 (covTensor0 g 2 A x Z))]; simp only [bilinFormOfTensor02_apply]
  have hrel (i j : Fin (Module.finrank ℝ E)) :
      g x (g.leviCivitaConnection (D i) x Z) (F j x) +
        g x (D i x) (g.leviCivitaConnection (F j) x Z) = 0 := by
    have hconst : (fun y ↦ g y (D i y) (F j y)) =ᶠ[𝓝 x] fun _ ↦ if j = i then (1 : ℝ) else 0 :=
      hev.mono fun y ⟨hdg, _⟩ ↦ hdg i j
    have hd := congrArg (fun φ ↦ φ Z) (hconst.mvfderiv_eq (I := I))
    rwa [mvfderiv_const, _root_.zero_apply,
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        ((hD i x).mdifferentiableAt (by simp)) ((hF j x).mdifferentiableAt (by simp)) Z] at hd
  have hs1 (i) : evalCovTensor0 (A x) ![g.leviCivitaConnection (D i) x Z, F i x] =
      ∑ k, g x (g.leviCivitaConnection (D i) x Z) (F k x) *
        evalCovTensor0 (A x) ![D k x, F i x] := by
    conv_lhs => rw [hrepD_x (g.leviCivitaConnection (D i) x Z)]
    rw [← bilinFormOfTensor02_apply]; simp only [map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, bilinFormOfTensor02_apply]
  have hs2 (k) : evalCovTensor0 (A x) ![D k x, g.leviCivitaConnection (F k) x Z] =
      ∑ i, g x (D i x) (g.leviCivitaConnection (F k) x Z) *
        evalCovTensor0 (A x) ![D k x, F i x] := by
    conv_lhs => rw [hrepF_x (g.leviCivitaConnection (F k) x Z)]
    rw [← bilinFormOfTensor02_apply]; simp only [map_sum, map_smul, smul_eq_mul,
      bilinFormOfTensor02_apply]
  rw [add_assoc, show (∑ i, evalCovTensor0 (A x) ![g.leviCivitaConnection (D i) x Z, F i x]) +
      (∑ k, evalCovTensor0 (A x) ![D k x, g.leviCivitaConnection (F k) x Z]) = 0 from by
    simp_rw [hs1, hs2]; conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun k _ ↦ by
      have hk := hrel i k; linear_combination evalCovTensor0 (A x) ![D k x, F i x] * hk, add_zero]

theorem covTensor0_contractTensor04_eq [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {D : TensorField0 I M 4}
    (hD : IsSmoothTensorField0 D) (x : M) (Z X Y : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 2 (contractTensor04 g D) x Z) ![X, Y] =
      ∑ i, evalCovTensor0 (covTensor0 g 4 D x Z)
        ![(g x).toBilinForm.dualBasis (g.nondegenerate x)
          (Module.finBasis ℝ (TangentSpace I x)) i,
          X, Y, Module.finBasis ℝ (TangentSpace I x) i] := by
  obtain ⟨VX, hVX, hVXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X
  obtain ⟨VY, hVY, hVYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ Y
  let S := slice03Field D VX VY
  have hS : IsSmoothTensorField0 S := isSmoothTensorField0_slice03Field hD hVX hVY
  have hm := mvfderiv_traceTensor02_eq g hS x Z; rw [traceTensor02_slice03Field] at hm
  have heL := covTensor0_pair_eval g (hD.contractTensor04 g) hVX hVY x Z; rw [hm] at heL
  have hS_cov (U V : TangentSpace I x) :
      evalCovTensor0 (covTensor0 g 2 S x Z) ![U, V] =
        evalCovTensor0 (covTensor0 g 4 D x Z) ![U, X, Y, V] +
          evalCovTensor0 (D x) ![U, g.leviCivitaConnection VX x Z, Y, V] +
          evalCovTensor0 (D x) ![U, X, g.leviCivitaConnection VY x Z, V] := by
    obtain ⟨VU, hVU, hVUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ U
    obtain ⟨VV, hVV, hVVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ V
    have hS1 := covTensor0_pair_eval g hS hVU hVV x Z
    have hD1 := covTensor0_quad_eval g hD hVU hVX hVY hVV x Z
    simp only [S, evalCovTensor0_slice03Field, vec2_0, vec2_1] at hS1
    rw [hS1, hVUx, hVVx, hVXx, hVYx] at hD1; linarith
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b] at heL
  have hsum : (∑ i, (bilinFormOfTensor02 (covTensor0 g 2 S x Z))
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i)) =
      (∑ i, evalCovTensor0 (covTensor0 g 4 D x Z)
          ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i, X, Y, b i]) +
        evalCovTensor0 (contractTensor04 g D x) ![g.leviCivitaConnection VX x Z, Y] +
        evalCovTensor0 (contractTensor04 g D x) ![X, g.leviCivitaConnection VY x Z] := by
    simp only [bilinFormOfTensor02_apply, hS_cov, Finset.sum_add_distrib,
      evalCovTensor0_contractTensor04_eq_sum_dualBasis g D x b]; rfl
  rw [hVXx, hVYx, hsum] at heL; linarith

/-! ### Eq. `(3.2)` and Theorem 3.2 -/

/-- Eq. `(3.2)` (`main.tex:222–225`): contracting `SGK_n` gives
`∇S = -2 Φ ⊗ S² + (Π + 2 κ Φ + (n - 2) Ψ) ⊗ S + (κ Ψ + 2 (n - 1) Θ) ⊗ g`. -/
theorem covDerivField_ricciField_of_isSGKWith [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    covDerivField g (ricciField g) =
      oneFormTensorProd ((-2 : ℝ) • Φ₁) (ricciSqField g) +
        oneFormTensorProd (π₁ + smulOneForm (fun x ↦ 2 * scalarCurv g x)
            (contMDiff_const.mul (contMDiff_scalarCurv g)) Φ₁ +
          ((Module.finrank ℝ E : ℝ) - 2) • Ψ₁) (ricciField g) +
        oneFormTensorProd (smulOneForm (scalarCurv g) (contMDiff_scalarCurv g) Ψ₁ +
          (2 * ((Module.finrank ℝ E : ℝ) - 1)) • Θ₁) (metricField g) := by
  rw [isSGKWith_def, isTensorSGKWith_def] at h; refine tensorField0_ext fun x v ↦ ?_
  let Z := v (Fin.last 2)
  let D' : TensorField0 I M 4 := π₁.1 x ![Z] • riemannField g +
    Φ₁.1 x ![Z] • kulkarniNomizuTensor0 (ricciField g) (ricciField g) +
    Ψ₁.1 x ![Z] • kulkarniNomizuTensor0 (metricField g) (ricciField g) +
    Θ₁.1 x ![Z] • kulkarniNomizuTensor0 (metricField g) (metricField g)
  have hcov : covTensor0 g 4 (riemannField g) x Z = D' x := covTensor0_ext fun u ↦ by
    have hev := congrArg (fun T ↦ evalCovTensor0 (T x) (Fin.snoc u Z)) h
    simpa only [evalCovTensor0_covDerivField, Pi.add_apply, evalCovTensor0_add,
      evalCovTensor0_oneFormTensorProd, Fin.snoc_last, Fin.init_snoc, Pi.smul_apply,
      evalCovTensor0_smul, D'] using hev
  have hc : covTensor0 g 2 (ricciField g) x Z = contractTensor04 g D' x := covTensor0_ext fun u ↦ by
    rw [show u = ![u 0, u 1] from by ext i; fin_cases i <;> rfl, ← contractTensor04_riemannField g,
      covTensor0_contractTensor04_eq g (isSmoothTensorField0_riemannField g) x Z (u 0) (u 1),
      evalCovTensor0_contractTensor04_eq_sum_dualBasis g D' x (Module.finBasis ℝ _), hcov]; rfl
  rw [evalCovTensor0_covDerivField, hc]; dsimp only [D']
  rw [contractTensor04_add, contractTensor04_add, contractTensor04_add,
    contractTensor04_const_smul, contractTensor04_const_smul, contractTensor04_const_smul,
    contractTensor04_const_smul, contractTensor04_riemannField, contractTensor04_ricci_wedge_ricci,
    contractTensor04_metric_wedge_ricci, contractTensor04_metric_wedge_metric]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, evalCovTensor0_add,
    evalCovTensor0_sub, evalCovTensor0_smul, evalCovTensor0_oneFormTensorProd,
    SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smulOneForm_apply, smul_eq_mul]; ring

/-- Theorem 3.2 (`main.tex:255–259`): on an `SGK_n` manifold, `dκ` satisfies
`dκ = κ Π + 2 (κ² - κ⁽²⁾) Φ + 2 (n - 1) (κ Ψ + n Θ)`. -/
theorem scalarDiffForm_scalarCurv_of_isSGKWith [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    scalarDiffForm (scalarCurv g) (contMDiff_scalarCurv g) =
      smulOneForm (scalarCurv g) (contMDiff_scalarCurv g) π₁ +
        smulOneForm (fun x ↦ 2 * (scalarCurv g x ^ 2 - ricciSqTrace g x))
          (contMDiff_const.mul (((contMDiff_scalarCurv g).pow 2).sub (contMDiff_ricciSqTrace g)))
          Φ₁ +
        (2 * ((Module.finrank ℝ E : ℝ) - 1)) •
          (smulOneForm (scalarCurv g) (contMDiff_scalarCurv g) Ψ₁ +
            (Module.finrank ℝ E : ℝ) • Θ₁) := by
  refine smoothForm_one_ext fun x Z ↦ ?_
  rw [scalarDiffForm_apply, show mvfderiv I (scalarCurv g) x Z =
      mvfderiv I (traceTensor02 g (ricciField g)) x Z from by rw [traceTensor02_ricciField],
    mvfderiv_traceTensor02_eq g (isSmoothTensorField0_ricciField g) x Z]
  let cS2 : ℝ := -2 * Φ₁.1 x ![Z]; let cS : ℝ := π₁.1 x ![Z] + 2 * scalarCurv g x * Φ₁.1 x ![Z] +
    ((Module.finrank ℝ E : ℝ) - 2) * Ψ₁.1 x ![Z]
  let cg : ℝ := scalarCurv g x * Ψ₁.1 x ![Z] + 2 * ((Module.finrank ℝ E : ℝ) - 1) * Θ₁.1 x ![Z]
  have hbil : bilinFormOfTensor02 (covTensor0 g 2 (ricciField g) x Z) =
      cS2 • bilinFormOfTensor02 (ricciSqField g x) + cS • bilinFormOfTensor02 (ricciField g x) +
        cg • bilinFormOfTensor02 (metricField g x) := by
    ext X Y
    have hev := congrArg (fun T ↦ evalCovTensor0 (T x) ![X, Y, Z])
      (covDerivField_ricciField_of_isSGKWith g h)
    have hl : ![X, Y, Z] (Fin.last 2) = Z := rfl
    have hi : Fin.init ![X, Y, Z] = ![X, Y] := by ext i; fin_cases i <;> rfl
    rw [evalCovTensor0_covDerivField, hl, hi] at hev; rw [bilinFormOfTensor02_apply, hev]
    simp only [LinearMap.BilinForm.add_apply, LinearMap.smul_apply, bilinFormOfTensor02_apply,
      Pi.add_apply, Pi.smul_apply, evalCovTensor0_add, evalCovTensor0_oneFormTensorProd, hl, hi,
      SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smulOneForm_apply, smul_eq_mul, cS2, cS, cg]
  rw [hbil, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, ← traceTensor02_apply, traceTensor02_ricciSqField,
    ← traceTensor02_apply, traceTensor02_ricciField, ← traceTensor02_apply,
    traceTensor02_metricField]
  simp only [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smulOneForm_apply, smul_eq_mul, cS2, cS, cg]; ring

end Contractions
end
end Papers.arxiv_1504_02535
