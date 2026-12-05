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

public import Papers.arxiv_1504_02535.TensorBundle
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

/-!
# Preliminary Tensor Operators and Classical Curvature Tensors

Smooth `1`-form operations, `(0, 2)`-tensor bilinear forms, Kulkarni-Nomizu and `∧_A` operators,
second-level symmetric tensors `A²` and `S²`, scalar curvature `κ`, second-level Ricci trace
`κ⁽²⁾`, and classical curvature tensors `R`, `C`, `P`, `W`, `K` on smooth semi-Riemannian
manifolds under standard Lean axioms, formalizing Section 2 (`lines 65–97`) of Absos Ali Shaikh,
Indranil Roy, and Haradhan Kundu, *On super generalized recurrent manifolds*, `arXiv:1504.02535v1`.

## Source correspondence

`main.tex` (`arXiv:1504.02535v1`), Section 2 (lines 65–97):
- Exterior product and codirectionality (`lines 69–73`): `oneFormWedge`, `IsCodirectional`.
- Kulkarni-Nomizu product, Eq. `(2.1)` (`lines 75–80`): `kulkarniNomizuTensor0`.
- Operators `mathscr{A}`, `X ∧_A Y`, `∧_A`, `A²`, `S`, `S²`, `κ`, `κ⁽²⁾` (`lines 82–90, 251`):
  `metricEndo`, `wedgeEndo`, `wedgeTensor04`, `secondLevelTensor`, `ricciField`, `ricciSqField`,
  `scalarCurv`, `ricciSqTrace`.
- Curvature tensors `R`, `C`, `P`, `W`, `K` (`lines 92–97`): `riemannField`, `conformalCurvature`,
  `projectiveCurvature`, `concircularCurvature`, `conharmonicCurvature`.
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

/-! ### 1. Smooth `1`-Forms, Exterior Operations, and Tensor Products -/

/-- View a smooth `1`-form `Π ∈ χ*(M)` as a `(0, 1)`-tensor field. -/
def oneFormToTensor0 (π₁ : SmoothForm I M ℝ 1) : TensorField0 I M 1 :=
  fun x ↦ ofCovTensor0OneCLM (SmoothForm.degreeOneEquiv π₁ x)

@[simp]
theorem evalCovTensor0_oneFormToTensor0 (π₁ : SmoothForm I M ℝ 1) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    evalCovTensor0 (oneFormToTensor0 π₁ x) v = π₁.1 x ![v 0] := by
  rw [evalCovTensor0_one]
  exact SmoothForm.degreeOneEquiv_apply_apply_vec π₁ x (v 0)

theorem isSmoothTensorField0_oneFormToTensor0 (π₁ : SmoothForm I M ℝ 1) :
    IsSmoothTensorField0 (oneFormToTensor0 π₁) := by
  rw [isSmoothTensorField0_def]
  exact (SmoothForm.degreeOneEquiv π₁).contMDiff

/-- Tensor product `Π ⊗ Φ` of two smooth `1`-forms as a `(0, 2)`-tensor field
(`main.tex:70, 207`). -/
def oneFormTensorBilin (π₁ Φ₁ : SmoothForm I M ℝ 1) : TensorField0 I M 2 :=
  fun x ↦ ofCovTensor0SuccSuccCLM
    ((SmoothForm.degreeOneEquiv Φ₁ x).smulRight
      (ofCovTensor0OneCLM (SmoothForm.degreeOneEquiv π₁ x)))

@[simp]
theorem evalCovTensor0_oneFormTensorBilin (π₁ Φ₁ : SmoothForm I M ℝ 1) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (oneFormTensorBilin π₁ Φ₁ x) v = π₁.1 x ![v 0] * Φ₁.1 x ![v 1] := by
  rw [evalCovTensor0_succ_succ]
  change evalCovTensor0 ((SmoothForm.degreeOneEquiv Φ₁ x (v 1)) •
    ofCovTensor0OneCLM (SmoothForm.degreeOneEquiv π₁ x)) (Fin.init v) = _
  rw [evalCovTensor0_smul, evalCovTensor0_one]
  change SmoothForm.degreeOneEquiv Φ₁ x (v 1) * SmoothForm.degreeOneEquiv π₁ x (v 0) = _
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
  ring

theorem isSmoothTensorField0_oneFormTensorBilin [FiniteDimensional ℝ E] [T2Space M]
    (π₁ Φ₁ : SmoothForm I M ℝ 1) :
    IsSmoothTensorField0 (oneFormTensorBilin π₁ Φ₁) := by
  rw [isSmoothTensorField0_iff_eval]
  intro V hV
  simp only [evalCovTensor0_oneFormTensorBilin]
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ π₁.1 x ![V 0 x]) := by
    simpa using (isSmoothTensorField0_iff_eval (oneFormToTensor0 π₁)).mp
      (isSmoothTensorField0_oneFormToTensor0 π₁) ![V 0] (fun i ↦ by fin_cases i; exact hV 0)
  have h2 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Φ₁.1 x ![V 1 x]) := by
    simpa using (isSmoothTensorField0_iff_eval (oneFormToTensor0 Φ₁)).mp
      (isSmoothTensorField0_oneFormToTensor0 Φ₁) ![V 1] (fun i ↦ by fin_cases i; exact hV 1)
  exact h1.mul h2

/-- Exterior product `Π ∧ Φ = (1 / 2) (Π ⊗ Φ - Φ ⊗ Π)` of smooth `1`-forms following the half-wedge
normalization in `main.tex:70`. -/
def oneFormWedge (π₁ Φ₁ : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 2 :=
  (2⁻¹ : ℝ) • SmoothForm.wedge π₁ Φ₁

theorem oneFormWedge_def (π₁ Φ₁ : SmoothForm I M ℝ 1) :
    oneFormWedge π₁ Φ₁ = (2⁻¹ : ℝ) • SmoothForm.wedge π₁ Φ₁ := by
  rfl

@[simp]
theorem oneFormWedge_apply (π₁ Φ₁ : SmoothForm I M ℝ 1) (x : M) (X Y : TangentSpace I x) :
    (oneFormWedge π₁ Φ₁).1 x ![X, Y] =
      (2⁻¹ : ℝ) * (π₁.1 x ![X] * Φ₁.1 x ![Y] - π₁.1 x ![Y] * Φ₁.1 x ![X]) := by
  simp [oneFormWedge, SmoothForm.wedge_apply_one_one]

/-- Two smooth `1`-forms `Π` and `Φ` are codirectional (`main.tex:71`) when `Π ∧ Φ = 0`. -/
def IsCodirectional (π₁ Φ₁ : SmoothForm I M ℝ 1) : Prop :=
  oneFormWedge π₁ Φ₁ = 0

theorem isCodirectional_def (π₁ Φ₁ : SmoothForm I M ℝ 1) :
    IsCodirectional π₁ Φ₁ ↔ oneFormWedge π₁ Φ₁ = 0 := by
  rfl

theorem isCodirectional_iff (π₁ Φ₁ : SmoothForm I M ℝ 1) :
    IsCodirectional π₁ Φ₁ ↔
      ∀ (x : M) (X Y : TangentSpace I x),
        π₁.1 x ![X] * Φ₁.1 x ![Y] = π₁.1 x ![Y] * Φ₁.1 x ![X] := by
  rw [isCodirectional_def]
  constructor
  · intro h x X Y
    have hx : (oneFormWedge π₁ Φ₁).1 x ![X, Y] = 0 := by rw [h]; rfl
    rw [oneFormWedge_apply] at hx
    linarith
  · intro h
    ext x v
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv, oneFormWedge_apply, h x (v 0) (v 1)]
    simp

/-- Tensor product `Π ⊗ T` of a smooth `1`-form `Π` and a `(0, k)`-tensor field `T`, producing a
`(0, k + 1)`-tensor field with `(Π ⊗ T)(X₁, ..., X_k, X) = Π(X) T(X₁, ..., X_k)` matching the
covariant-derivative convention `(∇T)(X₁, ..., X_k, X) = (∇_X T)(X₁, ..., X_k)`. -/
def oneFormTensorProd (π₁ : SmoothForm I M ℝ 1) :
    ∀ {k : ℕ}, TensorField0 I M k → TensorField0 I M (k + 1)
  | 0, T, x => ofCovTensor0OneCLM (covTensor0ZeroVal (T x) • SmoothForm.degreeOneEquiv π₁ x)
  | _ + 1, T, x => ofCovTensor0SuccSuccCLM ((SmoothForm.degreeOneEquiv π₁ x).smulRight (T x))

@[simp]
theorem evalCovTensor0_oneFormTensorProd (π₁ : SmoothForm I M ℝ 1) {k : ℕ}
    (T : TensorField0 I M k) (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    evalCovTensor0 (oneFormTensorProd π₁ T x) v =
      π₁.1 x ![v (Fin.last k)] * evalCovTensor0 (T x) (Fin.init v) := by
  cases k with
  | zero =>
    rw [evalCovTensor0_one, evalCovTensor0_zero_order]
    change (covTensor0ZeroVal (T x) • SmoothForm.degreeOneEquiv π₁ x) (v 0) = _
    simp [SmoothForm.degreeOneEquiv_apply_apply_vec, mul_comm]
  | succ m =>
    rw [evalCovTensor0_succ_succ]
    change evalCovTensor0 (SmoothForm.degreeOneEquiv π₁ x (v (Fin.last (m + 1))) • T x)
      (Fin.init v) = _
    rw [evalCovTensor0_smul, SmoothForm.degreeOneEquiv_apply_apply_vec]

theorem IsSmoothTensorField0.oneFormTensorProd [FiniteDimensional ℝ E] [T2Space M]
    (π₁ : SmoothForm I M ℝ 1) {k : ℕ} {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T) :
    IsSmoothTensorField0 (Papers.arxiv_1504_02535.oneFormTensorProd π₁ T) := by
  rw [isSmoothTensorField0_iff_eval]
  intro V hV
  simp only [evalCovTensor0_oneFormTensorProd]
  have hpi : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ π₁.1 x ![V (Fin.last k) x]) := by
    simpa using (isSmoothTensorField0_iff_eval (oneFormToTensor0 π₁)).mp
      (isSmoothTensorField0_oneFormToTensor0 π₁) ![V (Fin.last k)]
      (fun i ↦ by fin_cases i; exact hV (Fin.last k))
  have hTeval := (isSmoothTensorField0_iff_eval T).mp hT
    (fun i ↦ V i.castSucc) (fun i ↦ hV i.castSucc)
  have hinit : ∀ x, Fin.init (fun i ↦ V i x) = fun i ↦ V i.castSucc x := fun x ↦ by
    ext i; rfl
  simp_rw [hinit]
  exact hpi.mul hTeval

/-- Differential `df` of a smooth scalar function `f : M → ℝ` as a smooth `1`-form. -/
def scalarDiffForm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨fun x ↦ mvfderiv I f x, hf.contMDiff_totalSpaceMk_mvfderiv⟩

@[simp]
theorem scalarDiffForm_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (X : TangentSpace I x) :
    (scalarDiffForm f hf).1 x ![X] = mvfderiv I f x X := by
  unfold scalarDiffForm
  exact SmoothForm.degreeOneEquiv_symm_apply_apply
    ⟨fun y ↦ mvfderiv I f y, hf.contMDiff_totalSpaceMk_mvfderiv⟩ x ![X]

/-! ### 2. Bilinear `(0, 2)`-Tensors, Kulkarni-Nomizu Products, and Second-Level Tensors -/

/-- Extensionality on `T_x M` via nondegeneracy of the semi-Riemannian metric `g`. -/
theorem metric_ext_left (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {u₁ u₂ : TangentSpace I x} (h : ∀ w : TangentSpace I x, g x u₁ w = g x u₂ w) : u₁ = u₂ := by
  refine sub_eq_zero.mp <| (g.nondegenerate x).1 (u₁ - u₂) fun w ↦ ?_
  change g x (u₁ - u₂) w = 0
  rw [map_sub, _root_.sub_apply, h w, sub_self]

/-- View a fiberwise `(0, 2)`-tensor `A : CovTensor0 I M 2 x` as a `LinearMap.BilinForm`. -/
def bilinFormOfTensor02 {x : M} (A : CovTensor0 I M 2 x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun X Y ↦ evalCovTensor0 A ![X, Y])
    (fun X₁ X₂ Y ↦ by
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_succ_succ,
        evalCovTensor0_one, evalCovTensor0_one, evalCovTensor0_one]
      exact map_add (covTensor0OneCLM (covTensor0SuccSuccCLM A Y)) X₁ X₂)
    (fun c X Y ↦ by
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_one,
        evalCovTensor0_one]
      exact map_smul (covTensor0OneCLM (covTensor0SuccSuccCLM A Y)) c X)
    (fun X Y₁ Y₂ ↦ by
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_succ_succ,
        evalCovTensor0_one, evalCovTensor0_one, evalCovTensor0_one]
      change covTensor0OneCLM (covTensor0SuccSuccCLM A (Y₁ + Y₂)) X =
        covTensor0OneCLM (covTensor0SuccSuccCLM A Y₁) X +
          covTensor0OneCLM (covTensor0SuccSuccCLM A Y₂) X
      rw [map_add]
      rfl)
    (fun c X Y ↦ by
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_one,
        evalCovTensor0_one]
      change covTensor0OneCLM (covTensor0SuccSuccCLM A (c • Y)) X =
        c * covTensor0OneCLM (covTensor0SuccSuccCLM A Y) X
      rw [map_smul]
      rfl)

@[simp]
theorem bilinFormOfTensor02_apply {x : M} (A : CovTensor0 I M 2 x)
    (X Y : TangentSpace I x) :
    bilinFormOfTensor02 A X Y = evalCovTensor0 A ![X, Y] := by
  rfl

/-- Endomorphism `(X ∧_A Y) X₁ = A(Y, X₁) X - A(X, X₁) Y` associated to a `(0, 2)`-tensor field `A`
(`main.tex:83`). -/
def wedgeEndo (A : TensorField0 I M 2) (x : M) (X Y : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun X₁ := evalCovTensor0 (A x) ![Y, X₁] • X - evalCovTensor0 (A x) ![X, X₁] • Y
  map_add' X₁ X₂ := by
    have hY := (bilinFormOfTensor02 (A x) Y).map_add X₁ X₂
    have hX := (bilinFormOfTensor02 (A x) X).map_add X₁ X₂
    simp only [bilinFormOfTensor02_apply] at hY hX
    rw [hY, hX, add_smul, add_smul]
    abel
  map_smul' c X₁ := by
    have hY := (bilinFormOfTensor02 (A x) Y).map_smul c X₁
    have hX := (bilinFormOfTensor02 (A x) X).map_smul c X₁
    simp only [bilinFormOfTensor02_apply, smul_eq_mul] at hY hX
    simp only [RingHom.id_apply]
    rw [hY, hX, mul_smul, mul_smul, smul_sub]

@[simp]
theorem wedgeEndo_apply (A : TensorField0 I M 2) (x : M) (X Y X₁ : TangentSpace I x) :
    wedgeEndo A x X Y X₁ =
      evalCovTensor0 (A x) ![Y, X₁] • X - evalCovTensor0 (A x) ![X, X₁] • Y := by
  rfl

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Construct a `(0, 2)`-tensor at `x` from a `LinearMap.BilinForm`. -/
def tensor02OfBilinForm {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) : CovTensor0 I M 2 x :=
  ofCovTensor0SuccSuccCLM <| LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ ofCovTensor0OneCLM <| LinearMap.toContinuousLinearMap (B.flip Y)
      map_add' := fun Y₁ Y₂ ↦ by
        change LinearMap.toContinuousLinearMap (B.flip (Y₁ + Y₂)) =
          LinearMap.toContinuousLinearMap (B.flip Y₁) + LinearMap.toContinuousLinearMap (B.flip Y₂)
        ext X; simp
      map_smul' := fun c Y ↦ by
        change LinearMap.toContinuousLinearMap (B.flip (c • Y)) =
          c • LinearMap.toContinuousLinearMap (B.flip Y)
        ext X; simp }

@[simp]
theorem evalCovTensor0_tensor02OfBilinForm {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (v : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (tensor02OfBilinForm B) v = B (v 0) (v 1) := by
  rw [evalCovTensor0_succ_succ, evalCovTensor0_one]
  rfl

/-- The semi-Riemannian metric `g` viewed as a `(0, 2)`-tensor field. -/
def metricField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : TensorField0 I M 2 :=
  fun x ↦ tensor02OfBilinForm (g x).toBilinForm

@[simp]
theorem evalCovTensor0_metricField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (metricField g x) v = g x (v 0) (v 1) := by
  simp [metricField]

@[simp]
theorem bilinFormOfTensor02_metricField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) :
    bilinFormOfTensor02 (metricField g x) = (g x).toBilinForm := by
  ext X Y
  simp

theorem isSmoothTensorField0_metricField [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSmoothTensorField0 (metricField g) := by
  rw [isSmoothTensorField0_iff_eval]
  intro V hV
  simp only [evalCovTensor0_metricField]
  exact g.contMDiff.clm_bundle_apply (hV 0) |>.clm_bundle_apply (hV 1) |> fun h x ↦ by
    simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using h x

/-- Kulkarni-Nomizu product `A ∧ E` of two `(0, 2)`-tensor fields (Eq. `(2.1)`,
`main.tex:76–78`), delegating fiberwise to `LinearMap.BilinForm.kulkarniNomizu`. -/
def kulkarniNomizuTensor0 (A B : TensorField0 I M 2) : TensorField0 I M 4 :=
  fun x ↦ mkCovTensor0
    (MultilinearMap.mk' (σ := RingHom.id ℝ)
      (fun v ↦ LinearMap.BilinForm.kulkarniNomizu
        (bilinFormOfTensor02 (A x)) (bilinFormOfTensor02 (B x)) (v 0) (v 1) (v 2) (v 3))
      (fun v i p q ↦ by
        fin_cases i <;> simp [Function.update, map_add])
      (fun v i c p ↦ by
        fin_cases i <;> simp [Function.update, map_smul]))

@[simp]
theorem evalCovTensor0_kulkarniNomizuTensor0 (A B : TensorField0 I M 2) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    evalCovTensor0 (kulkarniNomizuTensor0 A B x) v =
      evalCovTensor0 (A x) ![v 0, v 3] * evalCovTensor0 (B x) ![v 1, v 2] +
        evalCovTensor0 (A x) ![v 1, v 2] * evalCovTensor0 (B x) ![v 0, v 3] -
        evalCovTensor0 (A x) ![v 0, v 2] * evalCovTensor0 (B x) ![v 1, v 3] -
        evalCovTensor0 (A x) ![v 1, v 3] * evalCovTensor0 (B x) ![v 0, v 2] := by
  simp [kulkarniNomizuTensor0, LinearMap.BilinForm.kulkarniNomizu_apply]

theorem IsSmoothTensorField0.kulkarniNomizuTensor0 [T2Space M] {A B : TensorField0 I M 2}
    (hA : IsSmoothTensorField0 A) (hB : IsSmoothTensorField0 B) :
    IsSmoothTensorField0 (Papers.arxiv_1504_02535.kulkarniNomizuTensor0 A B) := by
  rw [isSmoothTensorField0_iff_eval]
  intro V hV
  simp only [evalCovTensor0_kulkarniNomizuTensor0]
  have hvec (i j : Fin 4) (x : M) :
      (fun r : Fin 2 ↦ (![V i, V j] r) x) = ![V i x, V j x] := by
    ext r; fin_cases r <;> rfl
  have hAe (i j : Fin 4) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ evalCovTensor0 (A x) ![V i x, V j x]) := by
    simpa only [hvec i j] using (isSmoothTensorField0_iff_eval A).mp hA ![V i, V j]
      (fun r ↦ by fin_cases r <;> simp [hV])
  have hBe (i j : Fin 4) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ evalCovTensor0 (B x) ![V i x, V j x]) := by
    simpa only [hvec i j] using (isSmoothTensorField0_iff_eval B).mp hB ![V i, V j]
      (fun r ↦ by fin_cases r <;> simp [hV])
  exact (((hAe 0 3).mul (hBe 1 2)).add ((hAe 1 2).mul (hBe 0 3))).sub
    ((hAe 0 2).mul (hBe 1 3)) |>.sub ((hAe 1 3).mul (hBe 0 2))

/-- Metric-raised endomorphism `mathscr{A}` associated to a `(0, 2)`-tensor field `A`,
characterized by `g(mathscr{A} X, Y) = A(X, Y)` (`main.tex:83`). -/
def metricEndo (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g x).toBilinForm.metricOp (g.nondegenerate x) (bilinFormOfTensor02 (A x))

theorem metricEndo_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) (x : M) :
    metricEndo g A x =
      (g x).toBilinForm.metricOp (g.nondegenerate x) (bilinFormOfTensor02 (A x)) := by
  rfl

@[simp]
theorem apply_metricEndo_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) (x : M) (X Y : TangentSpace I x) :
    g x (metricEndo g A x X) Y = evalCovTensor0 (A x) ![X, Y] :=
  (g x).toBilinForm.apply_metricOp_apply (g.nondegenerate x) (bilinFormOfTensor02 (A x)) X Y

/-- Metric-lowered `(0, 4)`-tensor `(∧_A)(X₁, X₂, X₃, X₄) = g((X₁ ∧_A X₂) X₃, X₄)`
(`main.tex:94, 99, 126`). -/
def wedgeTensor04 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) : TensorField0 I M 4 :=
  fun x ↦ mkCovTensor0
    (MultilinearMap.mk' (σ := RingHom.id ℝ)
      (fun v ↦
        let b := bilinFormOfTensor02 (A x)
        let m := (g x).toBilinForm
        b (v 1) (v 2) * m (v 0) (v 3) - b (v 0) (v 2) * m (v 1) (v 3))
      (fun v i p q ↦ by
        fin_cases i <;> simp [-bilinFormOfTensor02_apply, Function.update] <;> ring)
      (fun v i c p ↦ by
        fin_cases i <;> simp [-bilinFormOfTensor02_apply, Function.update] <;> ring))

@[simp]
theorem evalCovTensor0_wedgeTensor04 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) (x : M) (v : Fin 4 → TangentSpace I x) :
    evalCovTensor0 (wedgeTensor04 g A x) v =
      evalCovTensor0 (A x) ![v 1, v 2] * g x (v 0) (v 3) -
        evalCovTensor0 (A x) ![v 0, v 2] * g x (v 1) (v 3) := by
  simp [wedgeTensor04]

/-- Second-level `(0, 2)`-tensor `A²(X, Y) = A(mathscr{A} X, Y)` (`main.tex:85`). -/
def secondLevelTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) : TensorField0 I M 2 :=
  fun x ↦ tensor02OfBilinForm
    ((bilinFormOfTensor02 (A x)).compLeft (metricEndo g A x))

@[simp]
theorem evalCovTensor0_secondLevelTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : TensorField0 I M 2) (x : M) (v : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (secondLevelTensor g A x) v =
      evalCovTensor0 (A x) ![metricEndo g A x (v 0), v 1] := by
  simp [secondLevelTensor]

end FiniteDim

/-! ### 3. Levi-Civita Curvature Tensors `R`, `S`, `S²`, `κ`, `κ⁽²⁾`, `C`, `P`, `W`, `K` -/

section Curvature

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The Ricci tensor `S` of `(M, g)` viewed as a `(0, 2)`-tensor field (`main.tex:57, 89`). -/
def ricciField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : TensorField0 I M 2 :=
  fun x ↦ tensor02OfBilinForm (g.leviCivitaConnection.ricciTensor x)

@[simp]
theorem evalCovTensor0_ricciField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (ricciField g x) v = g.leviCivitaConnection.ricciTensor x (v 0) (v 1) := by
  simp [ricciField]

@[simp]
theorem bilinFormOfTensor02_ricciField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) :
    bilinFormOfTensor02 (ricciField g x) = g.leviCivitaConnection.ricciTensor x := by
  ext X Y
  simp

/-- Scalar curvature `κ = Tr_g(S)` of `(M, g)` (`main.tex:58`). -/
def scalarCurv (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : M → ℝ :=
  g.scalarCurvature g.leviCivitaConnection

@[simp]
theorem scalarCurv_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    scalarCurv g x = g.scalarCurvature g.leviCivitaConnection x := by
  rfl

/-- Second-level Ricci tensor `S²(X, Y) = S(mathscr{S} X, Y)` (`main.tex:89`). -/
def ricciSqField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : TensorField0 I M 2 :=
  secondLevelTensor g (ricciField g)

theorem ricciSqField_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ricciSqField g = secondLevelTensor g (ricciField g) := by
  rfl

@[simp]
theorem evalCovTensor0_ricciSqField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    evalCovTensor0 (ricciSqField g x) v =
      g.leviCivitaConnection.ricciTensor x
        (g.ricciOp g.leviCivitaConnection x (v 0)) (v 1) := by
  simp [ricciSqField, metricEndo, g.ricciOp_def]

/-- Trace `κ⁽²⁾ = Tr_g(S²)` of the second-level Ricci tensor (`main.tex:251, 258`). -/
def ricciSqTrace (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : M → ℝ :=
  fun x ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x)
    (bilinFormOfTensor02 (ricciSqField g x))

@[simp]
theorem ricciSqTrace_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    ricciSqTrace g x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (bilinFormOfTensor02 (ricciSqField g x)) := by
  rfl

/-- Metric-lowered `(0, 4)` Riemann-Christoffel curvature tensor
`R(X₁, X₂, X₃, X₄) = g(R(X₁, X₂) X₃, X₄)` (`main.tex:57, 99`). -/
def riemannField (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : TensorField0 I M 4 :=
  fun x ↦ mkCovTensor0
    (MultilinearMap.mk' (σ := RingHom.id ℝ)
      (fun v ↦ g x (g.leviCivitaConnection.curvatureTensor x (v 0) (v 1) (v 2)) (v 3))
      (fun v i p q ↦ by fin_cases i <;> simp [Function.update, map_add])
      (fun v i c p ↦ by fin_cases i <;> simp [Function.update, map_smul]))

@[simp]
theorem evalCovTensor0_riemannField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (v : Fin 4 → TangentSpace I x) :
    evalCovTensor0 (riemannField g x) v =
      g x (g.leviCivitaConnection.curvatureTensor x (v 0) (v 1) (v 2)) (v 3) := by
  simp [riemannField]

/-- Conformal curvature tensor `C = R - (1/(n-2)) g ∧ S + (κ / (2(n-1)(n-2))) g ∧ g`
(`main.tex:93`). -/
def conformalCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TensorField0 I M 4 :=
  let n : ℝ := Module.finrank ℝ E
  riemannField g - ((n - 2)⁻¹ : ℝ) • kulkarniNomizuTensor0 (metricField g) (ricciField g) +
    (fun x ↦ scalarCurv g x / (2 * (n - 1) * (n - 2))) •
      kulkarniNomizuTensor0 (metricField g) (metricField g)

theorem conformalCurvature_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    conformalCurvature g =
      let n : ℝ := Module.finrank ℝ E
      riemannField g - ((n - 2)⁻¹ : ℝ) • kulkarniNomizuTensor0 (metricField g) (ricciField g) +
        (fun x ↦ scalarCurv g x / (2 * (n - 1) * (n - 2))) •
          kulkarniNomizuTensor0 (metricField g) (metricField g) := by
  rfl

/-- Projective curvature tensor `P = R - (1/(n-1)) (∧_S)` (`main.tex:94`). -/
def projectiveCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TensorField0 I M 4 :=
  let n : ℝ := Module.finrank ℝ E
  riemannField g - ((n - 1)⁻¹ : ℝ) • wedgeTensor04 g (ricciField g)

theorem projectiveCurvature_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    projectiveCurvature g =
      let n : ℝ := Module.finrank ℝ E
      riemannField g - ((n - 1)⁻¹ : ℝ) • wedgeTensor04 g (ricciField g) := by
  rfl

/-- Concircular curvature tensor `W = R - (κ / (2n(n-1))) g ∧ g` (`main.tex:95`). -/
def concircularCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TensorField0 I M 4 :=
  let n : ℝ := Module.finrank ℝ E
  riemannField g -
    (fun x ↦ scalarCurv g x / (2 * n * (n - 1))) •
      kulkarniNomizuTensor0 (metricField g) (metricField g)

theorem concircularCurvature_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    concircularCurvature g =
      let n : ℝ := Module.finrank ℝ E
      riemannField g -
        (fun x ↦ scalarCurv g x / (2 * n * (n - 1))) •
          kulkarniNomizuTensor0 (metricField g) (metricField g) := by
  rfl

/-- Conharmonic curvature tensor `K = R - (1/(n-2)) g ∧ S` (`main.tex:96`). -/
def conharmonicCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TensorField0 I M 4 :=
  let n : ℝ := Module.finrank ℝ E
  riemannField g - ((n - 2)⁻¹ : ℝ) • kulkarniNomizuTensor0 (metricField g) (ricciField g)

theorem conharmonicCurvature_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    conharmonicCurvature g =
      let n : ℝ := Module.finrank ℝ E
      riemannField g - ((n - 2)⁻¹ : ℝ) • kulkarniNomizuTensor0 (metricField g) (ricciField g) := by
  rfl

end Curvature

end

end Papers.arxiv_1504_02535
