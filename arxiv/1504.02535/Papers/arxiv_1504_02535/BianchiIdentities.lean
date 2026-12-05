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


public import Papers.arxiv_1504_02535.PrelimIdentities
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Bianchi Identities, Schur's Lemma, and Theorem 3.1 (`SGK_n` Non-Uniqueness)

Formalization of the second Bianchi identity, contracted second Bianchi identity, Schur's lemma
for Einstein manifolds, and Theorem 3.1 (`main.tex:227–253`) of
`arXiv:1504.02535v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti
  TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

universe uE uH uM

private lemma fun_vec2_eq {M' : Type*} {α : M' → Type*} (U V : (y : M') → α y) (y : M') :
    (fun i ↦ ![U, V] i y) = ![U y, V y] := by ext i; fin_cases i <;> rfl
private lemma fun_vec4_eq {M' : Type*} {α : M' → Type*} (V₁ V₂ V₃ V₄ : (y : M') → α y)
    (y : M') : (fun i ↦ ![V₁, V₂, V₃, V₄] i y) = ![V₁ y, V₂ y, V₃ y, V₄ y] := by
  ext i; fin_cases i <;> rfl

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma vec2_0 {α} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_1 {α} (a b : α) : ![a, b] 1 = b := rfl
private lemma vec4_0 {α} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma upd2_0 {α} (a b z : α) : Function.update ![a, b] 0 z = ![z, b] := by
  ext i; fin_cases i <;> rfl
private lemma upd2_1 {α} (a b z : α) : Function.update ![a, b] 1 z = ![a, z] := by
  ext i; fin_cases i <;> rfl
private lemma upd4_0 {α} (a b c d z : α) : Function.update ![a, b, c, d] 0 z = ![z, b, c, d] := by
  ext i; fin_cases i <;> rfl
private lemma upd4_1 {α} (a b c d z : α) : Function.update ![a, b, c, d] 1 z = ![a, z, c, d] := by
  ext i; fin_cases i <;> rfl
private lemma upd4_2 {α} (a b c d z : α) : Function.update ![a, b, c, d] 2 z = ![a, b, z, d] := by
  ext i; fin_cases i <;> rfl
private lemma upd4_3 {α} (a b c d z : α) : Function.update ![a, b, c, d] 3 z = ![a, b, c, z] := by
  ext i; fin_cases i <;> rfl
private lemma smoothForm_one_ext {α β : SmoothForm I M ℝ 1}
    (h : ∀ (x : M) (X : TangentSpace I x), α.1 x ![X] = β.1 x ![X]) : α = β := by
  ext x v; rw [show v = ![v 0] from (by ext i; fin_cases i; rfl), h x (v 0)]
private lemma smoothForm_add_apply (φ ψ : SmoothForm I M ℝ 1) (x : M)
    (v : Fin 1 → TangentSpace I x) : (φ + ψ).1 x v = φ.1 x v + ψ.1 x v := rfl
private lemma smoothForm_sub_apply (φ ψ : SmoothForm I M ℝ 1) (x : M)
    (v : Fin 1 → TangentSpace I x) : (φ - ψ).1 x v = φ.1 x v - ψ.1 x v := rfl
private lemma evalCovTensor0_metricField_pair [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u w : TangentSpace I x) :
    evalCovTensor0 (metricField g x) ![u, w] = g x u w := by rw [evalCovTensor0_metricField]; rfl

/-! ### 1. Covariant Derivative Identities, Second Bianchi, Contracted Bianchi, and Schur -/

section BianchiAndSchur

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Relation between `covTensor0 g 4 (riemannField g)` and
`CovariantDerivative.derivCurvatureTensor` on the Levi-Civita connection of `g`. -/
theorem evalCovTensor0_covTensor0_riemannField_eq_derivCurvatureTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (Z X₁ X₂ X₃ X₄ : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 4 (riemannField g) x Z) ![X₁, X₂, X₃, X₄] =
      g x (g.leviCivitaConnection.derivCurvatureTensor
        g.leviCivitaConnection x Z X₁ X₂ X₃) X₄ := by
  obtain ⟨V₁, hV₁, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₁
  obtain ⟨V₂, hV₂, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₂
  obtain ⟨V₃, hV₃, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₃
  obtain ⟨V₄, hV₄, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₄
  have hlev := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_riemannField g)
    (V := ![V₁, V₂, V₃, V₄]) (fun i ↦ by fin_cases i <;> assumption) x Z
  have hfun : (fun y ↦ evalCovTensor0 (riemannField g y) (fun i ↦ ![V₁, V₂, V₃, V₄] i y)) =
      fun y ↦ g y (g.leviCivitaConnection.curvatureOperator V₁ V₂ V₃ y) (V₄ y) :=
    funext fun y ↦ by rw [fun_vec4_eq, evalCovTensor0_riemannField, vec4_0, vec4_1, vec4_2,
      vec4_3, curvatureTensor_apply g.leviCivitaConnection y hV₁ hV₂ hV₃]
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (((g.leviCivitaConnection.contMDiff_curvatureOperator hV₁ hV₂ hV₃) x).mdifferentiableAt
      (by simp)) ((hV₄ x).mdifferentiableAt (by simp)) Z
  rw [fun_vec4_eq, hfun, hm, Fin.sum_univ_four] at hlev
  simp only [upd4_0, upd4_1, upd4_2, upd4_3, evalCovTensor0_riemannField, vec4_0, vec4_1, vec4_2,
    vec4_3, ← curvatureTensor_apply g.leviCivitaConnection x hV₁ hV₂ hV₃] at hlev
  rw [hlev, derivCurvatureTensor_apply g.leviCivitaConnection g.leviCivitaConnection x Z
    hV₁ hV₂ hV₃]; simp only [map_sub, _root_.sub_apply]; ring

/-- Second Bianchi identity for `covTensor0 g 4 (riemannField g)`: the cyclic sum of
`∇_{X₁} R(X₂, X₃, X₄, X₅)` over `(X₁, X₂, X₃)` vanishes (`main.tex:231–232`). -/
theorem riemannField_secondBianchi (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (X₁ X₂ X₃ X₄ X₅ : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 4 (riemannField g) x X₁) ![X₂, X₃, X₄, X₅] +
      evalCovTensor0 (covTensor0 g 4 (riemannField g) x X₂) ![X₃, X₁, X₄, X₅] +
      evalCovTensor0 (covTensor0 g 4 (riemannField g) x X₃) ![X₁, X₂, X₄, X₅] = 0 := by
  simp_rw [evalCovTensor0_covTensor0_riemannField_eq_derivCurvatureTensor]
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, map_add, _root_.add_apply, map_zero,
    _root_.zero_apply] using congrArg (fun L ↦ g x (L X₄) X₅)
    (derivCurvatureTensor_cyclic_eq_zero g.leviCivitaConnection g.leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection.torsion x X₁ X₂ X₃)

private lemma covTensor0_ricciField_swap (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (Z X Y : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 2 (ricciField g) x Z) ![X, Y] =
      evalCovTensor0 (covTensor0 g 2 (ricciField g) x Z) ![Y, X] := by
  obtain ⟨VX, hVX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X
  obtain ⟨VY, hVY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ Y
  have h1 := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_ricciField g)
    (V := ![VX, VY]) (fun i ↦ by fin_cases i <;> assumption) x Z
  have h2 := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_ricciField g)
    (V := ![VY, VX]) (fun i ↦ by fin_cases i <;> assumption) x Z
  have hf : (fun y ↦ evalCovTensor0 (ricciField g y) (fun i ↦ ![VX, VY] i y)) =
      fun y ↦ evalCovTensor0 (ricciField g y) (fun i ↦ ![VY, VX] i y) :=
    funext fun y ↦ by rw [fun_vec2_eq, fun_vec2_eq, evalCovTensor0_ricciField_swap]
  rw [fun_vec2_eq, Fin.sum_univ_two] at h1; rw [fun_vec2_eq, Fin.sum_univ_two, ← hf] at h2
  simp only [upd2_0, upd2_1, vec2_0, vec2_1] at h1 h2
  rw [evalCovTensor0_ricciField_swap g x (g.leviCivitaConnection VX x Z) (VY x),
    evalCovTensor0_ricciField_swap g x (VX x) (g.leviCivitaConnection VY x Z)] at h1; linarith

private lemma covTensor0_riemannField_swap01 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (Z X₁ X₂ X₃ X₄ : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 4 (riemannField g) x Z) ![X₁, X₂, X₃, X₄] =
      -evalCovTensor0 (covTensor0 g 4 (riemannField g) x Z) ![X₂, X₁, X₃, X₄] := by
  rw [evalCovTensor0_covTensor0_riemannField_eq_derivCurvatureTensor,
    evalCovTensor0_covTensor0_riemannField_eq_derivCurvatureTensor, derivCurvatureTensor_antisymm,
    LinearMap.neg_apply, map_neg, _root_.neg_apply]

private lemma covTensor0_riemannField_swap23 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (Z X₁ X₂ X₃ X₄ : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 4 (riemannField g) x Z) ![X₁, X₂, X₃, X₄] =
      -evalCovTensor0 (covTensor0 g 4 (riemannField g) x Z) ![X₁, X₂, X₄, X₃] := by
  obtain ⟨V₁, hV₁, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₁
  obtain ⟨V₂, hV₂, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₂
  obtain ⟨V₃, hV₃, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₃
  obtain ⟨V₄, hV₄, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₄
  have h1 := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_riemannField g)
    (V := ![V₁, V₂, V₃, V₄]) (fun i ↦ by fin_cases i <;> assumption) x Z
  have h2 := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_riemannField g)
    (V := ![V₁, V₂, V₄, V₃]) (fun i ↦ by fin_cases i <;> assumption) x Z
  have hf : (fun y ↦ evalCovTensor0 (riemannField g y) (fun i ↦ ![V₁, V₂, V₃, V₄] i y)) =
      -fun y ↦ evalCovTensor0 (riemannField g y) (fun i ↦ ![V₁, V₂, V₄, V₃] i y) :=
    funext fun y ↦ by
      rw [Pi.neg_apply, fun_vec4_eq, fun_vec4_eq, evalCovTensor0_riemannField_swap23]
  rw [fun_vec4_eq, Fin.sum_univ_four, hf, mvfderiv_neg, _root_.neg_apply] at h1
  rw [fun_vec4_eq, Fin.sum_univ_four] at h2
  simp only [upd4_0, upd4_1, upd4_2, upd4_3, vec4_0, vec4_1, vec4_2, vec4_3] at h1 h2
  rw [evalCovTensor0_riemannField_swap23 g x _ _ (V₃ x) (V₄ x),
    evalCovTensor0_riemannField_swap23 g x _ _ (V₃ x) (V₄ x),
    evalCovTensor0_riemannField_swap23 g x _ _ (g.leviCivitaConnection V₃ x Z) (V₄ x),
    evalCovTensor0_riemannField_swap23 g x _ _ (V₃ x) (g.leviCivitaConnection V₄ x Z)] at h1
  linarith

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma dualBasis_sum_apply_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (α : TangentSpace I x →ₗ[ℝ] ℝ)
    (u : TangentSpace I x) :
    ∑ i, α ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) * g x u (b i) = α u := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [show (∑ i, α (d i) * g x u (b i)) = α (∑ i, g x u (b i) • d i) from by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]]
  congr 1; conv_rhs => rw [← d.sum_repr u]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.BilinForm.dualBasis_repr_apply]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma dualBasis_sum_apply_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (α : TangentSpace I x →ₗ[ℝ] ℝ)
    (u : TangentSpace I x) :
    ∑ i, α (b i) * g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u = α u := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hdd := LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
  rw [show (∑ i, α (b i) * g x (d i) u) = α (∑ i, g x (d i) u • b i) from by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]]
  congr 1; conv_rhs => rw [← b.sum_repr u]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show b.repr u i = g x (d i) u from by
      rw [← hdd, LinearMap.BilinForm.dualBasis_repr_apply]; exact g.apply_comm x u (d i)]

private lemma evalCovTensor0_covTensor0_ricciField_eq_sum
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (Z X Y : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g 2 (ricciField g) x Z) ![X, Y] =
      ∑ i, evalCovTensor0 (covTensor0 g 4 (riemannField g) x Z)
        ![(g x).toBilinForm.dualBasis (g.nondegenerate x) (Module.finBasis ℝ _) i,
          X, Y, Module.finBasis ℝ (TangentSpace I x) i] := by
  rw [← contractTensor04_riemannField g]
  exact covTensor0_contractTensor04_eq g (isSmoothTensorField0_riemannField g) x Z X Y

/-- Contracted second Bianchi identity in dual-basis sum form:
`∑ i, (∇_{d i} S)(b i, X) = (1 / 2) dκ(X)`. -/
theorem contracted_secondBianchi_sum (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (X : TangentSpace I x) :
    let b := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    (∑ i, evalCovTensor0 (covTensor0 g 2 (ricciField g) x (d i)) ![b i, X]) =
      (2⁻¹ : ℝ) * mvfderiv I (scalarCurv g) x X := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hsum := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_eq_zero
    fun j (_ : j ∈ Finset.univ) ↦ riemannField_secondBianchi g x (d i) X (d j) (b j) (b i)
  have h1 : (∑ i, ∑ j, evalCovTensor0 (covTensor0 g 4 (riemannField g) x (d i))
      ![X, d j, b j, b i]) = ∑ i, evalCovTensor0 (covTensor0 g 2 (ricciField g) x (d i))
      ![b i, X] := Finset.sum_congr rfl fun i _ ↦ by
    simp_rw [show ∀ j, evalCovTensor0 (covTensor0 g 4 (riemannField g) x (d i))
      ![X, d j, b j, b i] = evalCovTensor0 (covTensor0 g 4 (riemannField g) x (d i))
      ![d j, X, b i, b j] from fun j ↦ by
      rw [covTensor0_riemannField_swap01, covTensor0_riemannField_swap23, neg_neg]]
    rw [← evalCovTensor0_covTensor0_ricciField_eq_sum g x (d i) X (b i),
      covTensor0_ricciField_swap]
  have h2 : (∑ i, ∑ j, evalCovTensor0 (covTensor0 g 4 (riemannField g) x X)
      ![d j, d i, b j, b i]) = -mvfderiv I (scalarCurv g) x X := by
    rw [Finset.sum_comm]
    have htr (j) : (∑ i, evalCovTensor0 (covTensor0 g 4 (riemannField g) x X)
        ![d j, d i, b j, b i]) = -evalCovTensor0 (covTensor0 g 2 (ricciField g) x X)
        ![d j, b j] := by
      simp_rw [covTensor0_riemannField_swap01 g x X (d j)]
      rw [Finset.sum_neg_distrib, ← evalCovTensor0_covTensor0_ricciField_eq_sum g x X (d j) (b j)]
    simp_rw [htr, Finset.sum_neg_distrib]
    rw [show scalarCurv g = traceTensor02 g (ricciField g) from (traceTensor02_ricciField g).symm,
      mvfderiv_traceTensor02_eq g (isSmoothTensorField0_ricciField g) x X,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [bilinFormOfTensor02_apply]
  have h3 : (∑ i, ∑ j, evalCovTensor0 (covTensor0 g 4 (riemannField g) x (d j))
      ![d i, X, b j, b i]) = ∑ j, evalCovTensor0 (covTensor0 g 2 (ricciField g) x (d j))
      ![b j, X] := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← evalCovTensor0_covTensor0_ricciField_eq_sum g x (d j) X (b j),
      covTensor0_ricciField_swap]
  simp only [Finset.sum_add_distrib] at hsum; rw [h1, h2, h3] at hsum; linarith

private lemma derivBilinearTensor_ricciTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap) x u v w =
      evalCovTensor0 (covTensor0 g 2 (ricciField g) x w) ![u, v] := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hb : ∀ ⦃σ τ : (y : M) → TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap (σ y)
        (τ y)) x := fun σ τ hσ hτ ↦ by
    simpa only [LinearMap.toContinuousBilinearMap_apply] using
      g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply hσ hτ
  rw [g.leviCivitaConnection.derivBilinearTensor_apply hb ((hU x).mdifferentiableAt (by simp))
    ((hV x).mdifferentiableAt (by simp)) w]
  have hcov := evalCovTensor0_covTensor0_apply g (isSmoothTensorField0_ricciField g)
    (V := ![U, V]) (fun i ↦ by fin_cases i <;> assumption) x w
  have hf : (fun y ↦ evalCovTensor0 (ricciField g y) (fun i ↦ ![U, V] i y)) =
      fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap (U y) (V y) :=
    funext fun y ↦ by rw [fun_vec2_eq, evalCovTensor0_ricciField]; rfl
  rw [fun_vec2_eq, hf, Fin.sum_univ_two] at hcov
  simp only [upd2_0, upd2_1, evalCovTensor0_ricciField, vec2_0, vec2_1,
    LinearMap.toContinuousBilinearMap_apply] at hcov ⊢; linarith

/-- Contracted second Bianchi identity (`main.tex:231–232`): `div S = (1 / 2) dκ`. -/
theorem contracted_secondBianchi_ricciField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (X : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection
        (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap) x X =
      (2⁻¹ : ℝ) * mvfderiv I (scalarCurv g) x X := by
  rw [g.divBilin_eq_sum_dualBasis g.leviCivitaConnection _ x (Module.finBasis ℝ _) X]
  simp_rw [derivBilinearTensor_ricciTensor_eq]; exact contracted_secondBianchi_sum g x X

/-- Schur's lemma on connected Einstein semi-Riemannian manifolds of dimension `n ≥ 3`:
the scalar curvature `κ` is globally constant. -/
theorem schur_lemma_einstein [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) (he : IsEinsteinManifold g) :
    ∀ x y : M, scalarCurv g x = scalarCurv g y := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < _)
  have hn3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hzero : ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) (scalarCurv g) x = 0 := fun x ↦ by
    rw [← TauCeti.mvfderiv_eq_zero_iff]; ext X; rw [_root_.zero_apply]
    have hsb := contracted_secondBianchi_sum g x X
    have hcovS (Z u v : TangentSpace I x) : evalCovTensor0 (covTensor0 g 2 (ricciField g) x Z)
        ![u, v] = (Module.finrank ℝ E : ℝ)⁻¹ * mvfderiv I (scalarCurv g) x Z * g x u v := by
      have hcd := congrArg (fun R ↦ evalCovTensor0 (R x) (Fin.snoc ![u, v] Z))
        (covDerivField_smul g ((contMDiff_scalarCurv g).div_const (Module.finrank ℝ E : ℝ))
          (isSmoothTensorField0_metricField g))
      simp only [evalCovTensor0_covDerivField, Fin.snoc_last, Fin.init_snoc, Pi.add_apply,
        Pi.smul_apply', evalCovTensor0_add, evalCovTensor0_oneFormTensorProd,
        scalarDiffForm_apply, evalCovTensor0_smul] at hcd
      rw [(isEinsteinManifold_def g).mp he, hcd, covTensor0_metricField, evalCovTensor0_zero,
        mul_zero, add_zero, evalCovTensor0_metricField, vec2_0, vec2_1,
        show (fun y ↦ scalarCurv g y / (Module.finrank ℝ E : ℝ)) =
          (Module.finrank ℝ E : ℝ)⁻¹ • scalarCurv g from funext fun y ↦ (by
            simp only [Pi.smul_apply, smul_eq_mul]; ring),
        TauCeti.mvfderiv_const_smul_field, _root_.smul_apply, smul_eq_mul]
    let b := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    have hdiv : (∑ i, evalCovTensor0 (covTensor0 g 2 (ricciField g) x (d i)) ![b i, X]) =
        (Module.finrank ℝ E : ℝ)⁻¹ * mvfderiv I (scalarCurv g) x X := by
      simp_rw [hcovS]; rw [show (∑ i, (Module.finrank ℝ E : ℝ)⁻¹ * mvfderiv I (scalarCurv g)
          x (d i) * g x (b i) X) = (Module.finrank ℝ E : ℝ)⁻¹ *
          ∑ i, mvfderiv I (scalarCurv g) x (d i) * g x X (b i) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [g.apply_comm]; ring]
      dsimp only [d]; congr 1
      exact dualBasis_sum_apply_right g b (mvfderiv I (scalarCurv g) x).toLinearMap X
    dsimp only at hsb; rw [hdiv] at hsb
    have hlt : (Module.finrank ℝ E : ℝ)⁻¹ < 2⁻¹ := by
      rw [inv_lt_inv₀ hn_pos (by norm_num)]; linarith
    exact (mul_eq_zero.mp (by linarith :
      ((2⁻¹ : ℝ) - (Module.finrank ℝ E : ℝ)⁻¹) * mvfderiv I (scalarCurv g) x X = 0)).resolve_left
      (by linarith)
  exact ((contMDiff_scalarCurv g).mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hzero

end BianchiAndSchur

/-! ### 2. Theorem 3.1: Eq. `(3.3)`, Contractions, and Non-Uniqueness -/

section Theorem31

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Eq. `(3.3)` (`main.tex:234–237`) for a `T-SGK_n` tensor `T` satisfying the cyclic second
Bianchi identity. -/
theorem sgk_cyclic_sum_eq_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {T : TensorField0 I M 4} {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (hsgk : IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁)
    (hbi : ∀ (x : M) (X₁ X₂ X₃ X₄ X₅ : TangentSpace I x),
      evalCovTensor0 (covTensor0 g 4 T x X₁) ![X₂, X₃, X₄, X₅] +
        evalCovTensor0 (covTensor0 g 4 T x X₂) ![X₃, X₁, X₄, X₅] +
        evalCovTensor0 (covTensor0 g 4 T x X₃) ![X₁, X₂, X₄, X₅] = 0)
    (x : M) (X₁ X₂ X₃ X₄ X₅ : TangentSpace I x) :
    (π₁.1 x ![X₁] * evalCovTensor0 (T x) ![X₂, X₃, X₄, X₅] +
      Φ₁.1 x ![X₁] * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x)
        ![X₂, X₃, X₄, X₅] +
      Ψ₁.1 x ![X₁] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x)
        ![X₂, X₃, X₄, X₅] +
      Θ₁.1 x ![X₁] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x)
        ![X₂, X₃, X₄, X₅]) +
    (π₁.1 x ![X₂] * evalCovTensor0 (T x) ![X₃, X₁, X₄, X₅] +
      Φ₁.1 x ![X₂] * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x)
        ![X₃, X₁, X₄, X₅] +
      Ψ₁.1 x ![X₂] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x)
        ![X₃, X₁, X₄, X₅] +
      Θ₁.1 x ![X₂] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x)
        ![X₃, X₁, X₄, X₅]) +
    (π₁.1 x ![X₃] * evalCovTensor0 (T x) ![X₁, X₂, X₄, X₅] +
      Φ₁.1 x ![X₃] * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x)
        ![X₁, X₂, X₄, X₅] +
      Ψ₁.1 x ![X₃] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x)
        ![X₁, X₂, X₄, X₅] +
      Θ₁.1 x ![X₃] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x)
        ![X₁, X₂, X₄, X₅]) = 0 := by
  have hev (u : Fin 4 → TangentSpace I x) (Z) : evalCovTensor0 (covTensor0 g 4 T x Z) u =
      π₁.1 x ![Z] * evalCovTensor0 (T x) u + Φ₁.1 x ![Z] * evalCovTensor0 (kulkarniNomizuTensor0
        (ricciField g) (ricciField g) x) u + Ψ₁.1 x ![Z] * evalCovTensor0 (kulkarniNomizuTensor0
        (metricField g) (ricciField g) x) u + Θ₁.1 x ![Z] * evalCovTensor0 (kulkarniNomizuTensor0
        (metricField g) (metricField g) x) u := by
    simpa only [evalCovTensor0_covDerivField, Fin.snoc_last, Fin.init_snoc, Pi.add_apply,
      evalCovTensor0_add, evalCovTensor0_oneFormTensorProd] using
      congrArg (fun R ↦ evalCovTensor0 (R x) (Fin.snoc u Z))
        ((isTensorSGKWith_def g T π₁ Φ₁ Ψ₁ Θ₁).mp hsgk)
  have hb := hbi x X₁ X₂ X₃ X₄ X₅
  rwa [hev ![X₂, X₃, X₄, X₅] X₁, hev ![X₃, X₁, X₄, X₅] X₂, hev ![X₁, X₂, X₄, X₅] X₃] at hb

/-- Eq. `(3.3)` (`main.tex:234–237`) specialized to `SGK_n` (`T = riemannField g`). -/
theorem sgk_riemannField_cyclic_sum_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (x : M) (X₁ X₂ X₃ X₄ X₅ : TangentSpace I x) :
    (π₁.1 x ![X₁] * evalCovTensor0 (riemannField g x) ![X₂, X₃, X₄, X₅] +
      Φ₁.1 x ![X₁] * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x)
        ![X₂, X₃, X₄, X₅] +
      Ψ₁.1 x ![X₁] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x)
        ![X₂, X₃, X₄, X₅] +
      Θ₁.1 x ![X₁] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x)
        ![X₂, X₃, X₄, X₅]) +
    (π₁.1 x ![X₂] * evalCovTensor0 (riemannField g x) ![X₃, X₁, X₄, X₅] +
      Φ₁.1 x ![X₂] * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x)
        ![X₃, X₁, X₄, X₅] +
      Ψ₁.1 x ![X₂] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x)
        ![X₃, X₁, X₄, X₅] +
      Θ₁.1 x ![X₂] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x)
        ![X₃, X₁, X₄, X₅]) +
    (π₁.1 x ![X₃] * evalCovTensor0 (riemannField g x) ![X₁, X₂, X₄, X₅] +
      Φ₁.1 x ![X₃] * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x)
        ![X₁, X₂, X₄, X₅] +
      Ψ₁.1 x ![X₃] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x)
        ![X₁, X₂, X₄, X₅] +
      Θ₁.1 x ![X₃] * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x)
        ![X₁, X₂, X₄, X₅]) = 0 :=
  sgk_cyclic_sum_eq_zero g ((isSGKWith_def g π₁ Φ₁ Ψ₁ Θ₁).mp hsgk)
    (riemannField_secondBianchi g) x X₁ X₂ X₃ X₄ X₅

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_dualBasis_oneForm_mul_metric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (φ : SmoothForm I M ℝ 1) (u : TangentSpace I x) :
    ∑ i, φ.1 x ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i] * g x u (b i) =
      φ.1 x ![u] := by
  have hφ (w) : (SmoothForm.degreeOneEquiv φ x).toLinearMap w = φ.1 x ![w] :=
    SmoothForm.degreeOneEquiv_apply_apply_vec φ x w
  simpa only [hφ] using
    dualBasis_sum_apply_right g b (SmoothForm.degreeOneEquiv φ x).toLinearMap u

omit [T2Space M] in
private lemma sum_dualBasis_oneForm_mul_tensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (φ : SmoothForm I M ℝ 1) (A : TensorField0 I M 2)
    (u : TangentSpace I x) :
    ∑ i, φ.1 x ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i] *
        evalCovTensor0 (A x) ![u, b i] = φ.1 x ![metricEndo g A x u] := by
  simp_rw [← apply_metricEndo_apply g A x u]
  exact sum_dualBasis_oneForm_mul_metric g b φ (metricEndo g A x u)

omit [T2Space M] in
private lemma metricEndo_metricField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u : TangentSpace I x) : metricEndo g (metricField g) x u = u :=
  metric_ext_left g fun _ ↦ by rw [apply_metricEndo_apply, evalCovTensor0_metricField_pair]

private lemma metricEndo_ricciField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u : TangentSpace I x) :
    metricEndo g (ricciField g) x u = g.ricciOp g.leviCivitaConnection x u :=
  metric_ext_left g fun _ ↦ by
    rw [apply_metricEndo_apply, evalCovTensor0_ricciField, vec2_0, vec2_1,
      ← g.apply_ricciOp_apply g.leviCivitaConnection]

private lemma metricEndo_ricciSqField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u : TangentSpace I x) : metricEndo g (ricciSqField g) x u =
      g.ricciOp g.leviCivitaConnection x (g.ricciOp g.leviCivitaConnection x u) :=
  metric_ext_left g fun _ ↦ by
    rw [apply_metricEndo_apply, evalCovTensor0_ricciSqField, vec2_0, vec2_1,
      ← g.apply_ricciOp_apply g.leviCivitaConnection]

omit [T2Space M] in
private lemma sum_dualBasis_oneForm_mul_kn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (φ : SmoothForm I M ℝ 1)
    (A B : TensorField0 I M 2) (X₂ X₃ X₄ : TangentSpace I x) :
    (∑ i, φ.1 x ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i] *
        evalCovTensor0 (kulkarniNomizuTensor0 A B x) ![X₂, X₃, X₄, b i]) =
      φ.1 x ![metricEndo g A x X₂] * evalCovTensor0 (B x) ![X₃, X₄] +
        φ.1 x ![metricEndo g B x X₂] * evalCovTensor0 (A x) ![X₃, X₄] -
        φ.1 x ![metricEndo g A x X₃] * evalCovTensor0 (B x) ![X₂, X₄] -
        φ.1 x ![metricEndo g B x X₃] * evalCovTensor0 (A x) ![X₂, X₄] := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  simp_rw [evalCovTensor0_kulkarniNomizuTensor0, vec4_0, vec4_1, vec4_2, vec4_3, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hL (C D : TensorField0 I M 2) (u v w : TangentSpace I x) :
      (∑ i, φ.1 x ![d i] * (evalCovTensor0 (C x) ![u, b i] * evalCovTensor0 (D x) ![v, w])) =
        φ.1 x ![metricEndo g C x u] * evalCovTensor0 (D x) ![v, w] := by
    rw [← sum_dualBasis_oneForm_mul_tensor g b φ C u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR (C D : TensorField0 I M 2) (u v w : TangentSpace I x) :
      (∑ i, φ.1 x ![d i] * (evalCovTensor0 (C x) ![v, w] * evalCovTensor0 (D x) ![u, b i])) =
        φ.1 x ![metricEndo g D x u] * evalCovTensor0 (C x) ![v, w] := by
    rw [← sum_dualBasis_oneForm_mul_tensor g b φ D u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL A B X₂ X₃ X₄, hR A B X₂ X₃ X₄, hL A B X₃ X₂ X₄, hR A B X₃ X₂ X₄]; ring

omit [T2Space M] in
private lemma sum_contract04_left (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) {x : M}
    (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (u X₄ : TangentSpace I x) : (∑ i, evalCovTensor0 (D x)
      ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b i, u, X₄, b i]) =
      evalCovTensor0 (contractTensor04 g D x) ![u, X₄] := by
  rw [evalCovTensor0_contractTensor04_eq_sum_dualBasis g D x b ![u, X₄], vec2_0, vec2_1]

omit [T2Space M] in
private lemma sum_contract04_skew01 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : TensorField0 I M 4) (hskew : ∀ (x : M) (a b c e : TangentSpace I x),
      evalCovTensor0 (D x) ![a, b, c, e] = -evalCovTensor0 (D x) ![b, a, c, e])
    {x : M} (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (u X₄ : TangentSpace I x) : (∑ i, evalCovTensor0 (D x)
      ![u, (g x).toBilinForm.dualBasis (g.nondegenerate x) b i, X₄, b i]) =
      -evalCovTensor0 (contractTensor04 g D x) ![u, X₄] := by
  simp_rw [hskew x u, Finset.sum_neg_distrib, sum_contract04_left]

omit [T2Space M] in
private lemma kulkarniNomizuTensor0_swap01 (A B : TensorField0 I M 2) (x : M)
    (u₁ u₂ u₃ u₄ : TangentSpace I x) :
    evalCovTensor0 (kulkarniNomizuTensor0 A B x) ![u₁, u₂, u₃, u₄] =
      -evalCovTensor0 (kulkarniNomizuTensor0 A B x) ![u₂, u₁, u₃, u₄] := by
  simp only [evalCovTensor0_kulkarniNomizuTensor0, vec4_0, vec4_1, vec4_2, vec4_3]; ring

/-- First contraction of Eq. `(3.3)` in `(X₁, X₅)` (`main.tex:240–244`). -/
theorem sgk_first_contraction (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (x : M) (X₂ X₃ X₄ : TangentSpace I x) :
    let V := g.sharp x (SmoothForm.degreeOneEquiv π₁ x);
    let Sop := g.ricciOp g.leviCivitaConnection x;
    let n : ℝ := Module.finrank ℝ E;
    let κ := scalarCurv g x;
    -evalCovTensor0 (riemannField g x) ![V, X₄, X₂, X₃] +
      (κ * Ψ₁.1 x ![X₃] - Ψ₁.1 x ![Sop X₃] + 2 * (n - 2) * Θ₁.1 x ![X₃]) * g x X₂ X₄ +
      (-κ * Ψ₁.1 x ![X₂] + Ψ₁.1 x ![Sop X₂] - 2 * (n - 2) * Θ₁.1 x ![X₂]) * g x X₃ X₄ +
      (π₁.1 x ![X₃] + 2 * κ * Φ₁.1 x ![X₃] - 2 * Φ₁.1 x ![Sop X₃] + (n - 3) * Ψ₁.1 x ![X₃]) *
        evalCovTensor0 (ricciField g x) ![X₂, X₄] -
      2 * Φ₁.1 x ![X₃] * evalCovTensor0 (ricciSqField g x) ![X₂, X₄] +
      (-π₁.1 x ![X₂] - 2 * κ * Φ₁.1 x ![X₂] + 2 * Φ₁.1 x ![Sop X₂] - (n - 3) * Ψ₁.1 x ![X₂]) *
        evalCovTensor0 (ricciField g x) ![X₃, X₄] +
      2 * Φ₁.1 x ![X₂] * evalCovTensor0 (ricciSqField g x) ![X₃, X₄] = 0 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let V := g.sharp x (SmoothForm.degreeOneEquiv π₁ x)
  let n : ℝ := Module.finrank ℝ E; let κ := scalarCurv g x
  have hsum := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
    sgk_riemannField_cyclic_sum_eq_zero g hsgk x (d i) X₂ X₃ X₄ (b i)
  have hr1 : (∑ i, π₁.1 x ![d i] * evalCovTensor0 (riemannField g x) ![X₂, X₃, X₄, b i]) =
      -evalCovTensor0 (riemannField g x) ![V, X₄, X₂, X₃] := by
    let α : TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ evalCovTensor0 (riemannField g x) ![X₂, X₃, X₄, w]
        map_add' := fun u w ↦ by
          simpa only [upd4_3] using evalCovTensor0_update_add (riemannField g x)
            ![X₂, X₃, X₄, 0] 3 u w
        map_smul' := fun c u ↦ by
          simpa only [upd4_3, smul_eq_mul, RingHom.id_apply] using
            evalCovTensor0_update_smul (riemannField g x) ![X₂, X₃, X₄, 0] 3 c u }
    have hl : (∑ i, π₁.1 x ![d i] * evalCovTensor0 (riemannField g x) ![X₂, X₃, X₄, b i]) =
        ∑ i, α (b i) * g x (d i) V := Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm, g.apply_comm x (d i) V, g.apply_sharp_apply,
        SmoothForm.degreeOneEquiv_coe_apply]; rfl
    rw [hl, dualBasis_sum_apply_left g b α V]
    change evalCovTensor0 (riemannField g x) ![X₂, X₃, X₄, V] = _
    rw [evalCovTensor0_riemannField_swap23, evalCovTensor0_riemannField_swap_pairs]
  have hss (u) : evalCovTensor0 (contractTensor04 g (kulkarniNomizuTensor0 (ricciField g)
      (ricciField g)) x) ![u, X₄] = 2 * κ * evalCovTensor0 (ricciField g x) ![u, X₄] -
      2 * evalCovTensor0 (ricciSqField g x) ![u, X₄] := by
    rw [contractTensor04_ricci_wedge_ricci]; simp only [Pi.sub_apply, Pi.smul_apply',
      Pi.smul_apply, evalCovTensor0_sub, evalCovTensor0_smul, κ]
  have hgs (u) : evalCovTensor0 (contractTensor04 g (kulkarniNomizuTensor0 (metricField g)
      (ricciField g)) x) ![u, X₄] = (n - 2) * evalCovTensor0 (ricciField g x) ![u, X₄] +
      κ * g x u X₄ := by
    rw [contractTensor04_metric_wedge_ricci]; simp only [Pi.add_apply, Pi.smul_apply',
      Pi.smul_apply, evalCovTensor0_add, evalCovTensor0_smul, evalCovTensor0_metricField_pair, n, κ]
  have hgg (u) : evalCovTensor0 (contractTensor04 g (kulkarniNomizuTensor0 (metricField g)
      (metricField g)) x) ![u, X₄] = 2 * (n - 1) * g x u X₄ := by
    rw [contractTensor04_metric_wedge_metric]
    simp only [Pi.smul_apply, evalCovTensor0_smul, evalCovTensor0_metricField_pair, n]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; rw [hr1] at hsum
  dsimp only [d] at hsum
  rw [sum_dualBasis_oneForm_mul_kn g b Φ₁ (ricciField g) (ricciField g) X₂ X₃ X₄,
    sum_dualBasis_oneForm_mul_kn g b Ψ₁ (metricField g) (ricciField g) X₂ X₃ X₄,
    sum_dualBasis_oneForm_mul_kn g b Θ₁ (metricField g) (metricField g) X₂ X₃ X₄] at hsum
  simp only [metricEndo_metricField, metricEndo_ricciField, evalCovTensor0_metricField_pair,
    sum_contract04_left, sum_contract04_skew01 g (riemannField g)
      (evalCovTensor0_riemannField_swap01 g), sum_contract04_skew01 g _
      (kulkarniNomizuTensor0_swap01 _ _), contractTensor04_riemannField, hss, hgs, hgg] at hsum
  linarith

omit [T2Space M] in
private lemma sum_dualBasis_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : TensorField0 I M 2) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) : (∑ j, evalCovTensor0 (A x)
      ![(g x).toBilinForm.dualBasis (g.nondegenerate x) b j, b j]) = traceTensor02 g A x := by
  rw [traceTensor02_apply, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x)
    _ b]; simp only [bilinFormOfTensor02_apply]

/-- Second contraction of Eq. `(3.3)` in `(X₃, X₄)` (`main.tex:248–250`). -/
theorem sgk_second_contraction (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (hsgk : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (x : M) (X₂ : TangentSpace I x) :
    let Sop := g.ricciOp g.leviCivitaConnection x;
    let n : ℝ := Module.finrank ℝ E;
    let κ := scalarCurv g x;
    let κ₂ := ricciSqTrace g x;
    -(κ * π₁.1 x ![X₂]) +
      2 * (π₁.1 x ![Sop X₂] + (κ₂ - κ ^ 2) * Φ₁.1 x ![X₂] + 2 * κ * Φ₁.1 x ![Sop X₂] -
        2 * Φ₁.1 x ![Sop (Sop X₂)] -
        (n - 2) * (κ * Ψ₁.1 x ![X₂] - Ψ₁.1 x ![Sop X₂] + (n - 1) * Θ₁.1 x ![X₂])) = 0 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hR : (∑ j, evalCovTensor0 (riemannField g x)
      ![g.sharp x (SmoothForm.degreeOneEquiv π₁ x), b j, X₂, d j]) =
      -π₁.1 x ![g.ricciOp g.leviCivitaConnection x X₂] := by
    rw [← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    simp_rw [show ∀ j, -evalCovTensor0 (riemannField g x) ![g.sharp x
        (SmoothForm.degreeOneEquiv π₁ x), b j, X₂, d j] = evalCovTensor0 (riemannField g x)
        ![d j, X₂, g.sharp x (SmoothForm.degreeOneEquiv π₁ x), b j] from fun j ↦ by
      rw [evalCovTensor0_riemannField_swap_pairs, evalCovTensor0_riemannField_swap01, neg_neg]]
    dsimp only [d]
    rw [sum_contract04_left g (riemannField g) b X₂ _, contractTensor04_riemannField,
      evalCovTensor0_ricciField, vec2_0, vec2_1, ← g.apply_ricciOp_apply g.leviCivitaConnection,
      g.apply_comm, g.apply_sharp_apply]
    exact SmoothForm.degreeOneEquiv_coe_apply π₁ x _
  have htg : (∑ j, g x (d j) (b j)) = (Module.finrank ℝ E : ℝ) := by
    simpa only [evalCovTensor0_metricField_pair, traceTensor02_metricField] using
      sum_dualBasis_trace g (metricField g) b
  have htS : (∑ j, evalCovTensor0 (ricciField g x) ![d j, b j]) = scalarCurv g x := by
    simpa only [traceTensor02_ricciField] using sum_dualBasis_trace g (ricciField g) b
  have htS2 : (∑ j, evalCovTensor0 (ricciSqField g x) ![d j, b j]) = ricciSqTrace g x := by
    simpa only [traceTensor02_ricciSqField] using sum_dualBasis_trace g (ricciSqField g) b
  have hmg (φ : SmoothForm I M ℝ 1) : (∑ j, φ.1 x ![d j] * g x X₂ (b j)) = φ.1 x ![X₂] := by
    dsimp only [d]; exact sum_dualBasis_oneForm_mul_metric g b φ X₂
  have hmS (φ : SmoothForm I M ℝ 1) : (∑ j, φ.1 x ![d j] * evalCovTensor0 (ricciField g x)
      ![X₂, b j]) = φ.1 x ![g.ricciOp g.leviCivitaConnection x X₂] := by
    dsimp only [d]; rw [sum_dualBasis_oneForm_mul_tensor g b φ (ricciField g) X₂,
      metricEndo_ricciField]
  have hmS2 (φ : SmoothForm I M ℝ 1) : (∑ j, φ.1 x ![d j] * evalCovTensor0 (ricciSqField g x)
      ![X₂, b j]) = φ.1 x ![g.ricciOp g.leviCivitaConnection x
      (g.ricciOp g.leviCivitaConnection x X₂)] := by
    dsimp only [d]; rw [sum_dualBasis_oneForm_mul_tensor g b φ (ricciSqField g) X₂,
      metricEndo_ricciSqField]
  have hSm (φ : SmoothForm I M ℝ 1) (u) :
      (∑ j, φ.1 x ![g.ricciOp g.leviCivitaConnection x (d j)] * g x u (b j)) =
        φ.1 x ![g.ricciOp g.leviCivitaConnection x u] := by
    let α : TangentSpace I x →ₗ[ℝ] ℝ :=
      (SmoothForm.degreeOneEquiv φ x).toLinearMap.comp (g.ricciOp g.leviCivitaConnection x)
    have hα (w) : α w = φ.1 x ![g.ricciOp g.leviCivitaConnection x w] :=
      SmoothForm.degreeOneEquiv_apply_apply_vec φ x _
    simpa only [hα] using dualBasis_sum_apply_right g b α u
  have hSS (φ : SmoothForm I M ℝ 1) : (∑ j, φ.1 x ![g.ricciOp g.leviCivitaConnection x (d j)] *
      evalCovTensor0 (ricciField g x) ![X₂, b j]) = φ.1 x ![g.ricciOp g.leviCivitaConnection x
      (g.ricciOp g.leviCivitaConnection x X₂)] := by
    simp_rw [show ∀ j, evalCovTensor0 (ricciField g x) ![X₂, b j] =
      g x (g.ricciOp g.leviCivitaConnection x X₂) (b j) from fun j ↦ by
      rw [evalCovTensor0_ricciField, vec2_0, vec2_1,
        ← g.apply_ricciOp_apply g.leviCivitaConnection]]
    exact hSm φ _
  have hsum := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦
    sgk_first_contraction g hsgk x X₂ (d j) (b j)
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, hR, htg, htS, htS2, hmg, hmS, hmS2, hSm _ X₂,
    hSS] at hsum; dsimp only; linear_combination hsum

/-- Sharp characterization of non-uniqueness of associated `1`-forms in `T-SGK_n`. -/
theorem th31_nonuniqueness_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {T : TensorField0 I M 4} {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁) :
    (∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧ IsTensorSGKWith g T π₁' Φ₁' Ψ₁' Θ₁') ↔
      ∃ α β γ δ : SmoothForm I M ℝ 1, (α, β, γ, δ) ≠ (0, 0, 0, 0) ∧
        oneFormTensorProd α T +
          oneFormTensorProd β (kulkarniNomizuTensor0 (ricciField g) (ricciField g)) +
          oneFormTensorProd γ (kulkarniNomizuTensor0 (metricField g) (ricciField g)) +
          oneFormTensorProd δ (kulkarniNomizuTensor0 (metricField g) (metricField g)) = 0 := by
  rw [isTensorSGKWith_def] at h; constructor
  · rintro ⟨π₁', Φ₁', Ψ₁', Θ₁', hne, h'⟩; rw [isTensorSGKWith_def] at h'
    refine ⟨π₁' - π₁, Φ₁' - Φ₁, Ψ₁' - Ψ₁, Θ₁' - Θ₁, fun heq ↦ hne ?_,
      tensorField0_ext fun x v ↦ ?_⟩
    · simp only [Prod.mk.injEq, sub_eq_zero] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · have hx := congrArg (fun R ↦ evalCovTensor0 (R x) v) (h.symm.trans h')
      simp only [Pi.add_apply, Pi.zero_apply, evalCovTensor0_add, evalCovTensor0_zero,
        evalCovTensor0_oneFormTensorProd, smoothForm_sub_apply] at hx ⊢; linarith
  · rintro ⟨α, β, γ, δ, hne, hrel⟩; refine ⟨π₁ + α, Φ₁ + β, Ψ₁ + γ, Θ₁ + δ, fun heq ↦ hne ?_, ?_⟩
    · simp only [Prod.mk.injEq, add_eq_left] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · rw [isTensorSGKWith_def]; refine tensorField0_ext fun x v ↦ ?_
      have hx := congrArg (fun R ↦ evalCovTensor0 (R x) v) h
      have hr := congrArg (fun R ↦ evalCovTensor0 (R x) v) hrel
      simp only [Pi.add_apply, Pi.zero_apply, evalCovTensor0_add, evalCovTensor0_zero,
        evalCovTensor0_oneFormTensorProd, smoothForm_add_apply] at hx hr ⊢; linarith

/-- In dimension `3`, the conformal curvature tensor `C` vanishes identically on every
semi-Riemannian manifold of arbitrary signature. -/
theorem conformalCurvature_eq_zero_of_finrank_eq_three
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : Module.finrank ℝ E = 3) :
    conformalCurvature g = 0 := by
  have hn : (Module.finrank ℝ E : ℝ) = 3 := by exact_mod_cast hdim
  have hcontract : contractTensor04 g (conformalCurvature g) = 0 := by
    rw [conformalCurvature_def, contractTensor04_add, contractTensor04_sub,
      contractTensor04_const_smul, contractTensor04_smul, contractTensor04_riemannField,
      contractTensor04_metric_wedge_ricci, contractTensor04_metric_wedge_metric]
    refine tensorField0_ext fun x v ↦ ?_
    simp only [Pi.zero_apply, evalCovTensor0_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
      Pi.smul_apply, evalCovTensor0_add, evalCovTensor0_sub, evalCovTensor0_smul, hn]; ring
  refine tensorField0_ext fun x v ↦ ?_; rw [Pi.zero_apply, evalCovTensor0_zero]
  obtain ⟨b₀, hb₀⟩ := (g x).toBilinForm.exists_orthogonal_basis ⟨fun u v ↦ g.apply_comm x u v⟩
  let e : Module.Basis (Fin 3) ℝ (TangentSpace I x) := b₀.reindex (finCongr hdim)
  have he {i j : Fin 3} (hij : i ≠ j) : g x (e i) (e j) = 0 := by
    dsimp only [e]; rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hb₀ ((finCongr hdim).symm.injective.ne hij)
  let c : Fin 3 → ℝ := fun i ↦ g x (e i) (e i)
  have hc_ne (i : Fin 3) : c i ≠ 0 := fun hci ↦
    e.ne_zero i <| (g.nondegenerate x).1 (e i) fun w ↦ by
      rw [← e.sum_repr w, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]; by_cases hij : i = j
      · subst hij; simp [c, hci]
      · simp [he hij]
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) e
  have hd (i : Fin 3) : d i = (c i)⁻¹ • e i := metric_ext_left g fun w ↦ by
    rw [← e.sum_repr w, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; congr 1
    change (g x).toBilinForm (d i) (e j) = g x ((c i)⁻¹ • e i) (e j)
    rw [LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) e i j, map_smul,
      _root_.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [c, inv_mul_cancel₀ (hc_ne i)]
    · simp [Ne.symm hij, he hij]
  let C (u₁ u₂ u₃ u₄ : TangentSpace I x) : ℝ :=
    evalCovTensor0 (conformalCurvature g x) ![u₁, u₂, u₃, u₄]
  have hCeq (u₁ u₂ u₃ u₄) : C u₁ u₂ u₃ u₄ = evalCovTensor0 (riemannField g x) ![u₁, u₂, u₃, u₄] -
      ((Module.finrank ℝ E : ℝ) - 2)⁻¹ * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g)
        (ricciField g) x) ![u₁, u₂, u₃, u₄] + (scalarCurv g x / (2 * ((Module.finrank ℝ E : ℝ) -
        1) * ((Module.finrank ℝ E : ℝ) - 2))) * evalCovTensor0 (kulkarniNomizuTensor0
        (metricField g) (metricField g) x) ![u₁, u₂, u₃, u₄] := by
    dsimp only [C]; rw [conformalCurvature_def]; simp only [Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply', Pi.smul_apply, evalCovTensor0_add, evalCovTensor0_sub, evalCovTensor0_smul]
  have hC01 (u₁ u₂ u₃ u₄) : C u₁ u₂ u₃ u₄ = -C u₂ u₁ u₃ u₄ := by
    simp only [hCeq, evalCovTensor0_riemannField_swap01 g x u₁ u₂ u₃ u₄,
      evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair, vec4_0, vec4_1, vec4_2,
      vec4_3]; ring
  have hC23 (u₁ u₂ u₃ u₄) : C u₁ u₂ u₃ u₄ = -C u₁ u₂ u₄ u₃ := by
    simp only [hCeq, evalCovTensor0_riemannField_swap23 g x u₁ u₂ u₃ u₄,
      evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair, vec4_0, vec4_1, vec4_2,
      vec4_3]; ring
  have hCp (u₁ u₂ u₃ u₄) : C u₁ u₂ u₃ u₄ = C u₃ u₄ u₁ u₂ := by
    simp only [hCeq, evalCovTensor0_riemannField_swap_pairs g x u₁ u₂ u₃ u₄,
      evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair,
      evalCovTensor0_ricciField_swap g x, g.apply_comm x, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  have hCs01 (u v w) : C u u v w = 0 := by have := hC01 u u v w; linarith
  have hCs23 (u v w) : C u v w w = 0 := by have := hC23 u v w w; linarith
  have hCtr (i j : Fin 3) : ∑ k : Fin 3, (c k)⁻¹ * C (e k) (e i) (e j) (e k) = 0 := by
    have hc0 := congrArg (fun T ↦ evalCovTensor0 (T x) ![e i, e j]) hcontract
    rw [evalCovTensor0_contractTensor04_eq_sum_dualBasis g (conformalCurvature g) x e] at hc0
    simp only [Pi.zero_apply, evalCovTensor0_zero, vec2_0, vec2_1] at hc0
    rwa [show (∑ k : Fin 3, evalCovTensor0 (conformalCurvature g x)
        ![(g x).toBilinForm.dualBasis (g.nondegenerate x) e k, e i, e j, e k]) =
        ∑ k : Fin 3, (c k)⁻¹ * C (e k) (e i) (e j) (e k) from Finset.sum_congr rfl fun k _ ↦ by
      change evalCovTensor0 (conformalCurvature g x) ![d k, e i, e j, e k] = _; rw [hd k]
      have hm := evalCovTensor0_update_smul (conformalCurvature g x) ![0, e i, e j, e k] 0 (c k)⁻¹
        (e k); rwa [upd4_0, upd4_0] at hm] at hc0
  have r0 := hCtr 0 0; have r1 := hCtr 1 1; have r2 := hCtr 2 2
  have m01 := hCtr 0 1; have m02 := hCtr 0 2; have m12 := hCtr 1 2
  simp only [Fin.sum_univ_three, hCs01, mul_zero, add_zero, zero_add] at r0 r1 r2
  simp only [Fin.sum_univ_three, hCs01, hCs23, mul_zero, add_zero, zero_add] at m01 m02 m12
  rw [← hCp (e 0) (e 1) (e 1) (e 0), ← hCp (e 0) (e 2) (e 2) (e 0)] at r0
  rw [← hCp (e 1) (e 2) (e 2) (e 1)] at r1; have hi (i) : (c i)⁻¹ ≠ 0 := inv_ne_zero (hc_ne i)
  have hs01 : (c 0)⁻¹ * (c 1)⁻¹ * C (e 0) (e 1) (e 1) (e 0) = 0 := by
    linear_combination (2⁻¹ : ℝ) * ((c 0)⁻¹ * r0 + (c 1)⁻¹ * r1 - (c 2)⁻¹ * r2)
  have s01 : C (e 0) (e 1) (e 1) (e 0) = 0 :=
    (mul_eq_zero.mp hs01).resolve_left (mul_ne_zero (hi 0) (hi 1))
  have hs02 : (c 2)⁻¹ * C (e 0) (e 2) (e 2) (e 0) = 0 := by
    linear_combination r0 - (c 1)⁻¹ * s01
  have s02 : C (e 0) (e 2) (e 2) (e 0) = 0 := (mul_eq_zero.mp hs02).resolve_left (hi 2)
  have hs12 : (c 1)⁻¹ * C (e 1) (e 2) (e 2) (e 1) = 0 := by
    linear_combination r2 - (c 0)⁻¹ * s02
  have s12 : C (e 1) (e 2) (e 2) (e 1) = 0 := (mul_eq_zero.mp hs12).resolve_left (hi 1)
  have c01 : C (e 2) (e 0) (e 1) (e 2) = 0 := (mul_eq_zero.mp m01).resolve_left (hi 2)
  have c02 : C (e 1) (e 0) (e 2) (e 1) = 0 := (mul_eq_zero.mp m02).resolve_left (hi 1)
  have c12 : C (e 0) (e 1) (e 2) (e 0) = 0 := (mul_eq_zero.mp m12).resolve_left (hi 0)
  have hpair (i j k l : Fin 3) (hij : i < j) (hkl : k < l) : C (e i) (e j) (e k) (e l) = 0 := by
    have hp {a b : Fin 3} (hab : a < b) : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) :=
      by omega
    rcases hp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hp hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
        | (rw [hC23, neg_eq_zero]; exact s01)
        | (rw [hC23, neg_eq_zero]; exact s02)
        | (rw [hC23, neg_eq_zero]; exact s12)
        | (rw [hC23, neg_eq_zero]; exact c12)
        | (rw [hC01, neg_eq_zero]; exact c01)
        | (rw [hC01, hC23, neg_neg]; exact c02)
        | (rw [hCp, hC23, neg_eq_zero]; exact c12)
        | (rw [hCp, hC01, neg_eq_zero]; exact c01)
        | (rw [hCp, hC01, hC23, neg_neg]; exact c02)
  have hall (i j k l : Fin 3) : C (e i) (e j) (e k) (e l) = 0 := by
    rcases lt_trichotomy i j with hij | rfl | hji <;>
      rcases lt_trichotomy k l with hkl | rfl | hlk <;>
      first
        | exact hCs01 _ _ _
        | exact hCs23 _ _ _
        | exact hpair _ _ _ _ hij hkl
        | (rw [hC23, neg_eq_zero]; exact hpair _ _ _ _ hij hlk)
        | (rw [hC01, neg_eq_zero]; exact hpair _ _ _ _ hji hkl)
        | (rw [hC01, hC23, neg_neg]; exact hpair _ _ _ _ hji hlk)
  let M4 := covTensor0ToMultilinear (conformalCurvature g x)
  rw [← covTensor0ToMultilinear_apply (conformalCurvature g x) v]; change M4 v = 0
  rw [show v = fun k : Fin 4 ↦ ∑ i : Fin 3, e.repr (v k) i • e i from
    funext fun k ↦ (e.sum_repr (v k)).symm]
  simp_rw [M4.map_sum_finset, M4.map_smul_univ]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [smul_eq_mul, mul_eq_zero]; right; dsimp only [M4]; rw [covTensor0ToMultilinear_apply,
      show (fun r ↦ e (i r)) = ![e (i 0), e (i 1), e (i 2), e (i 3)] from
        (by ext r; fin_cases r <;> rfl)]; exact hall (i 0) (i 1) (i 2) (i 3)

private lemma exists_smoothForm_ne_zero_at (hdim : 1 ≤ Module.finrank ℝ E) (x₀ : M) :
    ∃ η₀ : SmoothForm I M ℝ 1, ∃ v₀ : TangentSpace I x₀, η₀.1 x₀ ![v₀] = 1 := by
  obtain ⟨ρ⟩ := (inferInstance : Nonempty (SmoothBumpFunction I x₀))
  let b := Module.finBasis ℝ E; let ℓ : E →L[ℝ] ℝ := (b.coord ⟨0, by omega⟩).toContinuousLinearMap
  let f : M → ℝ := fun y ↦ ρ y * ℓ (extChartAt I x₀ y)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    simpa only [f, smul_eq_mul, Function.comp_apply] using
      ρ.contMDiff_smul (ℓ.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
  let v₀ : TangentSpace I x₀ := b ⟨0, by omega⟩
  refine ⟨scalarDiffForm f hf, v₀, ?_⟩
  have hev : f =ᶠ[𝓝 x₀] fun y ↦ ℓ (extChartAt I x₀ y) := by
    filter_upwards [ρ.eventuallyEq_one] with y hy; simp only [f, hy, Pi.one_apply, one_mul]
  have hdx : MDiffAt (extChartAt I x₀) x₀ :=
    ((contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).contMDiffAt
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))).mdifferentiableAt (by simp)
  rw [scalarDiffForm_apply, hev.mvfderiv_eq,
    show (fun y ↦ ℓ (extChartAt I x₀ y)) = ℓ ∘ extChartAt I x₀ from rfl,
    ℓ.mvfderiv_comp_apply hdx v₀,
    TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl v₀]
  change (b.coord ⟨0, by omega⟩) (b ⟨0, by omega⟩) = 1; simp

/-- Every nonempty smooth manifold of positive dimension carries a nonzero smooth `1`-form. -/
theorem exists_smoothForm_ne_zero [Nonempty M] (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ η₀ : SmoothForm I M ℝ 1, η₀ ≠ 0 := by
  obtain ⟨η₀, v₀, hv⟩ := exists_smoothForm_ne_zero_at (I := I) hdim (Classical.arbitrary M)
  refine ⟨η₀, fun h0 ↦ ?_⟩
  have heq : η₀.1 (Classical.arbitrary M) ![v₀] = 0 := by rw [h0]; rfl
  linarith

private lemma nonunique_of_tensor_rel [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 1 ≤ Module.finrank ℝ E)
    {T : TensorField0 I M 4} {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁) (f₃ f₂ f₁ : M → ℝ)
    (hf₃ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₃) (hf₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₂)
    (hf₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁)
    (hrel : ∀ (x : M) (v : Fin 4 → TangentSpace I x), evalCovTensor0 (T x) v =
      f₁ x * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x) v +
        f₂ x * evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x) v +
        f₃ x * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField g) (ricciField g) x) v) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧ IsTensorSGKWith g T π₁' Φ₁' Ψ₁' Θ₁' := by
  obtain ⟨η₀, hη₀⟩ := exists_smoothForm_ne_zero (I := I) (M := M) hdim
  refine ⟨π₁ + η₀, Φ₁ - smulOneForm f₃ hf₃ η₀, Ψ₁ - smulOneForm f₂ hf₂ η₀,
    Θ₁ - smulOneForm f₁ hf₁ η₀, fun heq ↦ hη₀ (add_eq_left.mp (Prod.mk.inj heq).1), ?_⟩
  rw [isTensorSGKWith_def] at h ⊢; refine tensorField0_ext fun x v ↦ ?_
  have hx := congrArg (fun R ↦ evalCovTensor0 (R x) v) h
  simp only [Pi.add_apply, evalCovTensor0_add, evalCovTensor0_oneFormTensorProd,
    smoothForm_add_apply, smoothForm_sub_apply, smulOneForm_apply] at hx ⊢
  rw [hrel x (Fin.init v)] at hx ⊢; linarith

private lemma riemannField_eval_of_finrank_eq_three
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : Module.finrank ℝ E = 3)
    (x : M) (v : Fin 4 → TangentSpace I x) :
    evalCovTensor0 (riemannField g x) v = -(scalarCurv g x / 4) *
      evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (metricField g) x) v +
      evalCovTensor0 (kulkarniNomizuTensor0 (metricField g) (ricciField g) x) v := by
  have hCx := congrArg (fun T ↦ evalCovTensor0 (T x) v)
    (conformalCurvature_eq_zero_of_finrank_eq_three g hdim)
  have hn : (Module.finrank ℝ E : ℝ) = 3 := by exact_mod_cast hdim
  rw [conformalCurvature_def] at hCx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
    Pi.smul_apply, evalCovTensor0_add, evalCovTensor0_sub, evalCovTensor0_smul, Pi.zero_apply,
    evalCovTensor0_zero, hn] at hCx; linarith

/-- Theorem 3.1 (`main.tex:227–229`) holds in dimension `3`: associated
`1`-forms of any `SGK_3` manifold are non-unique. -/
theorem nonunique_associated_forms_of_finrank_eq_three [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : Module.finrank ℝ E = 3)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧ IsSGKWith g π₁' Φ₁' Ψ₁' Θ₁' := by
  obtain ⟨π₁', Φ₁', Ψ₁', Θ₁', hne, h'⟩ := nonunique_of_tensor_rel g (by omega)
    ((isSGKWith_def g _ _ _ _).mp h) (fun _ ↦ 0) (fun _ ↦ 1) (fun x ↦ -(scalarCurv g x / 4))
    contMDiff_const contMDiff_const ((contMDiff_scalarCurv g).div_const 4).neg fun x v ↦ by
      rw [riemannField_eval_of_finrank_eq_three g hdim x v]; ring
  exact ⟨π₁', Φ₁', Ψ₁', Θ₁', hne, (isSGKWith_def g _ _ _ _).mpr h'⟩

/-- Note (`main.tex:253`) in dimension `3` for `C-SGK_3`. -/
theorem nonunique_associated_forms_conformal_of_finrank_eq_three [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : Module.finrank ℝ E = 3)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (conformalCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (conformalCurvature g) π₁' Φ₁' Ψ₁' Θ₁' :=
  nonunique_of_tensor_rel g (by omega) h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) contMDiff_const
    contMDiff_const contMDiff_const fun x v ↦ by
      rw [conformalCurvature_eq_zero_of_finrank_eq_three g hdim]; simp

/-- Note (`main.tex:253`) in dimension `3` for `W-SGK_3`. -/
theorem nonunique_associated_forms_concircular_of_finrank_eq_three [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : Module.finrank ℝ E = 3)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (concircularCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (concircularCurvature g) π₁' Φ₁' Ψ₁' Θ₁' :=
  nonunique_of_tensor_rel g (by omega) h (fun _ ↦ 0) (fun _ ↦ 1) (fun x ↦ -(scalarCurv g x / 3))
    contMDiff_const contMDiff_const ((contMDiff_scalarCurv g).div_const 3).neg fun x v ↦ by
      have hn : (Module.finrank ℝ E : ℝ) = 3 := by exact_mod_cast hdim
      rw [concircularCurvature_def]; simp only [Pi.sub_apply, Pi.smul_apply', evalCovTensor0_sub,
        evalCovTensor0_smul, hn, riemannField_eval_of_finrank_eq_three g hdim x v]; ring

/-- Note (`main.tex:253`) in dimension `3` for `K-SGK_3`. -/
theorem nonunique_associated_forms_conharmonic_of_finrank_eq_three [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : Module.finrank ℝ E = 3)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (conharmonicCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (conharmonicCurvature g) π₁' Φ₁' Ψ₁' Θ₁' :=
  nonunique_of_tensor_rel g (by omega) h (fun _ ↦ 0) (fun _ ↦ 0) (fun x ↦ -(scalarCurv g x / 4))
    contMDiff_const contMDiff_const ((contMDiff_scalarCurv g).div_const 4).neg fun x v ↦ by
      have hn : (Module.finrank ℝ E : ℝ) = 3 := by exact_mod_cast hdim
      rw [conharmonicCurvature_def]; simp only [Pi.sub_apply, Pi.smul_apply, evalCovTensor0_sub,
        evalCovTensor0_smul, hn, riemannField_eval_of_finrank_eq_three g hdim x v]; ring

private lemma projectiveCurvature_eq_concircularCurvature_of_isEinstein
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 2 ≤ Module.finrank ℝ E)
    (he : IsEinsteinManifold g) : projectiveCurvature g = concircularCurvature g := by
  refine tensorField0_ext fun x v ↦ ?_
  have hS (u w : TangentSpace I x) : evalCovTensor0 (ricciField g x) ![u, w] =
      (scalarCurv g x / (Module.finrank ℝ E : ℝ)) * g x u w := by
    simpa only [Pi.smul_apply', evalCovTensor0_smul, evalCovTensor0_metricField_pair] using
      congrArg (fun T ↦ evalCovTensor0 (T x) ![u, w]) ((isEinsteinManifold_def g).mp he)
  rw [projectiveCurvature_def, concircularCurvature_def]; simp only [Pi.sub_apply, Pi.smul_apply',
    Pi.smul_apply, evalCovTensor0_sub, evalCovTensor0_smul, evalCovTensor0_wedgeTensor04,
    evalCovTensor0_kulkarniNomizuTensor0, evalCovTensor0_metricField_pair, hS]
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (by omega : Module.finrank ℝ E ≠ 0)
  rw [g.apply_comm x (v 0) (v 3), g.apply_comm x (v 1) (v 3), g.apply_comm x (v 0) (v 2),
    g.apply_comm x (v 1) (v 2)]; field_simp [hn]; ring

/-- Conditional repair of the Note (`main.tex:253`) in dimension `3` for `P-SGK_3`: when `(M, g)`
is Einstein (`P = W`), its associated `1`-forms are non-unique. Without extra hypotheses, `P-SGK_n`
non-uniqueness fails in general (see `example1_isProjectiveSGK_unique_associated_forms`). -/
theorem nonunique_associated_forms_projective_of_finrank_eq_three [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : Module.finrank ℝ E = 3)
    (he : IsEinsteinManifold g) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (projectiveCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (projectiveCurvature g) π₁' Φ₁' Ψ₁' Θ₁' := by
  rw [projectiveCurvature_eq_concircularCurvature_of_isEinstein g (by omega) he] at h ⊢
  exact nonunique_associated_forms_concircular_of_finrank_eq_three g hdim h

/-- Theorem 3.1 (`main.tex:227–229`) holds on every nonempty Roter-type
manifold (`RT_n`, `n ≥ 3`): associated `1`-forms are non-unique. -/
theorem nonunique_associated_forms_of_isRoterTypeWith [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 3 ≤ Module.finrank ℝ E)
    {N₁ N₂ N₃ : M → ℝ} (hrt : IsRoterTypeWith g N₁ N₂ N₃) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧ IsSGKWith g π₁' Φ₁' Ψ₁' Θ₁' := by
  rcases (isRoterTypeWith_def g N₁ N₂ N₃).mp hrt with ⟨hN₁, hN₂, hN₃, hR⟩
  obtain ⟨π₁', Φ₁', Ψ₁', Θ₁', hne, h'⟩ := nonunique_of_tensor_rel g (by omega)
    ((isSGKWith_def g _ _ _ _).mp h) N₃ N₂ N₁ hN₃ hN₂ hN₁ fun x v ↦ by
      rw [hR]; simp only [Pi.add_apply, Pi.smul_apply', evalCovTensor0_add, evalCovTensor0_smul]
  exact ⟨π₁', Φ₁', Ψ₁', Θ₁', hne, (isSGKWith_def g _ _ _ _).mpr h'⟩

/-- Note (`main.tex:253`) on Roter-type manifolds (`RT_n`, `n ≥ 3`) for `C-SGK_n`. -/
theorem nonunique_associated_forms_conformal_of_isRoterTypeWith [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 3 ≤ Module.finrank ℝ E)
    {N₁ N₂ N₃ : M → ℝ} (hrt : IsRoterTypeWith g N₁ N₂ N₃)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (conformalCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (conformalCurvature g) π₁' Φ₁' Ψ₁' Θ₁' := by
  rcases (isRoterTypeWith_def g N₁ N₂ N₃).mp hrt with ⟨hN₁, hN₂, hN₃, hR⟩
  let n : ℝ := Module.finrank ℝ E
  exact nonunique_of_tensor_rel g (by omega) h N₃ (fun x ↦ N₂ x - (n - 2)⁻¹)
    (fun x ↦ N₁ x + scalarCurv g x / (2 * (n - 1) * (n - 2))) hN₃
    (hN₂.sub contMDiff_const) (hN₁.add ((contMDiff_scalarCurv g).div_const _)) fun x v ↦ by
      rw [conformalCurvature_def, hR]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
        Pi.smul_apply, evalCovTensor0_add, evalCovTensor0_sub, evalCovTensor0_smul, n]; ring

/-- Note (`main.tex:253`) on Roter-type manifolds (`RT_n`, `n ≥ 3`) for `W-SGK_n`. -/
theorem nonunique_associated_forms_concircular_of_isRoterTypeWith [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 3 ≤ Module.finrank ℝ E)
    {N₁ N₂ N₃ : M → ℝ} (hrt : IsRoterTypeWith g N₁ N₂ N₃)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (concircularCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (concircularCurvature g) π₁' Φ₁' Ψ₁' Θ₁' := by
  rcases (isRoterTypeWith_def g N₁ N₂ N₃).mp hrt with ⟨hN₁, hN₂, hN₃, hR⟩
  let n : ℝ := Module.finrank ℝ E
  exact nonunique_of_tensor_rel g (by omega) h N₃ N₂
    (fun x ↦ N₁ x - scalarCurv g x / (2 * n * (n - 1))) hN₃ hN₂
    (hN₁.sub ((contMDiff_scalarCurv g).div_const _)) fun x v ↦ by
      rw [concircularCurvature_def, hR]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
        evalCovTensor0_add, evalCovTensor0_sub, evalCovTensor0_smul, n]; ring

/-- Note (`main.tex:253`) on Roter-type manifolds (`RT_n`, `n ≥ 3`) for `K-SGK_n`. -/
theorem nonunique_associated_forms_conharmonic_of_isRoterTypeWith [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 3 ≤ Module.finrank ℝ E)
    {N₁ N₂ N₃ : M → ℝ} (hrt : IsRoterTypeWith g N₁ N₂ N₃)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (conharmonicCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (conharmonicCurvature g) π₁' Φ₁' Ψ₁' Θ₁' := by
  rcases (isRoterTypeWith_def g N₁ N₂ N₃).mp hrt with ⟨hN₁, hN₂, hN₃, hR⟩
  let n : ℝ := Module.finrank ℝ E
  exact nonunique_of_tensor_rel g (by omega) h N₃ (fun x ↦ N₂ x - (n - 2)⁻¹) N₁ hN₃
    (hN₂.sub contMDiff_const) hN₁ fun x v ↦ by
      rw [conharmonicCurvature_def, hR]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
        Pi.smul_apply, evalCovTensor0_add, evalCovTensor0_sub, evalCovTensor0_smul, n]; ring

/-- Conditional repair of the Note (`main.tex:253`) on Einstein Roter-type manifolds (`RT_n`,
`n ≥ 3`) for `P-SGK_n` (`P = W`). Without `IsEinsteinManifold g` or linear dependence of
`{S ∧ S, g ∧ S, g ∧ g}`, `P-SGK_n` non-uniqueness fails even on proper `RT_4`. -/
theorem nonunique_associated_forms_projective_of_isRoterTypeWith [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 3 ≤ Module.finrank ℝ E)
    (he : IsEinsteinManifold g) {N₁ N₂ N₃ : M → ℝ} (hrt : IsRoterTypeWith g N₁ N₂ N₃)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (projectiveCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (projectiveCurvature g) π₁' Φ₁' Ψ₁' Θ₁' := by
  rw [projectiveCurvature_eq_concircularCurvature_of_isEinstein g (by omega) he] at h ⊢
  exact nonunique_associated_forms_concircular_of_isRoterTypeWith g hdim hrt h

/-- Conditional repair of the Note (`main.tex:253`) for `P-SGK_n`: whenever `{S ∧ S, g ∧ S,
g ∧ g}` satisfies a nontrivial smooth linear dependence `f₃ (S ∧ S) + f₂ (g ∧ S) + f₁ (g ∧ g) = 0`,
associated `1`-forms of `P-SGK_n` are non-unique. -/
theorem nonunique_associated_forms_projective_of_kn_dependent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hdim : 3 ≤ Module.finrank ℝ E)
    {f₁ f₂ f₃ : M → ℝ} (hf₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁) (hf₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₂)
    (hf₃ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₃) (hne : ∃ x : M, f₁ x ≠ 0 ∨ f₂ x ≠ 0 ∨ f₃ x ≠ 0)
    (hrel : ∀ x : M,
      f₁ x • kulkarniNomizuTensor0 (metricField g) (metricField g) x +
        f₂ x • kulkarniNomizuTensor0 (metricField g) (ricciField g) x +
        f₃ x • kulkarniNomizuTensor0 (ricciField g) (ricciField g) x = 0)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsTensorSGKWith g (projectiveCurvature g) π₁ Φ₁ Ψ₁ Θ₁) :
    ∃ π₁' Φ₁' Ψ₁' Θ₁' : SmoothForm I M ℝ 1,
      (π₁', Φ₁', Ψ₁', Θ₁') ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
        IsTensorSGKWith g (projectiveCurvature g) π₁' Φ₁' Ψ₁' Θ₁' := by
  obtain ⟨x₀, hfx₀⟩ := hne
  obtain ⟨η₀, v₀, hv₀⟩ := exists_smoothForm_ne_zero_at (I := I) (by omega) x₀
  refine ⟨π₁, Φ₁ + smulOneForm f₃ hf₃ η₀, Ψ₁ + smulOneForm f₂ hf₂ η₀,
    Θ₁ + smulOneForm f₁ hf₁ η₀, fun heq ↦ ?_, ?_⟩
  · simp only [Prod.mk.injEq, add_eq_left] at heq
    rcases heq with ⟨_, hΦ, hΨ, hΘ⟩
    have ev0 {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f}
        (h0 : smulOneForm f hf η₀ = 0) : f x₀ = 0 := by
      have hev := congrArg (fun (α : SmoothForm I M ℝ 1) ↦ α.1 x₀ ![v₀]) h0
      rw [smulOneForm_apply, hv₀, mul_one] at hev
      exact hev.trans rfl
    rcases hfx₀ with h1 | h2 | h3
    · exact h1 (ev0 hΘ)
    · exact h2 (ev0 hΨ)
    · exact h3 (ev0 hΦ)
  · rw [isTensorSGKWith_def] at h ⊢; refine tensorField0_ext fun x v ↦ ?_
    have hx := congrArg (fun R ↦ evalCovTensor0 (R x) v) h
    have hr := congrArg (fun R ↦ evalCovTensor0 R (Fin.init v)) (hrel x)
    simp only [Pi.add_apply, evalCovTensor0_add, evalCovTensor0_zero, evalCovTensor0_smul,
      evalCovTensor0_oneFormTensorProd, smoothForm_add_apply, smulOneForm_apply] at hx hr ⊢
    linear_combination hx - η₀.1 x ![v (Fin.last 4)] * hr

end Theorem31


end

end Papers.arxiv_1504_02535
