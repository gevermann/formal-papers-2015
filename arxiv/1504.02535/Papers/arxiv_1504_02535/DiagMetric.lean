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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Coordinate Frames and Diagonal Semi-Riemannian Metrics

Coordinate-frame vector fields, `1`-forms, diagonal semi-Riemannian metrics `diagMetric`,
Christoffel symbols, and curvature/covariant-derivative coordinate formulas on open subsets
`U ⊆ EuclideanSpace ℝ (Fin n)`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Topology

noncomputable section
/-! ### 1. Coordinate Frames and Diagonal Semi-Riemannian Metrics on Open Subsets -/

section CoordFramework

variable {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))

/-- Standard `i`-th coordinate vector field on `U ⊆ EuclideanSpace ℝ (Fin n)`. -/
def coordVec (i : Fin n) (x : U) : TangentSpace (𝓡 n) x :=
  (tangentSpaceCastModel (𝓡 n) x).symm (EuclideanSpace.basisFun (Fin n) ℝ i)

theorem coordVec_def (i : Fin n) (x : U) : coordVec U i x =
    (tangentSpaceCastModel (𝓡 n) x).symm (EuclideanSpace.basisFun (Fin n) ℝ i) := by rfl

private def ambientCoordVec (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TangentSpace (𝓡 n) x :=
  (tangentSpaceCastModel (𝓡 n) x).symm (EuclideanSpace.basisFun (Fin n) ℝ i)

private theorem coordVec_eq_mpullback (i : Fin n) : coordVec U i = VectorField.mpullback
    (𝓡 n) (𝓡 n) (Subtype.val : U → EuclideanSpace ℝ (Fin n)) (ambientCoordVec n i) := by
  funext x; rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]
  change coordVec U i x = (tangentSpaceOpenEquiv (I := 𝓡 n) x).symm (ambientCoordVec n i x.1)
  rw [tangentSpaceOpenEquiv_symm_apply]; rfl

theorem contMDiff_coordVec (i : Fin n) : CMDiff ∞ (T% (coordVec U i)) := by
  rw [coordVec_eq_mpullback]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mpullback_vectorField
    (contMDiff_subtype_val (I := 𝓡 n) (U := U))
    (fun x ↦ ⟨tangentSpaceOpenEquiv (I := 𝓡 n) x, (mfderiv_subtype_val x).symm⟩) le_rfl

theorem mdifferentiableAt_coordVec (i : Fin n) (x : U) : MDiffAt (T% (coordVec U i)) x :=
  (contMDiff_coordVec U i x).mdifferentiableAt (by simp)

theorem mlieBracket_coordVec (i j : Fin n) :
    mlieBracket (𝓡 n) (coordVec U i) (coordVec U j) = 0 := by
  have ha (k : Fin n) : CMDiff ∞ (T% (ambientCoordVec n k)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  ext x; rw [coordVec_eq_mpullback U i, coordVec_eq_mpullback U j,
    ← VectorField.mpullback_mlieBracket (V := ambientCoordVec n i) (W := ambientCoordVec n j)
      ((ha i _).mdifferentiableAt (by simp)) ((ha j _).mdifferentiableAt (by simp))
      contMDiff_subtype_val.contMDiffAt le_rfl,
    show mlieBracket (𝓡 n) (ambientCoordVec n i) (ambientCoordVec n j) = 0 from funext fun y ↦
      VectorField.mlieBracket_const_model_space (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) y, VectorField.mpullback_zero, Pi.zero_apply]

/-- Coordinate basis of `TangentSpace (𝓡 n) x` on an open subset `U ⊆ ℝ^n`. -/
def coordBasis (x : U) : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (tangentSpaceCastModel (𝓡 n) x).symm.toLinearEquiv

@[simp] theorem coordBasis_apply (x : U) (i : Fin n) :
    coordBasis U x i = coordVec U i x := by rfl

@[simp] theorem coordBasis_repr_coordVec (x : U) (i j : Fin n) :
    (coordBasis U x).repr (coordVec U j x) i = if i = j then 1 else 0 := by
  rw [← coordBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

private theorem coordBasis_sum_repr (x : U) (v : TangentSpace (𝓡 n) x) :
    v = ∑ i : Fin n, (coordBasis U x).repr v i • coordVec U i x := by
  simpa [coordBasis_apply] using ((coordBasis U x).sum_repr v).symm

theorem covTensor0_ext_coordVec {k : ℕ} {x : U} {S T : CovTensor0 (𝓡 n) U k x}
    (h : ∀ f : Fin k → Fin n, evalCovTensor0 S (fun r ↦ coordVec U (f r) x) =
      evalCovTensor0 T (fun r ↦ coordVec U (f r) x)) : S = T := by
  induction k with
  | zero =>
    refine covTensor0_ext fun v ↦ ?_
    rw [Subsingleton.elim v (fun r ↦ coordVec U (Fin.elim0 r) x)]; exact h Fin.elim0
  | succ m ih => cases m with
    | zero =>
      refine covTensor0_ext fun v ↦ ?_
      rw [evalCovTensor0_one, evalCovTensor0_one, coordBasis_sum_repr U x (v 0), map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact congrArg _ (by simpa [evalCovTensor0_one] using h (fun _ ↦ i))
    | succ p =>
      suffices hclm : covTensor0SuccSuccCLM S = covTensor0SuccSuccCLM T from
        congrArg ofCovTensor0SuccSuccCLM hclm
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [coordBasis_sum_repr U x w, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul]; refine congrArg _ (ih fun g ↦ ?_)
      have hs := h (Fin.snoc (α := fun _ ↦ Fin n) g i)
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ] at hs
      simpa [Fin.snoc_last, show Fin.init (fun r : Fin (p + 2) ↦ coordVec U (Fin.snoc
        (α := fun _ ↦ Fin n) g i r) x) = fun r ↦ coordVec U (g r) x from by
        ext r; simp [Fin.init]] using hs

theorem tensorField0_ext_coordVec {k : ℕ} {S T : TensorField0 (𝓡 n) U k}
    (h : ∀ (x : U) (f : Fin k → Fin n), evalCovTensor0 (S x) (fun r ↦ coordVec U (f r) x) =
      evalCovTensor0 (T x) (fun r ↦ coordVec U (f r) x)) : S = T :=
  funext fun x ↦ covTensor0_ext_coordVec U (h x)

/-- Smooth differential `dx^i` on `U`. -/
def coordDiffForm (i : Fin n) : SmoothForm (𝓡 n) U ℝ 1 :=
  scalarDiffForm (fun x : U ↦ EuclideanSpace.proj i x.1)
    ((EuclideanSpace.proj i).contDiff.contMDiff.comp (contMDiff_subtype_val (I := 𝓡 n) (U := U)))

theorem mvfderiv_comp_subtype_val_coordVec {f : U → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {F' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : U} (hf : ∀ y : U, f y = F y.1)
    (hF : HasFDerivAt F F' x.1) (i : Fin n) :
    mvfderiv (𝓡 n) f x (coordVec U i x) = F' (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [show f = F ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin n)) from funext hf,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hF.differentiableAt
      ((contMDiff_subtype_val (n := ∞) (I := 𝓡 n) (U := U)).mdifferentiableAt (by simp)),
    hF.fderiv, TauCeti.Manifold.mvfderiv_subtype_val_apply]; rfl

@[simp] theorem coordDiffForm_apply_coordVec (i j : Fin n) (x : U) :
    (coordDiffForm U i).1 x ![coordVec U j x] = if i = j then 1 else 0 := by
  rw [coordDiffForm, scalarDiffForm_apply, mvfderiv_comp_subtype_val_coordVec U
    (F := fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.proj i z) (F' := EuclideanSpace.proj i)
    (fun _ ↦ rfl) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt j]
  simp [EuclideanSpace.basisFun_apply]

private def coordCovec (i : Fin n) (x : U) : TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (tangentSpaceCastModel (𝓡 n) x).toContinuousLinearMap

private theorem coordCovec_eq_coordDiffForm (i : Fin n) (x : U) :
    coordCovec U i x = SmoothForm.degreeOneEquiv (coordDiffForm U i) x := by
  ext v; rw [coordBasis_sum_repr U x v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec,
    coordDiffForm_apply_coordVec]
  change _ * (tangentSpaceCastModel (𝓡 n) x (coordVec U j x)) i = _
  simp [coordVec_def, EuclideanSpace.basisFun_apply]

private theorem contMDiff_coordCovec_apply (i : Fin n) (s : (x : U) → TangentSpace (𝓡 n) x)
    (hs : CMDiff ∞ (T% s)) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ coordCovec U i x (s x)) :=
  fun x ↦ by simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply, ← coordCovec_eq_coordDiffForm] using
    ((TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace (𝓡 n)) (W := Bundle.Trivial U ℝ)
      (fun y ↦ SmoothForm.degreeOneEquiv (coordDiffForm U i) y)).1
      (SmoothForm.degreeOneEquiv (coordDiffForm U i)).contMDiff s hs x)

/-- Construct a smooth `1`-form on `U` from smooth coordinate component functions. -/
def mkOneFormOfCoords (c : Fin n → U → ℝ) (hc : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c i)) :
    SmoothForm (𝓡 n) U ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ ∑ i : Fin n, c i x • SmoothForm.degreeOneEquiv (coordDiffForm U i) x, by
      refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace (𝓡 n))
        (W := Bundle.Trivial U ℝ) _).2 fun s hs x ↦ ?_
      simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        Pi.mul_apply, coordCovec_eq_coordDiffForm] using
        (contMDiff_finsetSum fun i _ ↦ (hc i).mul (contMDiff_coordCovec_apply U i s hs)) x⟩

@[simp] theorem mkOneFormOfCoords_apply_coordVec (c : Fin n → U → ℝ)
    (hc : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c i)) (x : U) (j : Fin n) :
    (mkOneFormOfCoords U c hc).1 x ![coordVec U j x] = c j x := by
  rw [mkOneFormOfCoords, SmoothForm.degreeOneEquiv_symm_apply_apply]
  change (∑ i : Fin n, c i x • SmoothForm.degreeOneEquiv (coordDiffForm U i) x)
    (coordVec U j x) = c j x
  simp [_root_.sum_apply, _root_.smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]

theorem oneForm_ext_coordVec {α β : SmoothForm (𝓡 n) U ℝ 1}
    (h : ∀ (x : U) (i : Fin n), α.1 x ![coordVec U i x] = β.1 x ![coordVec U i x]) : α = β := by
  ext x v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have ev (γ : SmoothForm (𝓡 n) U ℝ 1) : γ.1 x ![∑ i : Fin n, (coordBasis U x).repr (v 0) i •
      coordVec U i x] = ∑ i : Fin n, (coordBasis U x).repr (v 0) i * γ.1 x ![coordVec U i x] := by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sum]; exact Finset.sum_congr rfl
      fun i _ ↦ by rw [map_smul, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [hv, coordBasis_sum_repr U x (v 0), ev α, ev β]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h x i]

private theorem diagMetric_symm_aux (w : Fin n → U → ℝ) (x : U) (u v : TangentSpace (𝓡 n) x) :
    (∑ i : Fin n, w i x • (coordCovec U i x).smulRight (coordCovec U i x)) u v =
      (∑ i : Fin n, w i x • (coordCovec U i x).smulRight (coordCovec U i x)) v u := by
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul]; ring

/-- Diagonal semi-Riemannian metric `g(e_i, e_j) = δ_{ij} w_i(x)` on `U` for smooth
nowhere-vanishing weights `w_i : U → ℝ`. -/
def diagMetric (w : Fin n → U → ℝ) (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i))
    (hnz : ∀ i x, w i x ≠ 0) : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U) where
  toContMDiffSection :=
    ⟨fun x ↦ ∑ i : Fin n, w i x • (coordCovec U i x).smulRight (coordCovec U i x), by
      refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace (𝓡 n))
        (W := fun y : U ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ) _).2 fun s₁ hs₁ ↦
        (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace (𝓡 n))
          (W := Bundle.Trivial U ℝ) _).2 fun s₂ hs₂ x ↦ ?_
      simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, _root_.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, Pi.mul_apply] using
        (contMDiff_finsetSum fun i _ ↦ (hw i).mul ((contMDiff_coordCovec_apply U i s₁ hs₁).mul
          (contMDiff_coordCovec_apply U i s₂ hs₂))) x⟩
  symm x := ⟨fun u v ↦ diagMetric_symm_aux U w x u v⟩
  nondegenerate x := by
    have hsep (u : TangentSpace (𝓡 n) x) (hu : ∀ v, (∑ i : Fin n, w i x •
        (coordCovec U i x).smulRight (coordCovec U i x)) u v = 0) : u = 0 := by
      apply (tangentSpaceCastModel (𝓡 n) x).injective; rw [map_zero]; ext j
      have hj := hu (coordVec U j x)
      simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul] at hj
      have hterm (i : Fin n) : w i x * (coordCovec U i x u * coordCovec U i x (coordVec U j x)) =
          if i = j then w j x * (tangentSpaceCastModel (𝓡 n) x u) j else 0 := by
        change w i x * ((tangentSpaceCastModel (𝓡 n) x u) i *
          (tangentSpaceCastModel (𝓡 n) x (coordVec U j x)) i) = _
        simp only [coordVec_def, ContinuousLinearEquiv.apply_symm_apply,
          EuclideanSpace.basisFun_apply]; split_ifs with hij <;> simp [hij]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      exact (mul_eq_zero.mp hj).resolve_left (hnz j x)
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (diagMetric_symm_aux U w x v u).trans
      ((ContinuousLinearMap.toBilinForm_apply _ u v).symm.trans (hv u))⟩

theorem diagMetric_apply (w : Fin n → U → ℝ) (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i))
    (hnz : ∀ i x, w i x ≠ 0) (x : U) (u v : TangentSpace (𝓡 n) x) :
    diagMetric U w hw hnz x u v = ∑ i : Fin n, w i x *
      ((tangentSpaceCastModel (𝓡 n) x u) i * (tangentSpaceCastModel (𝓡 n) x v) i) := by
  change (∑ i : Fin n, w i x • (coordCovec U i x).smulRight (coordCovec U i x)) u v = _
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]; rfl

@[simp] theorem diagMetric_apply_coordVec (w : Fin n → U → ℝ)
    (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) (hnz : ∀ i x, w i x ≠ 0) (x : U) (i j : Fin n) :
    diagMetric U w hw hnz x (coordVec U i x) (coordVec U j x) = if i = j then w i x else 0 := by
  rw [diagMetric_apply]
  have hterm (k : Fin n) : w k x * ((tangentSpaceCastModel (𝓡 n) x (coordVec U i x)) k *
      (tangentSpaceCastModel (𝓡 n) x (coordVec U j x)) k) =
      if k = i then (if i = j then w i x else 0) else 0 := by
    simp only [coordVec_def, ContinuousLinearEquiv.apply_symm_apply,
      EuclideanSpace.basisFun_apply]; split_ifs <;> simp_all
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Christoffel symbol `Γ^m_{ij}` of the diagonal metric `diagMetric U w hw hnz`. -/
def diagChristoffel (w : Fin n → U → ℝ) (x : U) (i j m : Fin n) : ℝ :=
  ((if j = m then mvfderiv (𝓡 n) (w j) x (coordVec U i x) else 0) +
    (if i = m then mvfderiv (𝓡 n) (w i) x (coordVec U j x) else 0) -
    (if i = j then mvfderiv (𝓡 n) (w i) x (coordVec U m x) else 0)) / (2 * w m x)

theorem diagChristoffel_def (w : Fin n → U → ℝ) (x : U) (i j m : Fin n) :
    diagChristoffel U w x i j m =
      ((if j = m then mvfderiv (𝓡 n) (w j) x (coordVec U i x) else 0) +
        (if i = m then mvfderiv (𝓡 n) (w i) x (coordVec U j x) else 0) -
        (if i = j then mvfderiv (𝓡 n) (w i) x (coordVec U m x) else 0)) / (2 * w m x) := by
  rfl

theorem leviCivitaConnection_diagMetric_coordVec (w : Fin n → U → ℝ)
    (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) (hnz : ∀ i x, w i x ≠ 0) (x : U) (i j : Fin n) :
    (diagMetric U w hw hnz).leviCivitaConnection (coordVec U j) x (coordVec U i x) =
      ∑ m : Fin n, diagChristoffel U w x i j m • coordVec U m x := by
  let g := diagMetric U w hw hnz; refine metric_ext_left g fun v ↦ ?_
  rw [coordBasis_sum_repr U x v, map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; congr 1
  have hkos := g.two_apply_leviCivitaConnection_eq_koszul (mdifferentiableAt_coordVec U i x)
    (mdifferentiableAt_coordVec U j x) (mdifferentiableAt_coordVec U m x)
  rw [g.koszul_apply, mlieBracket_coordVec, mlieBracket_coordVec, mlieBracket_coordVec] at hkos
  simp only [Pi.zero_apply, map_zero, _root_.zero_apply] at hkos
  have hd (a b c : Fin n) : mvfderiv (𝓡 n) (fun y ↦ g y (coordVec U a y) (coordVec U b y)) x
      (coordVec U c x) = if a = b then mvfderiv (𝓡 n) (w a) x (coordVec U c x) else 0 := by
    by_cases hab : a = b
    · subst hab; rw [show (fun y ↦ g y (coordVec U a y) (coordVec U a y)) = w a from
        funext fun y ↦ by dsimp only [g]; simp]; simp only [↓reduceIte]
    · rw [show (fun y ↦ g y (coordVec U a y) (coordVec U b y)) = fun _ ↦ 0 from
        funext fun y ↦ by dsimp only [g]; simp [hab], mvfderiv_const]; simp [hab]
  have hrhs : g x (∑ k : Fin n, diagChristoffel U w x i j k • coordVec U k x) (coordVec U m x) =
      diagChristoffel U w x i j m * w m x := by
    rw [map_sum]; dsimp only [g]; simp only [_root_.sum_apply, map_smul, _root_.smul_apply,
      smul_eq_mul, mul_ite, mul_zero, diagMetric_apply_coordVec, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hd j m i, hd m i j, hd i j m, show (if m = i then mvfderiv (𝓡 n) (w m) x (coordVec U j x)
    else 0) = if i = m then mvfderiv (𝓡 n) (w i) x (coordVec U j x) else 0 from by
      by_cases him : i = m; · subst him; rfl
      · simp only [him, Ne.symm him, ↓reduceIte]] at hkos
  change g x ((g.leviCivitaConnection (coordVec U j) x) (coordVec U i x)) (coordVec U m x) = _
  rw [hrhs, diagChristoffel, show (if j = m then mvfderiv (𝓡 n) (w j) x (coordVec U i x) else 0) +
    (if i = m then mvfderiv (𝓡 n) (w i) x (coordVec U j x) else 0) -
    (if i = j then mvfderiv (𝓡 n) (w i) x (coordVec U m x) else 0) = 2 * g x
    ((g.leviCivitaConnection (coordVec U j) x) (coordVec U i x)) (coordVec U m x) from by
      linarith]; field_simp [hnz m x]

private lemma leviCivita_sum_smul_coordVec
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) (Γ : U → Fin n → Fin n → Fin n → ℝ)
    (hΓ_eq : ∀ (x : U) (i j : Fin n), g.leviCivitaConnection (coordVec U j) x (coordVec U i x) =
      ∑ m : Fin n, Γ x i j m • coordVec U m x) (c : Fin n → U → ℝ)
    (hc : ∀ m, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c m)) (x : U) (a : Fin n) :
    g.leviCivitaConnection (∑ m : Fin n, c m • coordVec U m) x (coordVec U a x) =
      ∑ k : Fin n, (mvfderiv (𝓡 n) (c k) x (coordVec U a x) +
        ∑ m : Fin n, c m x * Γ x a m k) • coordVec U k x := by
  rw [TauCeti.Manifold.covariantDerivative_sum g.leviCivitaConnection.isCovariantDerivativeOnUniv
    (Set.mem_univ x) fun m _ ↦ ((hc m x).mdifferentiableAt (by simp)).smul_section
    (mdifferentiableAt_coordVec U m x), _root_.sum_apply]
  have step (m : Fin n) : g.leviCivitaConnection (c m • coordVec U m) x (coordVec U a x) =
      mvfderiv (𝓡 n) (c m) x (coordVec U a x) • coordVec U m x +
        ∑ k : Fin n, (c m x * Γ x a m k) • coordVec U k x := by
    rw [CovariantDerivative.covariantDerivative_smul_section_apply _
      ((hc m x).mdifferentiableAt (by simp)) (mdifferentiableAt_coordVec U m x),
      hΓ_eq x a m, Finset.smul_sum]; simp_rw [smul_smul]; rw [add_comm]
  simp_rw [step]; rw [Finset.sum_add_distrib, Finset.sum_comm]; simp_rw [← Finset.sum_smul]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul]

theorem curvatureTensor_coord_of_christoffel (w : Fin n → U → ℝ)
    (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) (hnz : ∀ i x, w i x ≠ 0)
    (Γ : U → Fin n → Fin n → Fin n → ℝ)
    (hΓ_smooth : ∀ i j m, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Γ y i j m))
    (hΓ_eq : ∀ (x : U) (i j : Fin n), (diagMetric U w hw hnz).leviCivitaConnection
      (coordVec U j) x (coordVec U i x) = ∑ m : Fin n, Γ x i j m • coordVec U m x)
    (x : U) (a b c : Fin n) : (diagMetric U w hw hnz).leviCivitaConnection.curvatureTensor x
        (coordVec U a x) (coordVec U b x) (coordVec U c x) =
      ∑ k : Fin n, (mvfderiv (𝓡 n) (fun y ↦ Γ y b c k) x (coordVec U a x) -
          mvfderiv (𝓡 n) (fun y ↦ Γ y a c k) x (coordVec U b x) +
          ∑ m : Fin n, (Γ x b c m * Γ x a m k - Γ x a c m * Γ x b m k)) • coordVec U k x := by
  let g := diagMetric U w hw hnz
  rw [g.leviCivitaConnection.curvatureTensor_apply x (contMDiff_coordVec U a)
    (contMDiff_coordVec U b) (contMDiff_coordVec U c),
    CovariantDerivative.curvatureOperator_apply, mlieBracket_coordVec, Pi.zero_apply, map_zero,
    sub_zero]
  have hfun (p : Fin n) : (fun y ↦ g.leviCivitaConnection (coordVec U c) y (coordVec U p y)) =
      ∑ m : Fin n, (fun y ↦ Γ y p c m) • coordVec U m :=
    funext fun y ↦ by simp only [Finset.sum_apply, Pi.smul_apply']; exact hΓ_eq y p c
  rw [hfun b, hfun a, leviCivita_sum_smul_coordVec U g Γ hΓ_eq _ (fun m ↦ hΓ_smooth b c m) x a,
    leviCivita_sum_smul_coordVec U g Γ hΓ_eq _ (fun m ↦ hΓ_smooth a c m) x b,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul, add_sub_add_comm, ← Finset.sum_sub_distrib]

theorem evalCovTensor0_riemannField_diag_of_christoffel (w : Fin n → U → ℝ)
    (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) (hnz : ∀ i x, w i x ≠ 0)
    (Γ : U → Fin n → Fin n → Fin n → ℝ)
    (hΓ_smooth : ∀ i j m, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Γ y i j m))
    (hΓ_eq : ∀ (x : U) (i j : Fin n), (diagMetric U w hw hnz).leviCivitaConnection
      (coordVec U j) x (coordVec U i x) = ∑ m : Fin n, Γ x i j m • coordVec U m x)
    (x : U) (a b c d : Fin n) : evalCovTensor0 (riemannField (diagMetric U w hw hnz) x)
        ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x] =
      w d x * (mvfderiv (𝓡 n) (fun y ↦ Γ y b c d) x (coordVec U a x) -
          mvfderiv (𝓡 n) (fun y ↦ Γ y a c d) x (coordVec U b x) +
          ∑ m : Fin n, (Γ x b c m * Γ x a m d - Γ x a c m * Γ x b m d)) := by
  rw [evalCovTensor0_riemannField]
  change (diagMetric U w hw hnz x) ((diagMetric U w hw hnz).leviCivitaConnection.curvatureTensor x
    (coordVec U a x) (coordVec U b x) (coordVec U c x)) (coordVec U d x) = _
  rw [curvatureTensor_coord_of_christoffel U w hw hnz Γ hΓ_smooth hΓ_eq x a b c, map_sum]
  simp only [_root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    diagMetric_apply_coordVec, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

theorem evalCovTensor0_ricciField_diag (w : Fin n → U → ℝ)
    (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) (hnz : ∀ i x, w i x ≠ 0) (x : U) (a b : Fin n) :
    evalCovTensor0 (ricciField (diagMetric U w hw hnz) x) ![coordVec U a x, coordVec U b x] =
      ∑ i : Fin n, (w i x)⁻¹ * evalCovTensor0 (riemannField (diagMetric U w hw hnz) x)
        ![coordVec U i x, coordVec U a x, coordVec U b x, coordVec U i x] := by
  let g := diagMetric U w hw hnz; rw [evalCovTensor0_ricciField]
  change g.leviCivitaConnection.ricciTensor x (coordVec U a x) (coordVec U b x) = _
  rw [g.leviCivitaConnection.ricciTensor_eq_sum x (coordBasis U x) (coordVec U a x)
    (coordVec U b x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [evalCovTensor0_riemannField]
  set z := g.leviCivitaConnection.curvatureTensor x (coordVec U i x) (coordVec U a x)
    (coordVec U b x)
  have hgz : g x z (coordVec U i x) = (coordBasis U x).repr z i * w i x := by
    conv_lhs => rw [coordBasis_sum_repr U x z, map_sum]; dsimp only [g]
    simp only [_root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, mul_ite, mul_zero,
      diagMetric_apply_coordVec, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (coordBasis U x).repr z i = (w i x)⁻¹ * g x z (coordVec U i x)
  rw [hgz]; field_simp [hnz i x]

theorem scalarCurv_diag (w : Fin n → U → ℝ) (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i))
    (hnz : ∀ i x, w i x ≠ 0) (x : U) : scalarCurv (diagMetric U w hw hnz) x =
      ∑ i : Fin n, (w i x)⁻¹ * evalCovTensor0 (ricciField (diagMetric U w hw hnz) x)
        ![coordVec U i x, coordVec U i x] := by
  let g := diagMetric U w hw hnz; rw [scalarCurv_apply, g.scalarCurvature_def]
  have hd (i j : Fin n) : (g x).toBilinForm (coordBasis U x i) ((w j x)⁻¹ • coordVec U j x) =
      if i = j then 1 else 0 := by
    change g x (coordVec U i x) ((w j x)⁻¹ • coordVec U j x) = _
    rw [map_smul, smul_eq_mul, diagMetric_apply_coordVec]
    split_ifs with hij <;> [subst hij; simp]; exact inv_mul_cancel₀ (hnz i x)
  rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x)
    (g.leviCivitaConnection.ricciTensor x) (coordBasis U x)
    (fun i ↦ (w i x)⁻¹ • coordVec U i x) hd]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [evalCovTensor0_ricciField]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      coordBasis_apply, map_smul, smul_eq_mul]; rfl

theorem isSmooth_riemannField (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) :
    IsSmoothTensorField0 (riemannField g) := by
  rw [isSmoothTensorField0_iff_eval]; intro V hV; simp only [evalCovTensor0_riemannField]
  have hcurv : CMDiff ∞ (T% (fun x ↦ g.leviCivitaConnection.curvatureTensor x
      (V 0 x) (V 1 x) (V 2 x))) :=
    (g.leviCivitaConnection.contMDiff_curvatureOperator (hV 0) (hV 1) (hV 2)).congr fun x ↦
      congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x)
        (g.leviCivitaConnection.curvatureTensor_apply x (hV 0) (hV 1) (hV 2))
  exact fun x ↦ by simpa only [Bundle.contMDiffAt_section_iff,
    Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply] using ((g.contMDiff x).clm_bundle_apply₂ (hcurv x) (hV 3 x))

theorem isSmooth_ricciField (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) :
    IsSmoothTensorField0 (ricciField g) := by
  rw [isSmoothTensorField0_iff_eval]; intro V hV x; simpa only [evalCovTensor0_ricciField] using
    g.leviCivitaConnection.contMDiffAt_ricciTensor_apply ((hV 0 x).of_le le_rfl)
      ((hV 1 x).of_le le_rfl)

theorem covDeriv_coordVec_of_christoffel
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) (Γ : U → Fin n → Fin n → Fin n → ℝ)
    (hΓ_eq : ∀ (x : U) (i j : Fin n), g.leviCivitaConnection (coordVec U j) x (coordVec U i x) =
      ∑ m : Fin n, Γ x i j m • coordVec U m x) {k : ℕ} {T : TensorField0 (𝓡 n) U k}
    (hT : IsSmoothTensorField0 T) (x : U) (f : Fin k → Fin n) (c : Fin n) :
    evalCovTensor0 (covDerivField g T x) (Fin.snoc (α := fun _ ↦ TangentSpace (𝓡 n) x)
        (fun r ↦ coordVec U (f r) x) (coordVec U c x)) =
      mvfderiv (𝓡 n) (fun y ↦ evalCovTensor0 (T y) (fun r ↦ coordVec U (f r) y)) x
          (coordVec U c x) - ∑ r : Fin k, ∑ m : Fin n, Γ x c (f r) m *
          evalCovTensor0 (T x) (fun j ↦ coordVec U (Function.update f r m j) x) := by
  rw [evalCovTensor0_covDerivField, Fin.snoc_last, show Fin.init (Fin.snoc
      (α := fun _ ↦ TangentSpace (𝓡 n) x) (fun r ↦ coordVec U (f r) x) (coordVec U c x)) =
      fun r ↦ coordVec U (f r) x from by ext r; simp [Fin.init],
    evalCovTensor0_covTensor0_apply g hT (fun i ↦ contMDiff_coordVec U (f i)) x (coordVec U c x)]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hΓ_eq x c (f r)]
  let M := covTensor0ToMultilinear (T x); rw [← covTensor0ToMultilinear_apply (T x)]
  change M (Function.update (fun j ↦ coordVec U (f j) x) r
    (∑ m : Fin n, Γ x c (f r) m • coordVec U m x)) = _
  rw [M.map_update_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [M.map_update_smul, smul_eq_mul, covTensor0ToMultilinear_apply]
  congr 2; ext j; by_cases hj : j = r <;> simp [Function.update, hj]

theorem evalCovTensor0_covDerivField_coordVec_of_christoffel
    (w : Fin n → U → ℝ) (hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) (hnz : ∀ i x, w i x ≠ 0)
    (Γ : U → Fin n → Fin n → Fin n → ℝ) (hΓ_eq : ∀ (x : U) (i j : Fin n),
      (diagMetric U w hw hnz).leviCivitaConnection (coordVec U j) x (coordVec U i x) =
        ∑ m : Fin n, Γ x i j m • coordVec U m x) {k : ℕ} {T : TensorField0 (𝓡 n) U k}
    (hT : IsSmoothTensorField0 T) (x : U) (f : Fin k → Fin n) (c : Fin n) :
    evalCovTensor0 (covDerivField (diagMetric U w hw hnz) T x)
        (Fin.snoc (α := fun _ ↦ TangentSpace (𝓡 n) x) (fun r ↦ coordVec U (f r) x)
          (coordVec U c x)) = mvfderiv (𝓡 n) (fun y ↦ evalCovTensor0 (T y)
        (fun r ↦ coordVec U (f r) y)) x (coordVec U c x) - ∑ r : Fin k, ∑ m : Fin n,
        Γ x c (f r) m * evalCovTensor0 (T x) (fun j ↦ coordVec U (Function.update f r m j) x) :=
  covDeriv_coordVec_of_christoffel U (diagMetric U w hw hnz) Γ hΓ_eq hT x f c

theorem evalCovTensor0_kulkarniNomizuTensor0_diag {A B : TensorField0 (𝓡 n) U 2} (x : U)
    (α β : Fin n → ℝ) (hA : ∀ i j, evalCovTensor0 (A x) ![coordVec U i x, coordVec U j x] =
      if i = j then α i else 0) (hB : ∀ i j, evalCovTensor0 (B x)
      ![coordVec U i x, coordVec U j x] = if i = j then β i else 0) (a b c d : Fin n) :
    evalCovTensor0 (kulkarniNomizuTensor0 A B x)
        ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x] =
      (if a = d ∧ b = c then α a * β b + α b * β a else 0) -
        (if a = c ∧ b = d then α a * β b + α b * β a else 0) := by
  have hmul (p q r s : Fin n) (u v : ℝ) : (if p = q then u else 0) * (if r = s then v else 0) =
      if p = q ∧ r = s then u * v else 0 := by
    by_cases hpq : p = q <;> by_cases hrs : r = s <;> simp [hpq, hrs]
  rw [evalCovTensor0_kulkarniNomizuTensor0]
  change evalCovTensor0 (A x) ![coordVec U a x, coordVec U d x] * evalCovTensor0 (B x)
    ![coordVec U b x, coordVec U c x] + evalCovTensor0 (A x) ![coordVec U b x, coordVec U c x] *
    evalCovTensor0 (B x) ![coordVec U a x, coordVec U d x] - evalCovTensor0 (A x)
    ![coordVec U a x, coordVec U c x] * evalCovTensor0 (B x) ![coordVec U b x, coordVec U d x] -
    evalCovTensor0 (A x) ![coordVec U b x, coordVec U d x] * evalCovTensor0 (B x)
    ![coordVec U a x, coordVec U c x] = _
  rw [hA a d, hB b c, hA b c, hB a d, hA a c, hB b d, hA b d, hB a c]
  simp only [hmul, and_comm (a := b = c), and_comm (a := b = d)]; split_ifs <;> ring

theorem coord_riemann_swap01 (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U))
    (x : U) (u₀ u₁ u₂ u₃ : TangentSpace (𝓡 n) x) : evalCovTensor0 (riemannField g x)
      ![u₁, u₀, u₂, u₃] = -evalCovTensor0 (riemannField g x) ![u₀, u₁, u₂, u₃] := by
  rw [evalCovTensor0_riemannField, evalCovTensor0_riemannField]
  change g x (g.leviCivitaConnection.curvatureTensor x u₁ u₀ u₂) u₃ =
    -g x (g.leviCivitaConnection.curvatureTensor x u₀ u₁ u₂) u₃
  rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply, map_neg]; rfl

theorem coord_riemann_swap23 (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U))
    (x : U) (u₀ u₁ u₂ u₃ : TangentSpace (𝓡 n) x) : evalCovTensor0 (riemannField g x)
      ![u₀, u₁, u₃, u₂] = -evalCovTensor0 (riemannField g x) ![u₀, u₁, u₂, u₃] := by
  rw [evalCovTensor0_riemannField, evalCovTensor0_riemannField]
  change g x (g.leviCivitaConnection.curvatureTensor x u₀ u₁ u₃) u₂ =
    -g x (g.leviCivitaConnection.curvatureTensor x u₀ u₁ u₂) u₃
  rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg]
  congr 1; exact (g.symm x).eq u₃ _

end CoordFramework

end

end Papers.arxiv_1504_02535
