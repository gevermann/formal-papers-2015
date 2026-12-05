module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HamiltonianRiccati
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Curves in Grassmannians, Their Rank, Fanning Curves, and Canonical Linear Flags

Formalizes Section 2.2 of `arXiv:1510.02762v1` (lines 247–363): adapted projection curves,
tangent map `ℓ'(t) : ℓ(t) →ₗ[ℝ] V / ℓ(t)`, projection independence, curve rank (Definition 2.1),
moving frames, orthogonal projection `A * (Aᵀ * A)⁻¹ * Aᵀ`, Proposition 2.2, half- and
divisible-Grassmannian fanning curves, the invariant nilpotent endomorphism `fanningNilpotent`,
the canonical linear flag, right-multiplication gauge invariance, and the `(1, t)` witness in
`Gr(1, 2)`.
-/

public section

namespace Papers.arxiv_1510_02762

open Set
open scoped Matrix Matrix.Norms.Operator Topology

section GrassmannCurveRank
variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- A curve `ρ : ℝ → V →L[ℝ] V` is an **adapted projection curve** for `ℓ` on `I`. -/
def IsAdaptedProjCurve (ℓ : ℝ → Grassmannian ℝ k V) (ρ : ℝ → V →L[ℝ] V) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, IsIdempotentElem (ρ t) ∧ LinearMap.range (ρ t : V →ₗ[ℝ] V) = (ℓ t).submodule
theorem isAdaptedProjCurve_def (ℓ : ℝ → Grassmannian ℝ k V) (ρ : ℝ → V →L[ℝ] V) (I : Set ℝ) :
    IsAdaptedProjCurve ℓ ρ I ↔ ∀ t ∈ I, IsIdempotentElem (ρ t) ∧
      LinearMap.range (ρ t : V →ₗ[ℝ] V) = (ℓ t).submodule := Iff.rfl
@[simp, grind =] theorem isAdaptedProjCurve_iff (ℓ : ℝ → Grassmannian ℝ k V)
    (ρ : ℝ → V →L[ℝ] V) (I : Set ℝ) : IsAdaptedProjCurve ℓ ρ I ↔ ∀ t ∈ I,
      IsIdempotentElem (ρ t) ∧ LinearMap.range (ρ t : V →ₗ[ℝ] V) = (ℓ t).submodule := Iff.rfl
theorem IsAdaptedProjCurve.isIdempotentElem {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {I : Set ℝ} (hρ : IsAdaptedProjCurve ℓ ρ I) {t : ℝ} (ht : t ∈ I) :
    IsIdempotentElem (ρ t) := (hρ t ht).1
theorem IsAdaptedProjCurve.range_eq {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {I : Set ℝ} (hρ : IsAdaptedProjCurve ℓ ρ I) {t : ℝ} (ht : t ∈ I) :
    LinearMap.range (ρ t : V →ₗ[ℝ] V) = (ℓ t).submodule := (hρ t ht).2
theorem IsAdaptedProjCurve.apply_eq_self {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {I : Set ℝ} (hρ : IsAdaptedProjCurve ℓ ρ I) {t : ℝ} (ht : t ∈ I) {v : V}
    (hv : v ∈ (ℓ t).submodule) : ρ t v = v := by
  rcases (hρ.range_eq ht).symm ▸ hv with ⟨w, rfl⟩
  exact congrArg (fun f : V →L[ℝ] V ↦ f w) (hρ.isIdempotentElem ht).eq
/-- `ℓ` is differentiable within `I` at `t` if it admits an adapted projection curve `ρ`. -/
def IsDifferentiableGrassmannCurve (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) : Prop :=
  ∃ ρ : ℝ → V →L[ℝ] V, IsAdaptedProjCurve ℓ ρ I ∧ DifferentiableWithinAt ℝ ρ I t
theorem isDifferentiableGrassmannCurve_def (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) :
    IsDifferentiableGrassmannCurve ℓ I t ↔
      ∃ ρ : ℝ → V →L[ℝ] V, IsAdaptedProjCurve ℓ ρ I ∧ DifferentiableWithinAt ℝ ρ I t := Iff.rfl
@[simp, grind =] theorem isDifferentiableGrassmannCurve_iff (ℓ : ℝ → Grassmannian ℝ k V)
    (I : Set ℝ) (t : ℝ) : IsDifferentiableGrassmannCurve ℓ I t ↔
      ∃ ρ : ℝ → V →L[ℝ] V, IsAdaptedProjCurve ℓ ρ I ∧ DifferentiableWithinAt ℝ ρ I t := Iff.rfl
/-- The linear map `U → V / U` induced by an endomorphism `ρ' : V →L[ℝ] V`. -/
noncomputable def tangentMapOfProj (ρ' : V →L[ℝ] V) (U : Grassmannian ℝ k V) :
    U.submodule →ₗ[ℝ] U.quotientFiber :=
  U.submodule.mkQ.comp ((ρ' : V →ₗ[ℝ] V).comp U.submodule.subtype)
@[simp] theorem tangentMapOfProj_apply (ρ' : V →L[ℝ] V) (U : Grassmannian ℝ k V)
    (v : U.submodule) : tangentMapOfProj ρ' U v = Submodule.Quotient.mk (ρ' v.1) := by rfl
/-- Differentiating `ρ(s) ∘ ρ(s) = ρ(s)` gives `ρ' ∘ ρ(t) + ρ(t) ∘ ρ' = ρ'`. -/
theorem projDeriv_comp_add_comp_eq {ρ : ℝ → V →L[ℝ] V} {ρ' : V →L[ℝ] V} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t) (hρ : ∀ s ∈ I, IsIdempotentElem (ρ s))
    (hd : HasDerivWithinAt ρ ρ' I t) : ρ'.comp (ρ t) + (ρ t).comp ρ' = ρ' :=
  hU.eq_deriv I ((hd.clm_comp hd).congr (fun s hs ↦ (hρ s hs).eq.symm) (hρ t ht).eq.symm) hd
/-- Item (1a): `ρ'(t)` maps `range (ρ t)` into `ker (ρ t)`. -/
theorem projDeriv_mem_ker_of_mem_range {ρ : ℝ → V →L[ℝ] V} {ρ' : V →L[ℝ] V} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t) (hρ : ∀ s ∈ I, IsIdempotentElem (ρ s))
    (hd : HasDerivWithinAt ρ ρ' I t) {v : V} (hv : v ∈ LinearMap.range (ρ t : V →ₗ[ℝ] V)) :
    ρ' v ∈ LinearMap.ker (ρ t : V →ₗ[ℝ] V) := by
  rcases hv with ⟨w, rfl⟩
  have hfix : ρ t (ρ t w) = ρ t w := congrArg (fun f : V →L[ℝ] V ↦ f w) (hρ t ht).eq
  have heval := congrArg (fun f : V →L[ℝ] V ↦ f (ρ t w)) (projDeriv_comp_add_comp_eq ht hU hρ hd)
  change ρ' (ρ t (ρ t w)) + ρ t (ρ' (ρ t w)) = ρ' (ρ t w) at heval; rw [hfix] at heval
  exact LinearMap.mem_ker.mpr (add_left_cancel (heval.trans (add_zero _).symm))
/-- Item (1b): `ρ'(t)` maps `ker (ρ t)` into `range (ρ t)`. -/
theorem projDeriv_mem_range_of_mem_ker {ρ : ℝ → V →L[ℝ] V} {ρ' : V →L[ℝ] V} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t) (hρ : ∀ s ∈ I, IsIdempotentElem (ρ s))
    (hd : HasDerivWithinAt ρ ρ' I t) {v : V} (hv : v ∈ LinearMap.ker (ρ t : V →ₗ[ℝ] V)) :
    ρ' v ∈ LinearMap.range (ρ t : V →ₗ[ℝ] V) := by
  have hv0 : ρ t v = 0 := LinearMap.mem_ker.mp hv
  have heval := congrArg (fun f : V →L[ℝ] V ↦ f v) (projDeriv_comp_add_comp_eq ht hU hρ hd)
  change ρ' (ρ t v) + ρ t (ρ' v) = ρ' v at heval; rw [hv0, map_zero, zero_add] at heval
  exact ⟨ρ' v, heval⟩
/-- Complementarity `(ℓ t).submodule ⊕ ker (ρ t) = V` for an adapted projection. -/
theorem projKer_isCompl_submodule {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {I : Set ℝ} {t : ℝ} (hρ : IsAdaptedProjCurve ℓ ρ I) (ht : t ∈ I) :
    IsCompl (ℓ t).submodule (LinearMap.ker (ρ t : V →ₗ[ℝ] V)) := by
  rw [← hρ.range_eq ht]
  exact (LinearMap.IsIdempotentElem.isProj_range _ (LinearMap.ext fun x ↦
    congrArg (fun f : V →L[ℝ] V ↦ f x) (hρ.isIdempotentElem ht).eq)).isCompl
/-- Item (2): canonical linear equivalence `ker (ρ t) ≃ₗ[ℝ] (ℓ t).quotientFiber`. -/
noncomputable def projKerEquivQuotient {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {I : Set ℝ} {t : ℝ} (hρ : IsAdaptedProjCurve ℓ ρ I) (ht : t ∈ I) :
    LinearMap.ker (ρ t : V →ₗ[ℝ] V) ≃ₗ[ℝ] (ℓ t).quotientFiber where
  toFun x := Submodule.Quotient.mk x.1
  invFun := (ℓ t).submodule.liftQ ((LinearMap.id - (ρ t : V →ₗ[ℝ] V)).codRestrict _ fun v ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun f : V →L[ℝ] V ↦ f v) (hρ.isIdempotentElem ht).eq).symm)
    fun v hv ↦ by ext; simp [sub_eq_zero.mpr (hρ.apply_eq_self ht hv).symm]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext; simp [LinearMap.mem_ker.mp x.2]
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with | H v =>
      change Submodule.Quotient.mk (v - ρ t v) = Submodule.Quotient.mk v; rw [Submodule.Quotient.eq]
      simpa using (ℓ t).submodule.neg_mem ((hρ.range_eq ht).le (LinearMap.mem_range_self _ v))
@[simp] theorem projKerEquivQuotient_apply {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {I : Set ℝ} {t : ℝ} (hρ : IsAdaptedProjCurve ℓ ρ I) (ht : t ∈ I)
    (x : LinearMap.ker (ρ t : V →ₗ[ℝ] V)) :
    projKerEquivQuotient hρ ht x = Submodule.Quotient.mk x.1 := by rfl
@[simp] theorem projKerEquivQuotient_symm_apply {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {I : Set ℝ} {t : ℝ} (hρ : IsAdaptedProjCurve ℓ ρ I) (ht : t ∈ I) (v : V) :
    ((projKerEquivQuotient hρ ht).symm (Submodule.Quotient.mk v) : V) = v - ρ t v := by rfl
/-- Any two adapted projection curves induce the same tangent map `(ℓ t).submodule → V / ℓ(t)`. -/
theorem tangentMapOfProj_eq_of_isAdaptedProjCurve {ℓ : ℝ → Grassmannian ℝ k V}
    {ρ₁ ρ₂ : ℝ → V →L[ℝ] V} {ρ₁' ρ₂' : V →L[ℝ] V} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hU : UniqueDiffWithinAt ℝ I t) (hρ₁ : IsAdaptedProjCurve ℓ ρ₁ I)
    (hρ₂ : IsAdaptedProjCurve ℓ ρ₂ I) (hd₁ : HasDerivWithinAt ρ₁ ρ₁' I t)
    (hd₂ : HasDerivWithinAt ρ₂ ρ₂' I t) :
    tangentMapOfProj ρ₁' (ℓ t) = tangentMapOfProj ρ₂' (ℓ t) := by
  have heq : ∀ s ∈ I, ρ₁ s = (ρ₂ s).comp (ρ₁ s) := fun s hs ↦ by
    ext x; exact (hρ₂.apply_eq_self hs ((hρ₁.range_eq hs) ▸ LinearMap.mem_range_self _ x)).symm
  have hderiv := hU.eq_deriv I ((hd₂.clm_comp hd₁).congr heq (heq t ht)) hd₁
  ext v; simp only [tangentMapOfProj_apply, Submodule.Quotient.eq]
  have heval := congrArg (fun f : V →L[ℝ] V ↦ f v.1) hderiv
  change ρ₂' (ρ₁ t v.1) + ρ₂ t (ρ₁' v.1) = ρ₁' v.1 at heval; rw [hρ₁.apply_eq_self ht v.2] at heval
  have hmem : ρ₂ t (ρ₁' v.1) ∈ (ℓ t).submodule :=
    (hρ₂.range_eq ht).le (LinearMap.mem_range_self (ρ₂ t : V →ₗ[ℝ] V) (ρ₁' v.1))
  rwa [sub_eq_of_eq_add' heval.symm]
/-- The canonical derivative `ℓ'(t) : (ℓ t).submodule →ₗ[ℝ] (ℓ t).quotientFiber`. -/
noncomputable def grassmannCurveDeriv (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) :
    (ℓ t).submodule →ₗ[ℝ] (ℓ t).quotientFiber := by
  classical
  exact if h : IsDifferentiableGrassmannCurve ℓ I t then
    tangentMapOfProj (derivWithin h.choose I t) (ℓ t) else 0
/-- Any adapted projection curve computes `grassmannCurveDeriv ℓ I t`. -/
theorem grassmannCurveDeriv_eq_of_proj {ℓ : ℝ → Grassmannian ℝ k V} {ρ : ℝ → V →L[ℝ] V}
    {ρ' : V →L[ℝ] V} {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t)
    (hρ : IsAdaptedProjCurve ℓ ρ I) (hd : HasDerivWithinAt ρ ρ' I t) :
    grassmannCurveDeriv ℓ I t = tangentMapOfProj ρ' (ℓ t) := by
  classical
  have hdiff : IsDifferentiableGrassmannCurve ℓ I t := ⟨ρ, hρ, hd.differentiableWithinAt⟩
  simp only [grassmannCurveDeriv, hdiff, ↓reduceDIte]
  exact tangentMapOfProj_eq_of_isAdaptedProjCurve ht hU hdiff.choose_spec.1 hρ
    hdiff.choose_spec.2.hasDerivWithinAt hd
theorem grassmannCurveDeriv_of_not_differentiable {ℓ : ℝ → Grassmannian ℝ k V} {I : Set ℝ}
    {t : ℝ} (h : ¬ IsDifferentiableGrassmannCurve ℓ I t) : grassmannCurveDeriv ℓ I t = 0 := by
  classical
  simp only [grassmannCurveDeriv, h, ↓reduceDIte]
/-- The **rank** of a Grassmannian curve `ℓ` at `t ∈ I`: `finrank` of `range ℓ'(t)`. -/
noncomputable def grassmannCurveRank (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (grassmannCurveDeriv ℓ I t))
theorem grassmannCurveRank_def (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) :
    grassmannCurveRank ℓ I t =
      Module.finrank ℝ (LinearMap.range (grassmannCurveDeriv ℓ I t)) := by rfl
theorem grassmannCurveRank_le (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) :
    grassmannCurveRank ℓ I t ≤ k := by
  rw [grassmannCurveRank_def]; exact (LinearMap.finrank_range_le _).trans_eq (ℓ t).finrank_submodule
/-- Computing `grassmannCurveRank` via the ambient linear map `ρ'(t)|_{ℓ(t)}`. -/
theorem grassmannCurveRank_eq_finrank_comp_proj {ℓ : ℝ → Grassmannian ℝ k V}
    {ρ : ℝ → V →L[ℝ] V} {ρ' : V →L[ℝ] V} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hU : UniqueDiffWithinAt ℝ I t) (hρ : IsAdaptedProjCurve ℓ ρ I)
    (hd : HasDerivWithinAt ρ ρ' I t) :
    grassmannCurveRank ℓ I t =
      Module.finrank ℝ (LinearMap.range ((ρ' : V →ₗ[ℝ] V).comp (ℓ t).submodule.subtype)) := by
  rw [grassmannCurveRank_def, grassmannCurveDeriv_eq_of_proj ht hU hρ hd]
  let S : (ℓ t).submodule →ₗ[ℝ] LinearMap.ker (ρ t : V →ₗ[ℝ] V) :=
    ((ρ' : V →ₗ[ℝ] V).comp (ℓ t).submodule.subtype).codRestrict _ fun v ↦
      projDeriv_mem_ker_of_mem_range ht hU (fun s hs ↦ hρ.isIdempotentElem hs) hd
        ((hρ.range_eq ht).symm ▸ v.2)
  have hfac : tangentMapOfProj ρ' (ℓ t) = (projKerEquivQuotient hρ ht).toLinearMap.comp S := rfl
  have hsub : (LinearMap.ker (ρ t : V →ₗ[ℝ] V)).subtype.comp S =
      (ρ' : V →ₗ[ℝ] V).comp (ℓ t).submodule.subtype := rfl
  rw [hfac, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq (projKerEquivQuotient hρ ht) (LinearMap.range S), ← hsub,
    LinearMap.range_comp]
  exact ((LinearMap.range S).equivMapOfInjective
    (LinearMap.ker (ρ t : V →ₗ[ℝ] V)).subtype Subtype.val_injective).finrank_eq
end GrassmannCurveRank

section FramesAndRank
attribute [local instance] Matrix.linftyOpTopologicalSpace
/-- Column span `LinearMap.range A.mulVecLin` of a matrix `A` in `m → ℝ`. -/
def colSpanSubmodule {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) : Submodule ℝ (m → ℝ) :=
  LinearMap.range A.mulVecLin
theorem colSpanSubmodule_def {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    colSpanSubmodule A = LinearMap.range A.mulVecLin := by rfl
theorem colSpanSubmodule_eq_span {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    colSpanSubmodule A = Submodule.span ℝ (Set.range A.col) := Matrix.range_mulVecLin A
theorem mem_colSpanSubmodule_iff {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) (v : m → ℝ) :
    v ∈ colSpanSubmodule A ↔ ∃ x : ι → ℝ, A *ᵥ x = v := Iff.rfl
theorem rank_eq_finrank_colSpanSubmodule {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    A.rank = Module.finrank ℝ (colSpanSubmodule A) := by rfl
@[simp] theorem colSpanSubmodule_fromCols {m ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix m ι₁ ℝ) (B : Matrix m ι₂ ℝ) :
    colSpanSubmodule (Matrix.fromCols A B) = colSpanSubmodule A ⊔ colSpanSubmodule B := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩; simp only [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right ⟨v ∘ Sum.inr, rfl⟩)
  · rintro _ ⟨x, rfl⟩; exact ⟨Sum.elim x 0, by simp⟩
  · rintro _ ⟨y, rfl⟩; exact ⟨Sum.elim 0 y, by simp⟩
theorem colSpanSubmodule_isGrassmannianSubspace {m : Type*} {k : ℕ} (A : Matrix m (Fin k) ℝ)
    (hA : LinearIndependent ℝ A.col) : (colSpanSubmodule A).IsGrassmannianSubspace k :=
  ⟨Module.Finite.range A.mulVecLin, by
    rw [← rank_eq_finrank_colSpanSubmodule,
      (Matrix.rank_eq_card_iff_mulVec_injective A).mpr (Matrix.mulVec_injective_iff.mpr hA),
      Fintype.card_fin]⟩
/-- The point of `Grassmannian ℝ k (m → ℝ)` spanned by a linearly independent frame `A`. -/
def frameGrassmann {m : Type*} {k : ℕ} (A : Matrix m (Fin k) ℝ)
    (hA : LinearIndependent ℝ A.col) : Grassmannian ℝ k (m → ℝ) :=
  ⟨colSpanSubmodule A, colSpanSubmodule_isGrassmannianSubspace A hA⟩
@[simp] theorem frameGrassmann_submodule {m : Type*} {k : ℕ} (A : Matrix m (Fin k) ℝ)
    (hA : LinearIndependent ℝ A.col) :
    (frameGrassmann A hA).submodule = colSpanSubmodule A := by rfl
theorem posDef_transpose_mul_self {m ι : Type*} [Fintype m] [Finite ι]
    {A : Matrix m ι ℝ} (hA : LinearIndependent ℝ A.col) : (Aᵀ * A).PosDef := by
  have := Fintype.ofFinite ι; rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_iff.mpr hA)
theorem isUnit_transpose_mul_self {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : LinearIndependent ℝ A.col) : IsUnit (Aᵀ * A) :=
  (posDef_transpose_mul_self hA).isUnit
/-- The orthogonal projection matrix `A * (Aᵀ * A)⁻¹ * Aᵀ` onto `colSpanSubmodule A`. -/
noncomputable def orthProjMatrix {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) : Matrix m m ℝ := A * (Aᵀ * A)⁻¹ * Aᵀ
theorem orthProjMatrix_def {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) : orthProjMatrix A = A * (Aᵀ * A)⁻¹ * Aᵀ := by rfl
theorem orthProjMatrix_mul_self {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : LinearIndependent ℝ A.col) : orthProjMatrix A * A = A := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_transpose_mul_self hA)
  calc orthProjMatrix A * A = A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) := by
        simp only [orthProjMatrix_def, Matrix.mul_assoc]
    _ = A := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
theorem orthProjMatrix_mul_orthProjMatrix {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : LinearIndependent ℝ A.col) :
    orthProjMatrix A * orthProjMatrix A = orthProjMatrix A := by
  calc orthProjMatrix A * orthProjMatrix A = (orthProjMatrix A * A) * (Aᵀ * A)⁻¹ * Aᵀ := by
        simp only [orthProjMatrix_def, Matrix.mul_assoc]
    _ = orthProjMatrix A := by rw [orthProjMatrix_mul_self hA, orthProjMatrix_def]
/-- The orthogonal projection `ContinuousLinearMap` associated to `orthProjMatrix A`. -/
noncomputable def orthProjCLM {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) : (m → ℝ) →L[ℝ] (m → ℝ) := (orthProjMatrix A).mulVecLin.toContinuousLinearMap
@[simp] theorem orthProjCLM_apply {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) (v : m → ℝ) : orthProjCLM A v = orthProjMatrix A *ᵥ v := by rfl
theorem isIdempotentElem_orthProjCLM {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : LinearIndependent ℝ A.col) : IsIdempotentElem (orthProjCLM A) := by
  ext1 v; change orthProjMatrix A *ᵥ (orthProjMatrix A *ᵥ v) = orthProjMatrix A *ᵥ v
  rw [Matrix.mulVec_mulVec, orthProjMatrix_mul_orthProjMatrix hA]
theorem range_orthProjCLM {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : LinearIndependent ℝ A.col) :
    LinearMap.range (orthProjCLM A : (m → ℝ) →ₗ[ℝ] (m → ℝ)) = colSpanSubmodule A := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ v), by simp [orthProjMatrix_def, Matrix.mul_assoc]⟩
  · rintro _ ⟨x, rfl⟩; refine ⟨A *ᵥ x, ?_⟩
    change orthProjMatrix A *ᵥ (A *ᵥ x) = A *ᵥ x
    rw [Matrix.mulVec_mulVec, orthProjMatrix_mul_self hA]
private noncomputable def entryEvalCLM (m n : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
private theorem hasDerivWithinAt_matrix_iff {m n : ℕ}
    {X : ℝ → Matrix (Fin m) (Fin n) ℝ} {X' : Matrix (Fin m) (Fin n) ℝ} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' I t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) I t := by
  refine ⟨fun h i j ↦ (entryEvalCLM m n i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hsum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasDerivWithinAt.fun_sum
    fun j (_ : j ∈ Finset.univ) ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [show (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ)) = X from funext fun s ↦ by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
        (Matrix.matrix_eq_sum_single (X s)).symm,
    show ∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ) = X' from by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
        (Matrix.matrix_eq_sum_single X').symm] at hsum
private theorem hasDerivWithinAt_matrix_mul {m n p : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin p) ℝ} {B' : Matrix (Fin n) (Fin p) ℝ}
    {I : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' I t) (hB : HasDerivWithinAt B B' I t) :
    HasDerivWithinAt (fun s ↦ A s * B s) (A' * B t + A t * B') I t := by
  rw [hasDerivWithinAt_matrix_iff]; intro i j; simp only [Matrix.mul_apply, Matrix.add_apply]
  simpa only [Finset.sum_add_distrib] using HasDerivWithinAt.fun_sum fun l _ ↦
    (hasDerivWithinAt_matrix_iff.1 hA i l).fun_mul (hasDerivWithinAt_matrix_iff.1 hB l j)
/-- Differentiability of `s ↦ orthProjCLM (𝒜 s)` at `t ∈ I` when `(𝒜 t).col` is independent. -/
theorem differentiableWithinAt_orthProjCLM {m k : ℕ} {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {I : Set ℝ} {t : ℝ} (h𝒜 : DifferentiableWithinAt ℝ 𝒜 I t)
    (hli : LinearIndependent ℝ (𝒜 t).col) :
    DifferentiableWithinAt ℝ (fun s ↦ orthProjCLM (𝒜 s)) I t := by
  have hd := h𝒜.hasDerivWithinAt
  have hdt : HasDerivWithinAt (fun s ↦ (𝒜 s)ᵀ) (derivWithin 𝒜 I t)ᵀ I t :=
    hasDerivWithinAt_matrix_iff.2 fun i j ↦ hasDerivWithinAt_matrix_iff.1 hd j i
  have hprojMat := hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_mul hd
    (Matrix.hasDerivWithinAt_inv (hasDerivWithinAt_matrix_mul hdt hd)
      (isUnit_transpose_mul_self hli))) hdt
  let toCLM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :=
    ({ toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap, map_add' := fun M N ↦ by ext1 v; simp
       map_smul' := fun c M ↦ by ext1 v; simp } :
      Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ))).toContinuousLinearMap
  exact (toCLM.hasFDerivAt.comp_hasDerivWithinAt t hprojMat).differentiableWithinAt
/-- Every differentiable frame curve `𝒜` induces a differentiable Grassmannian curve `ℓ`. -/
theorem isDifferentiableGrassmannCurve_of_frame {m k : ℕ} {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {ℓ : ℝ → Grassmannian ℝ k (Fin m → ℝ)} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hℓ : ∀ s ∈ I, (ℓ s).submodule = colSpanSubmodule (𝒜 s))
    (hli : ∀ s ∈ I, LinearIndependent ℝ (𝒜 s).col) (h𝒜 : DifferentiableWithinAt ℝ 𝒜 I t) :
    IsDifferentiableGrassmannCurve ℓ I t :=
  ⟨fun s ↦ orthProjCLM (𝒜 s), fun s hs ↦ ⟨isIdempotentElem_orthProjCLM (hli s hs),
    (range_orthProjCLM (hli s hs)).trans (hℓ s hs).symm⟩,
    differentiableWithinAt_orthProjCLM h𝒜 (hli t ht)⟩
/-- **Proposition (`rank-in-frames`)**, additive form:
`grassmannCurveRank ℓ I t + k = (Matrix.fromCols (𝒜 t) 𝒜').rank`. -/
theorem rank_frameGrassmann_add_eq {m k : ℕ} {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {𝒜' : Matrix (Fin m) (Fin k) ℝ} {ℓ : ℝ → Grassmannian ℝ k (Fin m → ℝ)} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t)
    (hℓ : ∀ s ∈ I, (ℓ s).submodule = colSpanSubmodule (𝒜 s))
    (hli : ∀ s ∈ I, LinearIndependent ℝ (𝒜 s).col) (h𝒜 : HasDerivWithinAt 𝒜 𝒜' I t) :
    grassmannCurveRank ℓ I t + k = (Matrix.fromCols (𝒜 t) 𝒜').rank := by
  let ρ : ℝ → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun s ↦ orthProjCLM (𝒜 s)
  have hρ : IsAdaptedProjCurve ℓ ρ I := fun s hs ↦
    ⟨isIdempotentElem_orthProjCLM (hli s hs), (range_orthProjCLM (hli s hs)).trans (hℓ s hs).symm⟩
  let ρ' := derivWithin ρ I t
  have hρd :=
    (differentiableWithinAt_orthProjCLM h𝒜.differentiableWithinAt (hli t ht)).hasDerivWithinAt
  have hmem : ∀ (M : Matrix (Fin m) (Fin k) ℝ) (j : Fin k), M.col j ∈ colSpanSubmodule M :=
    fun M j ↦ colSpanSubmodule_eq_span M ▸ Submodule.subset_span ⟨j, rfl⟩
  have hcol_fix : ∀ s ∈ I, ∀ j : Fin k, ρ s ((𝒜 s).col j) = (𝒜 s).col j :=
    fun s hs j ↦ hρ.apply_eq_self hs ((hℓ s hs) ▸ hmem (𝒜 s) j)
  have hcol_deriv : ∀ j : Fin k, HasDerivWithinAt (fun s ↦ (𝒜 s).col j) (𝒜'.col j) I t :=
    fun j ↦ hasDerivWithinAt_pi.2 fun i ↦ hasDerivWithinAt_matrix_iff.1 h𝒜 i j
  have hcol_id : ∀ j : Fin k, 𝒜'.col j = ρ' ((𝒜 t).col j) + ρ t (𝒜'.col j) := fun j ↦
    hU.eq_deriv I ((hcol_deriv j).congr (fun s hs ↦ hcol_fix s hs j) (hcol_fix t ht j))
      (hρd.clm_apply (hcol_deriv j))
  let B : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ ρ' ((𝒜 t).col j) i
  have hBcol : ∀ j : Fin k, B.col j = ρ' ((𝒜 t).col j) := fun _ ↦ rfl
  have hmem_rg : ∀ v, ρ t v ∈ colSpanSubmodule (𝒜 t) :=
    fun v ↦ (hℓ t ht) ▸ (hρ.range_eq ht) ▸ LinearMap.mem_range_self _ v
  have hspan_eq : colSpanSubmodule (Matrix.fromCols (𝒜 t) 𝒜') =
      colSpanSubmodule (𝒜 t) ⊔ colSpanSubmodule B := by
    rw [colSpanSubmodule_fromCols]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
      rw [colSpanSubmodule_eq_span, Submodule.span_le] <;> rintro _ ⟨j, rfl⟩
    · rw [hcol_id j, ← hBcol j]; exact Submodule.add_mem _ (Submodule.mem_sup_right (hmem B j))
        (Submodule.mem_sup_left (hmem_rg _))
    · rw [show B.col j = 𝒜'.col j - ρ t (𝒜'.col j) by
          rw [hBcol j]; exact eq_sub_of_add_eq (hcol_id j).symm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (hmem 𝒜' j))
        (Submodule.mem_sup_left (hmem_rg _))
  have hB_le_ker : colSpanSubmodule B ≤ LinearMap.ker (ρ t : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
    rw [colSpanSubmodule_eq_span, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, hBcol j]
    exact projDeriv_mem_ker_of_mem_range ht hU (fun s hs ↦ hρ.isIdempotentElem hs) hρd
      ((hρ.range_eq ht) ▸ (hℓ t ht) ▸ hmem (𝒜 t) j)
  have hdisj := (projKer_isCompl_submodule hρ ht).disjoint.mono (le_of_eq (hℓ t ht).symm) hB_le_ker
  have hsup_finrank : Module.finrank ℝ (colSpanSubmodule (Matrix.fromCols (𝒜 t) 𝒜')) =
      Module.finrank ℝ (colSpanSubmodule (𝒜 t)) + Module.finrank ℝ (colSpanSubmodule B) := by
    rw [hspan_eq, ← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero]
  have hB_range : colSpanSubmodule B =
      LinearMap.range ((ρ' : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).comp (ℓ t).submodule.subtype) := by
    have hB_mulVec : B.mulVecLin =
        (ρ' : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).comp (𝒜 t).mulVecLin := by
      refine LinearMap.ext fun x ↦ ?_; change B *ᵥ x = ρ' ((𝒜 t) *ᵥ x)
      have hsum : ∀ M : Matrix (Fin m) (Fin k) ℝ, M *ᵥ x = ∑ j : Fin k, x j • M.col j :=
        fun M ↦ by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum B, hsum (𝒜 t), map_sum]; simp_rw [map_smul, hBcol]
    rw [colSpanSubmodule_def, hB_mulVec, LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype, ← colSpanSubmodule_def, hℓ t ht]
  rw [rank_eq_finrank_colSpanSubmodule, hsup_finrank, ← hℓ t ht, (ℓ t).finrank_submodule, hB_range,
    ← grassmannCurveRank_eq_finrank_comp_proj ht hU hρ hρd, add_comm]
/-- **Proposition (`rank-in-frames`)**:
`grassmannCurveRank ℓ I t = (Matrix.fromCols (𝒜 t) 𝒜').rank - k`. -/
theorem rank_frameGrassmann_eq_sub {m k : ℕ} {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {𝒜' : Matrix (Fin m) (Fin k) ℝ} {ℓ : ℝ → Grassmannian ℝ k (Fin m → ℝ)} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t)
    (hℓ : ∀ s ∈ I, (ℓ s).submodule = colSpanSubmodule (𝒜 s))
    (hli : ∀ s ∈ I, LinearIndependent ℝ (𝒜 s).col) (h𝒜 : HasDerivWithinAt 𝒜 𝒜' I t) :
    grassmannCurveRank ℓ I t = (Matrix.fromCols (𝒜 t) 𝒜').rank - k :=
  Nat.eq_sub_of_add_eq (rank_frameGrassmann_add_eq ht hU hℓ hli h𝒜)
end FramesAndRank

section FanningAndFlag
attribute [local instance] Matrix.linftyOpTopologicalSpace
/-- A curve `ℓ` is **fanning** at `t ∈ I` in `Gr(k, 2k)` if it is differentiable with rank `k`. -/
def IsFanningHalf {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) : Prop :=
  IsDifferentiableGrassmannCurve ℓ I t ∧ grassmannCurveRank ℓ I t = k
@[simp, grind =] theorem isFanningHalf_iff {k : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) : IsFanningHalf ℓ I t ↔
      IsDifferentiableGrassmannCurve ℓ I t ∧ grassmannCurveRank ℓ I t = k := Iff.rfl
/-- In `Gr(k, V)` with `finrank ℝ V = 2 * k`, `IsFanningHalf` holds iff `ℓ` is differentiable and
`grassmannCurveDeriv ℓ I t` is bijective. -/
theorem isFanningHalf_iff_bijective {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * k)
    (ℓ : ℝ → Grassmannian ℝ k V) (I : Set ℝ) (t : ℝ) :
    IsFanningHalf ℓ I t ↔
      IsDifferentiableGrassmannCurve ℓ I t ∧ Function.Bijective (grassmannCurveDeriv ℓ I t) := by
  have hcod : Module.finrank ℝ (ℓ t).quotientFiber = k := by
    rw [(ℓ t).finrank_quotientFiber, hdim]; omega
  have hfin : Module.finrank ℝ (ℓ t).submodule = Module.finrank ℝ (ℓ t).quotientFiber :=
    (ℓ t).finrank_submodule.trans hcod.symm
  refine and_congr_right fun _ ↦ ⟨fun hr ↦ ?_, fun hb ↦ ?_⟩
  · have hsurj : Function.Surjective (grassmannCurveDeriv ℓ I t) := LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by rw [← grassmannCurveRank_def, hr, hcod]))
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  · rw [grassmannCurveRank_def, LinearMap.range_eq_top.mpr hb.surjective, finrank_top, hcod]
/-- The invariant nilpotent endomorphism `F(t) : V →ₗ[ℝ] V` of a fanning curve in `Gr(k, 2k)`,
given by `V → V / ℓ(t) → (ℓ'(t))⁻¹ → ℓ(t) ↪ V`. -/
noncomputable def fanningNilpotent {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * k)
    {ℓ : ℝ → Grassmannian ℝ k V} {I : Set ℝ} {t : ℝ} (hFan : IsFanningHalf ℓ I t) :
    V →ₗ[ℝ] V :=
  let e := LinearEquiv.ofBijective (grassmannCurveDeriv ℓ I t)
    ((isFanningHalf_iff_bijective hdim ℓ I t).1 hFan).2
  (ℓ t).submodule.subtype.comp (e.symm.toLinearMap.comp (ℓ t).submodule.mkQ)
/-- Evaluation of `fanningNilpotent`. -/
theorem fanningNilpotent_apply {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * k)
    {ℓ : ℝ → Grassmannian ℝ k V} {I : Set ℝ} {t : ℝ} (hFan : IsFanningHalf ℓ I t) (v : V) :
    fanningNilpotent hdim hFan v =
      ((LinearEquiv.ofBijective (grassmannCurveDeriv ℓ I t)
        ((isFanningHalf_iff_bijective hdim ℓ I t).1 hFan).2).symm
        ((ℓ t).submodule.mkQ v) : V) := by
  simp only [fanningNilpotent, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
/-- The kernel of `fanningNilpotent` equals `(ℓ t).submodule`. -/
theorem fanningNilpotent_ker {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * k)
    {ℓ : ℝ → Grassmannian ℝ k V} {I : Set ℝ} {t : ℝ} (hFan : IsFanningHalf ℓ I t) :
    LinearMap.ker (fanningNilpotent hdim hFan) = (ℓ t).submodule := by
  ext v
  simp only [LinearMap.mem_ker, fanningNilpotent_apply, ZeroMemClass.coe_eq_zero,
    EmbeddingLike.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
/-- The range of `fanningNilpotent` equals `(ℓ t).submodule`. -/
theorem fanningNilpotent_range {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * k)
    {ℓ : ℝ → Grassmannian ℝ k V} {I : Set ℝ} {t : ℝ} (hFan : IsFanningHalf ℓ I t) :
    LinearMap.range (fanningNilpotent hdim hFan) = (ℓ t).submodule := by
  let e := LinearEquiv.ofBijective (grassmannCurveDeriv ℓ I t)
    ((isFanningHalf_iff_bijective hdim ℓ I t).1 hFan).2
  change LinearMap.range ((ℓ t).submodule.subtype.comp (e.symm.toLinearMap.comp
    (ℓ t).submodule.mkQ)) = (ℓ t).submodule
  rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
/-- Nilpotency of order 2: `F(t) ∘ F(t) = 0`. -/
theorem fanningNilpotent_comp_self {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * k)
    {ℓ : ℝ → Grassmannian ℝ k V} {I : Set ℝ} {t : ℝ} (hFan : IsFanningHalf ℓ I t) :
    (fanningNilpotent hdim hFan).comp (fanningNilpotent hdim hFan) = 0 := by
  ext v; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hmem : fanningNilpotent hdim hFan v ∈ LinearMap.ker (fanningNilpotent hdim hFan) := by
    rw [fanningNilpotent_ker, ← fanningNilpotent_range]; exact LinearMap.mem_range_self _ v
  exact LinearMap.mem_ker.mp hmem
/-- Multiplicative form of nilpotency: `F(t) ^ 2 = 0` in `Module.End ℝ V`. -/
theorem fanningNilpotent_sq {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * k)
    {ℓ : ℝ → Grassmannian ℝ k V} {I : Set ℝ} {t : ℝ} (hFan : IsFanningHalf ℓ I t) :
    fanningNilpotent hdim hFan ^ 2 = 0 := by
  rw [sq]; exact fanningNilpotent_comp_self hdim hFan
/-- The `d`-jet prolongation matrix `(A(t) | A'(t) | ... | A^{(d-1)}(t))`. -/
noncomputable def jetProlongMatrix {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ)
    (d : ℕ) (t : ℝ) : Matrix (Fin m) (Fin d × Fin k) ℝ :=
  Matrix.of fun r p ↦ iteratedDerivWithin p.1.1 (fun s ↦ (𝒜 s).col p.2) I t r
@[simp] theorem jetProlongMatrix_apply {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ)
    (d : ℕ) (t : ℝ) (r : Fin m) (p : Fin d × Fin k) : jetProlongMatrix 𝒜 I d t r p =
      iteratedDerivWithin p.1.1 (fun s ↦ (𝒜 s).col p.2) I t r := by rfl
@[simp] theorem jetProlongMatrix_col {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ)
    (d : ℕ) (t : ℝ) (i : Fin d) (j : Fin k) : (jetProlongMatrix 𝒜 I d t).col (i, j) =
      iteratedDerivWithin i.1 (fun s ↦ (𝒜 s).col j) I t := by rfl
/-- A frame curve `𝒜` is **fanning** at `t ∈ I` in `Gr(k, d * k)` when `jetProlongMatrix 𝒜 I d t`
has linearly independent columns. -/
def IsFanningDivisible {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ) (d : ℕ)
    (t : ℝ) : Prop := LinearIndependent ℝ (jetProlongMatrix 𝒜 I d t).col
@[simp, grind =] theorem isFanningDivisible_iff {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (I : Set ℝ) (d : ℕ) (t : ℝ) : IsFanningDivisible 𝒜 I d t ↔
      LinearIndependent ℝ (jetProlongMatrix 𝒜 I d t).col := Iff.rfl
/-- For `m = d * k`, `IsFanningDivisible` holds iff the reindexed `m × m` jet matrix is a unit. -/
theorem isFanningDivisible_iff_isUnit_reindex {m d k : ℕ} (hm : m = d * k)
    (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ) (t : ℝ) :
    IsFanningDivisible 𝒜 I d t ↔
      IsUnit ((jetProlongMatrix 𝒜 I d t).reindex (Equiv.refl (Fin m))
        (finProdFinEquiv.trans (finCongr hm.symm))) := by
  let e : Fin d × Fin k ≃ Fin m := finProdFinEquiv.trans (finCongr hm.symm)
  have hcol : (jetProlongMatrix 𝒜 I d t).col ∘ e.symm =
      ((jetProlongMatrix 𝒜 I d t).reindex (Equiv.refl (Fin m)) e).col := by ext j r; rfl
  rw [isFanningDivisible_iff, ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff,
    ← hcol]; exact (linearIndependent_equiv e.symm).symm
/-- For `m = d * k`, `IsFanningDivisible` holds iff the reindexed jet matrix has `det ≠ 0`. -/
theorem isFanningDivisible_iff_det_ne_zero_reindex {m d k : ℕ} (hm : m = d * k)
    (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ) (t : ℝ) :
    IsFanningDivisible 𝒜 I d t ↔
      ((jetProlongMatrix 𝒜 I d t).reindex (Equiv.refl (Fin m))
        (finProdFinEquiv.trans (finCongr hm.symm))).det ≠ 0 := by
  rw [isFanningDivisible_iff_isUnit_reindex hm, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
/-- Stage `i` of the **canonical linear flag**: `span{A(t), A'(t), ..., A^{(i)}(t)}`. -/
noncomputable def canonicalFlagSubmodule {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (I : Set ℝ) (i : ℕ) (t : ℝ) : Submodule ℝ (Fin m → ℝ) :=
  colSpanSubmodule (jetProlongMatrix 𝒜 I (i + 1) t)
theorem canonicalFlagSubmodule_def {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ)
    (i : ℕ) (t : ℝ) : canonicalFlagSubmodule 𝒜 I i t =
      colSpanSubmodule (jetProlongMatrix 𝒜 I (i + 1) t) := by rfl
theorem canonicalFlagSubmodule_mono {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ) (I : Set ℝ)
    {i j : ℕ} (hij : i ≤ j) (t : ℝ) :
    canonicalFlagSubmodule 𝒜 I i t ≤ canonicalFlagSubmodule 𝒜 I j t := by
  rw [canonicalFlagSubmodule_def, canonicalFlagSubmodule_def, colSpanSubmodule_eq_span,
    colSpanSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact Submodule.subset_span ⟨(Fin.castLE (Nat.succ_le_succ hij) a, b), by simp⟩
theorem canonicalFlagSubmodule_linearIndependent {m k d i : ℕ}
    {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ} {I : Set ℝ} {t : ℝ}
    (hFan : IsFanningDivisible 𝒜 I d t) (hi : i < d) :
    LinearIndependent ℝ (jetProlongMatrix 𝒜 I (i + 1) t).col := by
  let emb : Fin (i + 1) × Fin k ↪ Fin d × Fin k :=
    ⟨fun p ↦ (Fin.castLE hi p.1, p.2), fun p q hpq ↦ by
      simp only [Prod.mk.injEq] at hpq; exact Prod.ext (Fin.castLE_injective _ hpq.1) hpq.2⟩
  have hcomp : (jetProlongMatrix 𝒜 I (i + 1) t).col =
      (jetProlongMatrix 𝒜 I d t).col ∘ emb := by ext p r; rfl
  rw [hcomp]; exact hFan.comp emb emb.injective
/-- Stage `i < d` of the canonical linear flag has dimension `(i + 1) * k`. -/
theorem canonicalFlagSubmodule_finrank {m k d i : ℕ} {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {I : Set ℝ} {t : ℝ} (hFan : IsFanningDivisible 𝒜 I d t) (hi : i < d) :
    Module.finrank ℝ (canonicalFlagSubmodule 𝒜 I i t) = (i + 1) * k := by
  rw [canonicalFlagSubmodule_def, ← rank_eq_finrank_colSpanSubmodule,
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr
      (Matrix.mulVec_injective_iff.mpr (canonicalFlagSubmodule_linearIndependent hFan hi)),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
/-- Dimension jump by `k` at each stage `i + 1 < d` of the canonical linear flag. -/
theorem canonicalFlagSubmodule_finrank_succ {m k d i : ℕ} {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {I : Set ℝ} {t : ℝ} (hFan : IsFanningDivisible 𝒜 I d t) (hi : i + 1 < d) :
    Module.finrank ℝ (canonicalFlagSubmodule 𝒜 I (i + 1) t) =
      Module.finrank ℝ (canonicalFlagSubmodule 𝒜 I i t) + k := by
  rw [canonicalFlagSubmodule_finrank hFan hi,
    canonicalFlagSubmodule_finrank hFan (Nat.lt_of_succ_lt hi), Nat.succ_mul]
/-- Stabilization of the canonical linear flag at `⊤` when `m = d * k`. -/
theorem canonicalFlagSubmodule_eq_top {m k d : ℕ} (hd : 0 < d) (hm : m = d * k)
    {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ} {I : Set ℝ} {t : ℝ}
    (hFan : IsFanningDivisible 𝒜 I d t) : canonicalFlagSubmodule 𝒜 I (d - 1) t = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by
    rw [canonicalFlagSubmodule_finrank hFan (Nat.sub_lt hd Nat.zero_lt_one),
      Nat.sub_add_cancel hd, ← hm, Module.finrank_fin_fun])
/-- Stage `i < d` of the canonical linear flag wrapped in `Grassmannian ℝ ((i + 1) * k)`. -/
noncomputable def canonicalFlagGrassmann {m k d : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (I : Set ℝ) (t : ℝ) (hFan : IsFanningDivisible 𝒜 I d t) (i : ℕ) (hi : i < d) :
    Grassmannian ℝ ((i + 1) * k) (Fin m → ℝ) :=
  ⟨canonicalFlagSubmodule 𝒜 I i t, inferInstance, canonicalFlagSubmodule_finrank hFan hi⟩
@[simp] theorem canonicalFlagGrassmann_submodule {m k d : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (I : Set ℝ) (t : ℝ) (hFan : IsFanningDivisible 𝒜 I d t) (i : ℕ) (hi : i < d) :
    (canonicalFlagGrassmann 𝒜 I t hFan i hi).submodule = canonicalFlagSubmodule 𝒜 I i t := by rfl
/-- Right-multiplication gauge invariance of `colSpanSubmodule` under an invertible matrix `G`. -/
theorem colSpanSubmodule_mul_of_isUnit {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) {G : Matrix ι ι ℝ} (hG : IsUnit G) :
    colSpanSubmodule (A * G) = colSpanSubmodule A := by
  have hsurj : LinearMap.range G.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr fun y ↦ ⟨G⁻¹ *ᵥ y, by
    change G *ᵥ (G⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hG),
      Matrix.one_mulVec]⟩
  rw [colSpanSubmodule_def, colSpanSubmodule_def, Matrix.mulVecLin_mul, LinearMap.range_comp,
    hsurj, Submodule.map_top]
/-- Right multiplication by an invertible matrix `G` preserves column linear independence. -/
theorem linearIndependent_col_mul_iff_of_isUnit {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) {G : Matrix ι ι ℝ} (hG : IsUnit G) :
    LinearIndependent ℝ (A * G).col ↔ LinearIndependent ℝ A.col := by
  rw [← Matrix.mulVec_injective_iff, ← Matrix.mulVec_injective_iff,
    show (A * G).mulVec = A.mulVec ∘ G.mulVec from
      funext fun x ↦ (Matrix.mulVec_mulVec x A G).symm]
  have hbij : Function.Bijective G.mulVec :=
    ⟨Matrix.mulVec_injective_of_isUnit hG, fun y ↦ ⟨G⁻¹ *ᵥ y, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hG),
        Matrix.one_mulVec]⟩⟩
  exact ⟨fun h x₁ x₂ hx ↦ by
    obtain ⟨y₁, rfl⟩ := hbij.surjective x₁; obtain ⟨y₂, rfl⟩ := hbij.surjective x₂
    exact congrArg G.mulVec (h hx), fun h ↦ h.comp hbij.injective⟩
/-- Algebraic matrix-rank invariance under right gauge `(A, A') ↦ (A * G, A' * G + A * G')`. -/
theorem rank_fromCols_gauge {m k : ℕ} (A A' : Matrix (Fin m) (Fin k) ℝ)
    {G G' : Matrix (Fin k) (Fin k) ℝ} (hG : IsUnit G) :
    (Matrix.fromCols (A * G) (A' * G + A * G')).rank = (Matrix.fromCols A A').rank := by
  let M := Matrix.fromBlocks G G' 0 G; let N := Matrix.fromBlocks G⁻¹ (-G⁻¹ * G' * G⁻¹) 0 G⁻¹
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hG
  have hMN : M * N = 1 := by
    simp only [M, N, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_nonsing_inv _ hdet, ← Matrix.fromBlocks_one]; congr 1
    simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  have hNM : N * M = 1 := by
    simp only [M, N, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.nonsing_inv_mul _ hdet, ← Matrix.fromBlocks_one]; congr 1
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  rw [show Matrix.fromCols (A * G) (A' * G + A * G') = Matrix.fromCols A A' * M from by
      ext i (j | j) <;> simp [M, Matrix.mul_apply, Fintype.sum_sum_type, add_comm],
    Matrix.rank_mul_eq_left_of_isUnit_det M _
      ((Matrix.isUnit_iff_isUnit_det _).1 ⟨⟨M, N, hMN, hNM⟩, rfl⟩)]
private theorem frame_gauge_eq {m k : ℕ} {𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {G : ℝ → Matrix (Fin k) (Fin k) ℝ} {ℓ₁ ℓ₂ : ℝ → Grassmannian ℝ k (Fin m → ℝ)} {I : Set ℝ}
    (hℓ₁ : ∀ s ∈ I, (ℓ₁ s).submodule = colSpanSubmodule (𝒜 s))
    (hℓ₂ : ∀ s ∈ I, (ℓ₂ s).submodule = colSpanSubmodule (𝒜 s * G s))
    (hG : ∀ s ∈ I, IsUnit (G s)) {s : ℝ} (hs : s ∈ I) : ℓ₂ s = ℓ₁ s :=
  Grassmannian.ext
    ((hℓ₂ s hs).trans ((colSpanSubmodule_mul_of_isUnit (𝒜 s) (hG s hs)).trans (hℓ₁ s hs).symm))
/-- Gauge invariance of `IsDifferentiableGrassmannCurve` under `𝒜(s) * G(s)`. -/
theorem isDifferentiableGrassmannCurve_gauge {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (G : ℝ → Matrix (Fin k) (Fin k) ℝ) (ℓ₁ ℓ₂ : ℝ → Grassmannian ℝ k (Fin m → ℝ))
    {I : Set ℝ} {t : ℝ} (hℓ₁ : ∀ s ∈ I, (ℓ₁ s).submodule = colSpanSubmodule (𝒜 s))
    (hℓ₂ : ∀ s ∈ I, (ℓ₂ s).submodule = colSpanSubmodule (𝒜 s * G s))
    (hG : ∀ s ∈ I, IsUnit (G s)) :
    IsDifferentiableGrassmannCurve ℓ₂ I t ↔ IsDifferentiableGrassmannCurve ℓ₁ I t :=
  ⟨fun ⟨ρ, hρ, hd⟩ ↦ ⟨ρ, fun s hs ↦ by simpa [frame_gauge_eq hℓ₁ hℓ₂ hG hs] using hρ s hs, hd⟩,
   fun ⟨ρ, hρ, hd⟩ ↦ ⟨ρ, fun s hs ↦ by simpa [frame_gauge_eq hℓ₁ hℓ₂ hG hs] using hρ s hs, hd⟩⟩
/-- Gauge invariance of `grassmannCurveRank` under time-dependent invertible `𝒜(s) * G(s)`. -/
theorem grassmannCurveRank_gauge {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (G : ℝ → Matrix (Fin k) (Fin k) ℝ) (ℓ₁ ℓ₂ : ℝ → Grassmannian ℝ k (Fin m → ℝ))
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t)
    (hℓ₁ : ∀ s ∈ I, (ℓ₁ s).submodule = colSpanSubmodule (𝒜 s))
    (hℓ₂ : ∀ s ∈ I, (ℓ₂ s).submodule = colSpanSubmodule (𝒜 s * G s))
    (hG : ∀ s ∈ I, IsUnit (G s)) :
    grassmannCurveRank ℓ₂ I t = grassmannCurveRank ℓ₁ I t := by
  have heq : ∀ s ∈ I, ℓ₂ s = ℓ₁ s := fun s hs ↦ frame_gauge_eq hℓ₁ hℓ₂ hG hs
  have hadapt : ∀ ρ, IsAdaptedProjCurve ℓ₁ ρ I ↔ IsAdaptedProjCurve ℓ₂ ρ I := fun ρ ↦
    ⟨fun h s hs ↦ by simpa [heq s hs] using h s hs, fun h s hs ↦ by simpa [heq s hs] using h s hs⟩
  by_cases hd : IsDifferentiableGrassmannCurve ℓ₁ I t
  · rcases hd with ⟨ρ, hρ, hρd⟩
    rw [grassmannCurveRank_eq_finrank_comp_proj ht hU ((hadapt ρ).mp hρ) hρd.hasDerivWithinAt,
      grassmannCurveRank_eq_finrank_comp_proj ht hU hρ hρd.hasDerivWithinAt, heq t ht]
  · have hd₂ : ¬ IsDifferentiableGrassmannCurve ℓ₂ I t := fun ⟨ρ, hρ₂, hρd⟩ ↦
      hd ⟨ρ, (hadapt ρ).mpr hρ₂, hρd⟩
    rw [grassmannCurveRank_def, grassmannCurveRank_def,
      grassmannCurveDeriv_of_not_differentiable hd₂, grassmannCurveDeriv_of_not_differentiable hd,
      heq t ht]
private theorem contDiffWithinAt_matrix_entry {m k : ℕ} {G : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {I : Set ℝ} {t : ℝ} {n : ℕ} (hG : ContDiffWithinAt ℝ n G I t) (i : Fin m) (j : Fin k) :
    ContDiffWithinAt ℝ n (fun s ↦ G s i j) I t :=
  (entryEvalCLM m k i j).contDiff.contDiffWithinAt.comp t hG (mapsTo_univ _ _)
private theorem contDiffWithinAt_of_entries {m k : ℕ} {A : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {I : Set ℝ} {t : ℝ} {n : ℕ} (hA : ∀ i j, ContDiffWithinAt ℝ n (fun s ↦ A s i j) I t) :
    ContDiffWithinAt ℝ n A I t := by
  rw [show A = fun s ↦ ∑ i, ∑ j, A s i j • Matrix.single i j (1 : ℝ) from funext fun s ↦ by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (A s)]
  exact ContDiffWithinAt.sum fun i _ ↦ ContDiffWithinAt.sum fun j _ ↦
    (hA i j).smul contDiffWithinAt_const
private theorem contDiffWithinAt_matrix_inv {k : ℕ} {G : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {I : Set ℝ} {t : ℝ} {n : ℕ} (hG : ContDiffWithinAt ℝ n G I t) (hGt : IsUnit (G t)) :
    ContDiffWithinAt ℝ n (fun s ↦ (G s)⁻¹) I t := by
  classical
  refine contDiffWithinAt_of_entries fun i j ↦ ?_
  have hdet : ContDiffWithinAt ℝ n (fun s ↦ (G s).det) I t := by
    simp_rw [Matrix.det_apply]; exact ContDiffWithinAt.sum fun σ _ ↦
      (contDiffWithinAt_prod fun l _ ↦ contDiffWithinAt_matrix_entry hG (σ l) l).const_smul _
  have hadj : ContDiffWithinAt ℝ n (fun s ↦ (G s).adjugate i j) I t := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine ContDiffWithinAt.sum fun σ _ ↦ (contDiffWithinAt_prod fun c _ ↦ ?_).const_smul _
    by_cases hσ : σ c = j <;> simp only [Matrix.updateRow_apply, hσ, ↓reduceIte]
    · exact contDiffWithinAt_const
    · exact contDiffWithinAt_matrix_entry hG (σ c) c
  rw [show (fun s ↦ (G s)⁻¹ i j) = fun s ↦ ((G s).det)⁻¹ * (G s).adjugate i j from
    funext fun s ↦ by simp [Matrix.inv_def]]
  exact (hdet.inv (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).1 hGt))).mul hadj
private theorem canonicalFlagSubmodule_mul_le {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (G : ℝ → Matrix (Fin k) (Fin k) ℝ) {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hU : UniqueDiffOn ℝ I) {i : ℕ} (h𝒜 : ContDiffWithinAt ℝ i 𝒜 I t)
    (hG : ContDiffWithinAt ℝ i G I t) :
    canonicalFlagSubmodule (fun s ↦ 𝒜 s * G s) I i t ≤ canonicalFlagSubmodule 𝒜 I i t := by
  rw [canonicalFlagSubmodule_def, canonicalFlagSubmodule_def, colSpanSubmodule_eq_span,
    colSpanSubmodule_eq_span, Submodule.span_le]; rintro _ ⟨⟨r, j⟩, rfl⟩
  change iteratedDerivWithin r.1 (fun s ↦ (𝒜 s * G s).col j) I t ∈ _
  rw [show (fun s ↦ (𝒜 s * G s).col j) = fun s ↦ ∑ l : Fin k, G s l j • (𝒜 s).col l from
    funext fun s ↦ funext fun row ↦ by simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]]
  have hr : (r.1 : WithTop ℕ∞) ≤ i := Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.2)
  have hGl : ∀ l, ContDiffWithinAt ℝ r.1 (fun s ↦ G s l j) I t :=
    fun l ↦ (contDiffWithinAt_matrix_entry hG l j).of_le hr
  have h𝒜l : ∀ l, ContDiffWithinAt ℝ r.1 (fun s ↦ (𝒜 s).col l) I t :=
    fun l ↦ contDiffWithinAt_pi.2 fun row ↦ (contDiffWithinAt_matrix_entry h𝒜 row l).of_le hr
  rw [iteratedDerivWithin_fun_sum (f := fun l s ↦ G s l j • (𝒜 s).col l) ht hU
    (fun l _ ↦ (hGl l).smul (h𝒜l l))]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  rw [show (fun s ↦ G s l j • (𝒜 s).col l) = ((fun s ↦ G s l j) • (fun s ↦ (𝒜 s).col l)) from rfl,
    iteratedDerivWithin_smul ht hU (hGl l) (h𝒜l l)]
  refine Submodule.sum_mem _ fun p _ ↦ ?_; rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(⟨r.1 - p, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩, l), by simp⟩))
/-- Gauge invariance of the canonical linear flag under smooth invertible right multiplication. -/
theorem canonicalFlagSubmodule_mul_eq {m k : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (G : ℝ → Matrix (Fin k) (Fin k) ℝ) {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hU : UniqueDiffOn ℝ I) (hGu : ∀ s ∈ I, IsUnit (G s)) {i : ℕ}
    (h𝒜 : ContDiffWithinAt ℝ i 𝒜 I t) (hG : ContDiffWithinAt ℝ i G I t) :
    canonicalFlagSubmodule (fun s ↦ 𝒜 s * G s) I i t = canonicalFlagSubmodule 𝒜 I i t := by
  refine le_antisymm (canonicalFlagSubmodule_mul_le 𝒜 G ht hU h𝒜 hG) ?_
  have h𝒜G : ContDiffWithinAt ℝ i (fun s ↦ 𝒜 s * G s) I t :=
    contDiffWithinAt_of_entries fun r j ↦ by
      simp_rw [Matrix.mul_apply]; exact ContDiffWithinAt.sum fun l _ ↦
        (contDiffWithinAt_matrix_entry h𝒜 r l).mul (contDiffWithinAt_matrix_entry hG l j)
  have hle2 := canonicalFlagSubmodule_mul_le (fun s ↦ 𝒜 s * G s) (fun s ↦ (G s)⁻¹) ht hU
    h𝒜G (contDiffWithinAt_matrix_inv hG (hGu t ht))
  have hcongr : Set.EqOn (fun s ↦ (𝒜 s * G s) * (G s)⁻¹) 𝒜 I := fun s hs ↦ by
    dsimp only; rw [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hGu s hs)), Matrix.mul_one]
  rwa [show canonicalFlagSubmodule (fun s ↦ (𝒜 s * G s) * (G s)⁻¹) I i t =
      canonicalFlagSubmodule 𝒜 I i t from by
    rw [canonicalFlagSubmodule_def, canonicalFlagSubmodule_def]; congr 1; ext r ⟨p1, p2⟩
    exact congrFun (iteratedDerivWithin_congr (fun s hs ↦
      congrArg (fun M : Matrix (Fin m) (Fin k) ℝ ↦ M.col p2) (hcongr hs)) ht) r] at hle2
/-- Gauge invariance of `IsFanningDivisible` under smooth invertible right multiplication. -/
theorem isFanningDivisible_mul_iff {m k d : ℕ} (𝒜 : ℝ → Matrix (Fin m) (Fin k) ℝ)
    (G : ℝ → Matrix (Fin k) (Fin k) ℝ) {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hU : UniqueDiffOn ℝ I) (hGu : ∀ s ∈ I, IsUnit (G s))
    (h𝒜 : ContDiffWithinAt ℝ (d - 1 : ℕ) 𝒜 I t) (hG : ContDiffWithinAt ℝ (d - 1 : ℕ) G I t) :
    IsFanningDivisible (fun s ↦ 𝒜 s * G s) I d t ↔ IsFanningDivisible 𝒜 I d t := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [isFanningDivisible_iff]
    exact ⟨fun _ ↦ linearIndependent_empty_type, fun _ ↦ linearIndependent_empty_type⟩
  · have hfin := congrArg (fun S : Submodule ℝ (Fin m → ℝ) ↦ Module.finrank ℝ S)
      (canonicalFlagSubmodule_mul_eq 𝒜 G ht hU hGu h𝒜 hG)
    have hid : ∀ ℬ : ℝ → Matrix (Fin m) (Fin k) ℝ, IsFanningDivisible ℬ I d t ↔
        Module.finrank ℝ (canonicalFlagSubmodule ℬ I (d - 1) t) = d * k := fun ℬ ↦ by
      let e : Fin d × Fin k ≃ Fin ((d - 1) + 1) × Fin k :=
        Equiv.prodCongr (finCongr (Nat.sub_add_cancel hd).symm) (Equiv.refl _)
      have hcol : (jetProlongMatrix ℬ I d t).col =
          (jetProlongMatrix ℬ I ((d - 1) + 1) t).col ∘ e := by ext p r; simp [e]
      rw [isFanningDivisible_iff, hcol, linearIndependent_equiv e,
        linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, ← colSpanSubmodule_eq_span,
        ← canonicalFlagSubmodule_def, Nat.sub_add_cancel hd, eq_comm]
    rw [hid, hid, hfin]
end FanningAndFlag

section NonVacuityWitness
attribute [local instance] Matrix.linftyOpTopologicalSpace
/-- Explicit frame `(1, t)ᵀ` in `ℝ²` realizing a fanning curve in `Gr(1, 2)`. -/
def exampleCurveFrame (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else t
@[simp] theorem exampleCurveFrame_apply (t : ℝ) (i : Fin 2) (j : Fin 1) :
    exampleCurveFrame t i j = if i = 0 then 1 else t := by rfl
theorem exampleCurveFrame_linearIndependent (t : ℝ) :
    LinearIndependent ℝ (exampleCurveFrame t).col := by
  rw [linearIndependent_unique_iff]; intro h; simpa [exampleCurveFrame] using congrFun h 0
/-- The curve `t ↦ span{(1, t)}` in `Gr(1, 2)`. -/
noncomputable def exampleCurve (t : ℝ) : Grassmannian ℝ 1 (Fin 2 → ℝ) :=
  frameGrassmann (exampleCurveFrame t) (exampleCurveFrame_linearIndependent t)
private theorem hasDerivAt_exampleCurveFrame (t : ℝ) :
    HasDerivAt exampleCurveFrame (Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_matrix_iff]; intro i _
  fin_cases i
  · exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  · exact (hasDerivAt_id t).hasDerivWithinAt
theorem isDifferentiableGrassmannCurve_exampleCurve (t : ℝ) :
    IsDifferentiableGrassmannCurve exampleCurve Set.univ t :=
  isDifferentiableGrassmannCurve_of_frame (Set.mem_univ t)
    (fun _ _ ↦ frameGrassmann_submodule _ _) (fun s _ ↦ exampleCurveFrame_linearIndependent s)
    (hasDerivAt_exampleCurveFrame t).differentiableAt.differentiableWithinAt
/-- The curve `(1, t)` in `Gr(1, 2)` has Grassmannian rank `1` everywhere. -/
theorem grassmannCurveRank_exampleCurve (t : ℝ) :
    grassmannCurveRank exampleCurve Set.univ t = 1 := by
  let A' : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1
  have hadd := rank_frameGrassmann_add_eq (ℓ := exampleCurve) (Set.mem_univ t)
    uniqueDiffWithinAt_univ (fun _ _ ↦ frameGrassmann_submodule _ _)
    (fun s _ ↦ exampleCurveFrame_linearIndependent s)
    (hasDerivAt_exampleCurveFrame t).hasDerivWithinAt
  have hrank : (Matrix.fromCols (exampleCurveFrame t) A').rank = 2 := by
    rw [← Matrix.rank_reindex (Equiv.refl (Fin 2)) finSumFinEquiv,
      Matrix.rank_of_det_ne_zero (by
        rw [Matrix.det_fin_two]; simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
          show (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 by decide,
          show (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 by decide,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, exampleCurveFrame_apply, A',
          Matrix.of_apply]; norm_num), Fintype.card_fin]
  change grassmannCurveRank exampleCurve univ t + 1 =
    (Matrix.fromCols (exampleCurveFrame t) A').rank at hadd; omega
/-- The curve `(1, t)` in `Gr(1, 2)` is half-Grassmannian fanning everywhere. -/
theorem isFanningHalf_exampleCurve (t : ℝ) : IsFanningHalf exampleCurve Set.univ t :=
  ⟨isDifferentiableGrassmannCurve_exampleCurve t, grassmannCurveRank_exampleCurve t⟩
/-- The frame `(1, t)` is divisible-Grassmannian fanning for `d = 2` everywhere. -/
theorem isFanningDivisible_exampleCurve (t : ℝ) :
    IsFanningDivisible exampleCurveFrame Set.univ 2 t := by
  rw [isFanningDivisible_iff_det_ne_zero_reindex (by norm_num : (2 : ℕ) = 2 * 1),
    Matrix.det_fin_two]
  have hd0 : iteratedDeriv 0 (fun s ↦ (exampleCurveFrame s).col 0) t = ![1, t] := by
    ext i; fin_cases i <;> simp [exampleCurveFrame]
  have hd1 : iteratedDeriv 1 (fun s ↦ (exampleCurveFrame s).col 0) t = ![0, 1] := by
    rw [iteratedDeriv_one]; exact (hasDerivAt_pi.2 fun i ↦ by
      fin_cases i; exacts [hasDerivAt_const t (1 : ℝ), hasDerivAt_id t]).deriv
  dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_apply]
  rw [show (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 1 = 2))).symm 0 = (0, 0) by decide,
    show (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 1 = 2))).symm 1 = (1, 0) by decide]
  simp only [jetProlongMatrix_apply, iteratedDerivWithin_univ, Fin.val_zero, Fin.val_one,
    Equiv.refl_symm, Equiv.refl_apply]; rw [hd0, hd1]; norm_num
end NonVacuityWitness

end Papers.arxiv_1510_02762
