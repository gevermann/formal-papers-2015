module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Landsberg and Giorgio Ottaviani,
   "New Lower Bounds for the Border Rank of Matrix Multiplication", toc-v011a011, DOI:
   https://doi.org/10.4086/toc.2015.v011a011. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v011a011.MatrixMultiplication
public import Papers.toc_v011a011.RepTheory
public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Representation-theoretic analysis of the Koszul kernel (Section 4)

This module formalizes Section 4 of J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the
Border Rank of Matrix Multiplication* (Theory of Computing, 2015,
`doi:10.4086/toc.2015.v011a011`):

## Main definitions

* `Papers.toc_v011a011.domRep`, `Papers.toc_v011a011.codRep`, and
  `Papers.toc_v011a011.psiRepMap`: the $\mathrm{GL}(M) \times \mathrm{GL}(U)$-equivariant
  Koszul map $\psi_p : \Lambda^p(M \otimes U) \otimes U \to M^* \otimes \Lambda^{p+1}(M \otimes U)$.
* `Papers.toc_v011a011.addFirstRowBox`, `addFirstRowPartition`, and `kernelPartitions`:
  the partitions $\pi = (m, \nu_1, \dots, \nu_{n-1}) \vdash p$ and $\pi + (1)$ indexing the
  kernel summands in Lemma 4.2.

## Main results

* `Papers.toc_v011a011.lemma_4_2` and `Papers.toc_v011a011.lemma_4_2_finrank_ker`:
  **Lemma 4.2**, showing that $\ker (M_{\langle m, n, l \rangle})_A^{\wedge p}$ contains
  $\bigoplus_{\pi} S_{\pi'} M \otimes S_{\pi + (1)} U \otimes L$.
-/

public section

open scoped TensorProduct BigOperators DirectSum Matrix
open TauCeti

namespace Papers.toc_v011a011

section RepHelpers

private theorem tmul_ne_zero {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {v₁ : V₁} {v₂ : V₂} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    v₁ ⊗ₜ[ℂ] v₂ ≠ 0 := by
  intro h0
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ V₁, f v₁ ≠ 0 := by
    by_contra! H; exact h₁ ((Module.forall_dual_apply_eq_zero_iff ℂ v₁).mp H)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℂ V₂, g v₂ ≠ 0 := by
    by_contra! H; exact h₂ ((Module.forall_dual_apply_eq_zero_iff ℂ v₂).mp H)
  have hval : TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b ↦ f a * g b)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])) (v₁ ⊗ₜ[ℂ] v₂) =
      f v₁ * g v₂ := rfl
  rw [h0, map_zero] at hval; exact mul_ne_zero hf hg hval.symm

/-- The external tensor product of two finite-dimensional irreducible complex representations is
irreducible. -/
theorem isIrreducible_extTprod {G₁ G₂ V₁ V₂ : Type*} [Monoid G₁] [Monoid G₂]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G₁ V₁} {ρ₂ : Representation ℂ G₂ V₂}
    (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible) :
    (extTprod ρ₁ ρ₂).IsIrreducible := by
  have : Nontrivial V₁ := h₁.nontrivial
  have : Nontrivial V₂ := h₂.nontrivial
  obtain ⟨v₁0, hv₁0⟩ := exists_ne (0 : V₁)
  obtain ⟨v₂0, hv₂0⟩ := exists_ne (0 : V₂)
  have : Nontrivial (V₁ ⊗[ℂ] V₂) :=
    ⟨⟨v₁0 ⊗ₜ[ℂ] v₂0, 0, tmul_ne_zero hv₁0 hv₂0⟩⟩
  refine ⟨fun P ↦ ?_⟩
  by_cases hP : P = ⊥
  · exact Or.inl hP
  · right
    obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦
      hP (Subrepresentation.toSubmodule_injective h)
    have hP_left : ∀ g₁ : G₁, ∀ w ∈ P.toSubmodule, (ρ₁ g₁).rTensor V₂ w ∈ P.toSubmodule := by
      intro g₁ w hw
      have hact : extTprod ρ₁ ρ₂ (g₁, 1) w = (ρ₁ g₁).rTensor V₂ w := by
        refine TensorProduct.inductionOn w (fun a b ↦ ?_) (fun x y hx hy ↦ by
          rw [map_add, map_add, hx, hy])
        simp
      rw [← hact]
      exact P.apply_mem_toSubmodule (g₁, 1) hw
    obtain ⟨m, hm0, hmP⟩ :=
      Representation.exists_ne_zero_forall_tmul_mem ρ₁ h₁ hP_left hzP hz0
    let Q : Subrepresentation ρ₂ :=
      { toSubmodule :=
          { carrier := {w : V₂ | ∀ v₁ : V₁, v₁ ⊗ₜ[ℂ] w ∈ P.toSubmodule}
            add_mem' := fun {w₁ w₂} hw₁ hw₂ v₁ ↦ by
              rw [TensorProduct.tmul_add]; exact P.toSubmodule.add_mem (hw₁ v₁) (hw₂ v₁)
            zero_mem' := fun v₁ ↦ by simp
            smul_mem' := fun c w hw v₁ ↦ by
              rw [TensorProduct.tmul_smul]; exact P.toSubmodule.smul_mem c (hw v₁) }
        apply_mem_toSubmodule := fun g₂ w hw v₁ ↦ by
          have hact : extTprod ρ₁ ρ₂ (1, g₂) (v₁ ⊗ₜ[ℂ] w) = v₁ ⊗ₜ[ℂ] ρ₂ g₂ w := by
            simp
          rw [← hact]
          exact P.apply_mem_toSubmodule (1, g₂) (hw v₁) }
    have hQ_ne : Q ≠ ⊥ := by
      intro hQ
      have hm_mem : m ∈ Q.toSubmodule := hmP
      rw [hQ, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm_mem
      exact hm0 hm_mem
    have hQ_top : Q = ⊤ := (eq_bot_or_eq_top Q).resolve_left hQ_ne
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun w _ ↦ ?_)
    refine TensorProduct.inductionOn w (fun v₁ v₂ ↦ ?_)
      (fun x y hx hy ↦ P.toSubmodule.add_mem hx hy)
    have hv₂ : v₂ ∈ Q.toSubmodule := by rw [hQ_top]; trivial
    exact hv₂ v₁

/-- Bi-weight space of a `GL m ℂ × GL n ℂ`-representation for a pair of integer weights `(a, b)`. -/
def biWeightSpace {m n : ℕ} {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W)
    (a : Fin m → ℤ) (b : Fin n → ℤ) : Submodule ℂ W where
  carrier := {w | (∀ s : Fin m → ℂˣ, ρ (diagGL s, 1) w = ((weightChar ℂ a s : ℂˣ) : ℂ) • w) ∧
    (∀ t : Fin n → ℂˣ, ρ (1, diagGL t) w = ((weightChar ℂ b t : ℂˣ) : ℂ) • w)}
  add_mem' := fun ⟨u1, u2⟩ ⟨v1, v2⟩ ↦ ⟨fun s ↦ by rw [LinearMap.map_add, u1 s, v1 s, smul_add],
    fun t ↦ by rw [LinearMap.map_add, u2 t, v2 t, smul_add]⟩
  zero_mem' := ⟨fun _ ↦ by rw [LinearMap.map_zero, smul_zero],
    fun _ ↦ by rw [LinearMap.map_zero, smul_zero]⟩
  smul_mem' := fun _ _ ⟨hw1, hw2⟩ ↦ ⟨fun s ↦ by rw [LinearMap.map_smul, hw1 s, smul_comm],
    fun t ↦ by rw [LinearMap.map_smul, hw2 t, smul_comm]⟩

/-- Membership in `biWeightSpace ρ a b`. -/
theorem mem_biWeightSpace_iff {m n : ℕ} {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W) (a : Fin m → ℤ) (b : Fin n → ℤ) (w : W) :
    w ∈ biWeightSpace ρ a b ↔
      (∀ s : Fin m → ℂˣ, ρ (diagGL s, 1) w = ((weightChar ℂ a s : ℂˣ) : ℂ) • w) ∧
      (∀ t : Fin n → ℂˣ, ρ (1, diagGL t) w = ((weightChar ℂ b t : ℂˣ) : ℂ) • w) :=
  Iff.rfl

/-- An intertwining map of `GL m ℂ × GL n ℂ`-representations preserves bi-weight spaces. -/
theorem map_biWeightSpace_le {m n : ℕ} {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) V}
    {σ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    (f : Representation.IntertwiningMap ρ σ) (a : Fin m → ℤ) (b : Fin n → ℤ) :
    (biWeightSpace ρ a b).map f.toLinearMap ≤ biWeightSpace σ a b := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, mem_biWeightSpace_iff] at hv
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · have h := LinearMap.congr_fun (f.isIntertwining' (diagGL s, 1)) v
    change f.toLinearMap (ρ (diagGL s, 1) v) = σ (diagGL s, 1) (f.toLinearMap v) at h
    rw [← h, hv.1 s, LinearMap.map_smul]
  · have h := LinearMap.congr_fun (f.isIntertwining' (1, diagGL t)) v
    change f.toLinearMap (ρ (1, diagGL t) v) = σ (1, diagGL t) (f.toLinearMap v) at h
    rw [← h, hv.2 t, LinearMap.map_smul]

/-- An equivalence of `GL m ℂ × GL n ℂ`-representations matches bi-weight spaces. -/
theorem equiv_map_biWeightSpace {m n : ℕ} {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) V}
    {σ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    (e : ρ.Equiv σ) (a : Fin m → ℤ) (b : Fin n → ℤ) :
    (biWeightSpace ρ a b).map e.toLinearEquiv.toLinearMap = biWeightSpace σ a b :=
  le_antisymm (map_biWeightSpace_le e.toIntertwiningMap a b) fun w hw ↦
    ⟨e.symm w, map_biWeightSpace_le e.symm.toIntertwiningMap a b ⟨w, hw, rfl⟩,
      e.apply_symm_apply w⟩

private theorem tensor_eq_zero_of_forall_lid_rTensor_eq_zero {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (z : V₁ ⊗[ℂ] V₂)
    (h : ∀ f : Module.Dual ℂ V₁, TensorProduct.lid ℂ V₂ (f.rTensor V₂ z) = 0) : z = 0 := by
  let b₁ := Module.Basis.ofVectorSpace ℂ V₁
  let b₂ := Module.Basis.ofVectorSpace ℂ V₂
  apply (b₁.tensorProduct b₂).repr.injective
  rw [map_zero]; ext ⟨i, j⟩
  have hcoord : ∀ w : V₁ ⊗[ℂ] V₂, (b₁.tensorProduct b₂).repr w (i, j) =
      b₂.repr (TensorProduct.lid ℂ V₂ ((b₁.coord i).rTensor V₂ w)) j := fun w ↦
    TensorProduct.inductionOn w
      (fun a v ↦ by simp [Module.Basis.tensorProduct_repr_tmul_apply, mul_comm])
      (fun x y hx hy ↦ by simp [map_add, hx, hy])
  rw [hcoord, h (b₁.coord i), map_zero, Finsupp.zero_apply, Finsupp.zero_apply]

/-- The `GL m ℂ` weights of `extTprod ρ₁ ρ₂` (for nontrivial `V₂`) are precisely the weights of
`ρ₁`. -/
private theorem weightSpace_extTprod_inl_eq_bot_iff {m n : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [Nontrivial V₂]
    (ρ₁ : Representation ℂ (GL (Fin m) ℂ) V₁) (ρ₂ : Representation ℂ (GL (Fin n) ℂ) V₂)
    (l : Fin m → ℤ) :
    weightSpace ((extTprod ρ₁ ρ₂).comp (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) l = ⊥ ↔
      weightSpace ρ₁ l = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨w, hw⟩ := exists_ne (0 : V₂)
    have hmem : v ⊗ₜ[ℂ] w ∈
        weightSpace ((extTprod ρ₁ ρ₂).comp (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) l := by
      rw [mem_weightSpace_iff]
      intro s
      simp [apply_of_mem_weightSpace hv s, ← TensorProduct.smul_tmul']
    rw [h, Submodule.mem_bot] at hmem
    by_contra hv0
    exact tmul_ne_zero hv0 hw hmem
  · intro h
    rw [Submodule.eq_bot_iff]
    intro z hz
    by_contra hz0
    -- Contract the right factor with `g : Dual ℂ V₂` to get a nonzero vector in `V₁`.
    have hex : ∃ g : Module.Dual ℂ V₂, TensorProduct.rid ℂ V₁ (g.lTensor V₁ z) ≠ 0 := by
      by_contra! H
      have hcomm : (TensorProduct.comm ℂ V₁ V₂) z = 0 :=
        tensor_eq_zero_of_forall_lid_rTensor_eq_zero _ fun g ↦ by
          have hmatch : TensorProduct.lid ℂ V₁ (g.rTensor V₁ ((TensorProduct.comm ℂ V₁ V₂) z)) =
              TensorProduct.rid ℂ V₁ (g.lTensor V₁ z) := by
            refine TensorProduct.inductionOn z (fun a b ↦ by simp)
              (fun x y hx hy ↦ by simp [map_add, hx, hy])
          rw [hmatch]
          exact H g
      exact hz0 (by have := congrArg (TensorProduct.comm ℂ V₁ V₂).symm hcomm; simpa using this)
    obtain ⟨g, hg⟩ := hex
    have hmem : TensorProduct.rid ℂ V₁ (g.lTensor V₁ z) ∈ weightSpace ρ₁ l := by
      rw [mem_weightSpace_iff]
      intro s
      have hcomm_s : ∀ w : V₁ ⊗[ℂ] V₂,
          ρ₁ (diagGL s) (TensorProduct.rid ℂ V₁ (g.lTensor V₁ w)) =
            TensorProduct.rid ℂ V₁ (g.lTensor V₁ (extTprod ρ₁ ρ₂ (diagGL s, 1) w)) := by
        intro w
        refine TensorProduct.inductionOn w (fun a b ↦ by simp)
          (fun x y hx hy ↦ by simp [map_add, hx, hy])
      have hzs : extTprod ρ₁ ρ₂ (diagGL s, 1) z = ((weightChar ℂ l s : ℂˣ) : ℂ) • z :=
        apply_of_mem_weightSpace hz s
      rw [hcomm_s, hzs, map_smul, map_smul]
    rw [h, Submodule.mem_bot] at hmem
    exact hg hmem

/-- The `GL n ℂ` weights of `extTprod ρ₁ ρ₂` (for nontrivial `V₁`) are precisely the weights of
`ρ₂`. -/
private theorem weightSpace_extTprod_inr_eq_bot_iff {m n : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [Nontrivial V₁]
    (ρ₁ : Representation ℂ (GL (Fin m) ℂ) V₁) (ρ₂ : Representation ℂ (GL (Fin n) ℂ) V₂)
    (l : Fin n → ℤ) :
    weightSpace ((extTprod ρ₁ ρ₂).comp (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))) l = ⊥ ↔
      weightSpace ρ₂ l = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
    have hmem : v ⊗ₜ[ℂ] w ∈
        weightSpace ((extTprod ρ₁ ρ₂).comp (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))) l := by
      rw [mem_weightSpace_iff]
      intro t
      simp [apply_of_mem_weightSpace hw t, TensorProduct.tmul_smul]
    rw [h, Submodule.mem_bot] at hmem
    by_contra hw0
    exact tmul_ne_zero hv hw0 hmem
  · intro h
    rw [Submodule.eq_bot_iff]
    intro z hz
    by_contra hz0
    have hex : ∃ f : Module.Dual ℂ V₁, TensorProduct.lid ℂ V₂ (f.rTensor V₂ z) ≠ 0 := by
      by_contra! H
      exact hz0 (tensor_eq_zero_of_forall_lid_rTensor_eq_zero z H)
    obtain ⟨f, hf⟩ := hex
    have hmem : TensorProduct.lid ℂ V₂ (f.rTensor V₂ z) ∈ weightSpace ρ₂ l := by
      rw [mem_weightSpace_iff]
      intro t
      have hcomm_t : ∀ w : V₁ ⊗[ℂ] V₂,
          ρ₂ (diagGL t) (TensorProduct.lid ℂ V₂ (f.rTensor V₂ w)) =
            TensorProduct.lid ℂ V₂ (f.rTensor V₂ (extTprod ρ₁ ρ₂ (1, diagGL t) w)) := by
        intro w
        refine TensorProduct.inductionOn w (fun a b ↦ by simp)
          (fun x y hx hy ↦ by simp [map_add, hx, hy])
      have hzt : extTprod ρ₁ ρ₂ (1, diagGL t) z = ((weightChar ℂ l t : ℂˣ) : ℂ) • z :=
        apply_of_mem_weightSpace hz t
      rw [hcomm_t, hzt, map_smul, map_smul]
    rw [h, Submodule.mem_bot] at hmem
    exact hf hmem

/-- Two nonzero external tensor products of Weyl modules `S_{ν₁} M ⊗ S_{μ₁} U` and
`S_{ν₂} M ⊗ S_{μ₂} U` are equivalent only if `ν₁ = ν₂` and `μ₁ = μ₂`. -/
theorem eq_of_equiv_extTprod_weylRepOfShape {m n : ℕ} {ν₁ ν₂ μ₁ μ₂ : YoungDiagram}
    (hν₁ : ν₁.colLen 0 ≤ m) (hμ₁ : μ₁.colLen 0 ≤ n)
    (hν₂ : ν₂.colLen 0 ≤ m) (hμ₂ : μ₂.colLen 0 ≤ n)
    (e : (extTprod (weylRepOfShape ℂ m ν₁) (weylRepOfShape ℂ n μ₁)).Equiv
      (extTprod (weylRepOfShape ℂ m ν₂) (weylRepOfShape ℂ n μ₂))) :
    ν₁ = ν₂ ∧ μ₁ = μ₂ := by
  have : Nontrivial (weylModuleOfShape ℂ m ν₁).toSubmodule :=
    ((isIrreducible_weylRepOfShape_iff ν₁).mpr hν₁).nontrivial
  have : Nontrivial (weylModuleOfShape ℂ n μ₁).toSubmodule :=
    ((isIrreducible_weylRepOfShape_iff μ₁).mpr hμ₁).nontrivial
  have : Nontrivial (weylModuleOfShape ℂ m ν₂).toSubmodule :=
    ((isIrreducible_weylRepOfShape_iff ν₂).mpr hν₂).nontrivial
  have : Nontrivial (weylModuleOfShape ℂ n μ₂).toSubmodule :=
    ((isIrreducible_weylRepOfShape_iff μ₂).mpr hμ₂).nontrivial
  let ρ₁L : Representation ℂ (GL (Fin m) ℂ) _ :=
    (extTprod (weylRepOfShape ℂ m ν₁) (weylRepOfShape ℂ n μ₁)).comp
      (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))
  let ρ₂L : Representation ℂ (GL (Fin m) ℂ) _ :=
    (extTprod (weylRepOfShape ℂ m ν₂) (weylRepOfShape ℂ n μ₂)).comp
      (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))
  let ρ₁R : Representation ℂ (GL (Fin n) ℂ) _ :=
    (extTprod (weylRepOfShape ℂ m ν₁) (weylRepOfShape ℂ n μ₁)).comp
      (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))
  let ρ₂R : Representation ℂ (GL (Fin n) ℂ) _ :=
    (extTprod (weylRepOfShape ℂ m ν₂) (weylRepOfShape ℂ n μ₂)).comp
      (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))
  let eL : ρ₁L.Equiv ρ₂L :=
    Representation.Equiv.mk e.toLinearEquiv fun g ↦ e.isIntertwining' (g, 1)
  let eR : ρ₁R.Equiv ρ₂R :=
    Representation.Equiv.mk e.toLinearEquiv fun g ↦ e.isIntertwining' (1, g)
  have hwtL : (weightOfShape m ν₁).1 = (weightOfShape m ν₂).1 :=
    eL.eq_of_forall_sum_filter_lt_le
      ((weightSpace_extTprod_inl_eq_bot_iff _ _ _).not.mpr
        (weightSpace_weylRepOfShape_weightOfShape_ne_bot hν₁))
      (fun l hl ↦ sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot
        ((weightSpace_extTprod_inl_eq_bot_iff _ _ _).not.mp hl))
      ((weightSpace_extTprod_inl_eq_bot_iff _ _ _).not.mpr
        (weightSpace_weylRepOfShape_weightOfShape_ne_bot hν₂))
      (fun l hl ↦ sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot
        ((weightSpace_extTprod_inl_eq_bot_iff _ _ _).not.mp hl))
  have hwtR : (weightOfShape n μ₁).1 = (weightOfShape n μ₂).1 :=
    eR.eq_of_forall_sum_filter_lt_le
      ((weightSpace_extTprod_inr_eq_bot_iff _ _ _).not.mpr
        (weightSpace_weylRepOfShape_weightOfShape_ne_bot hμ₁))
      (fun l hl ↦ sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot
        ((weightSpace_extTprod_inr_eq_bot_iff _ _ _).not.mp hl))
      ((weightSpace_extTprod_inr_eq_bot_iff _ _ _).not.mpr
        (weightSpace_weylRepOfShape_weightOfShape_ne_bot hμ₂))
      (fun l hl ↦ sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot
        ((weightSpace_extTprod_inr_eq_bot_iff _ _ _).not.mp hl))
  constructor
  · have hrow : ∀ i, ν₁.rowLen i = ν₂.rowLen i := fun i ↦ by
      by_cases hi : i < m
      · have h := congrFun hwtL ⟨i, hi⟩
        simp only [weightOfShape_apply] at h
        exact Int.ofNat.inj h
      · have h1 : ν₁.rowLen i = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          hi (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)) hν₁)
        have h2 : ν₂.rowLen i = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          hi (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)) hν₂)
        rw [h1, h2]
    refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, hrow i]
  · have hrow : ∀ i, μ₁.rowLen i = μ₂.rowLen i := fun i ↦ by
      by_cases hi : i < n
      · have h := congrFun hwtR ⟨i, hi⟩
        simp only [weightOfShape_apply] at h
        exact Int.ofNat.inj h
      · have h1 : μ₁.rowLen i = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          hi (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)) hμ₁)
        have h2 : μ₂.rowLen i = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          hi (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)) hμ₂)
        rw [h1, h2]
    refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, hrow i]

/-- A subrepresentation of a finite semisimple direct sum of pairwise non-isomorphic finite-
dimensional irreducibles is the direct sum of the summands it contains. -/
theorem subrep_eq_iSup_of_pairwise_not_equiv {G ι : Type*} [Monoid G] [Finite ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    {τ : ∀ i, Representation ℂ G (V i)}
    (hirr : ∀ i, (τ i).IsIrreducible)
    (hneq : ∀ i j, i ≠ j → IsEmpty ((τ i).Equiv (τ j)))
    (hss : (Representation.directSum τ).IsSemisimpleRepresentation)
    (K : Subrepresentation (Representation.directSum τ)) :
    K.toSubmodule =
      ⨆ (i : ι) (_ : ∀ v : V i, DirectSum.lof ℂ ι V i v ∈ K.toSubmodule),
        LinearMap.range (DirectSum.lof ℂ ι V i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hinv : ∀ g : G,
      (⨆ (i : ι) (_ : ∀ v : V i, DirectSum.lof ℂ ι V i v ∈ K.toSubmodule),
        LinearMap.range (DirectSum.lof ℂ ι V i)).map (Representation.directSum τ g) ≤
      ⨆ (i : ι) (_ : ∀ v : V i, DirectSum.lof ℂ ι V i v ∈ K.toSubmodule),
        LinearMap.range (DirectSum.lof ℂ ι V i) := by
    intro g
    simp only [Submodule.map_iSup]
    refine iSup₂_le fun i hiS ↦ ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS ⟨τ i g v, ?_⟩)
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp
  let K₀ : Subrepresentation (Representation.directSum τ) :=
    { toSubmodule := ⨆ (i : ι) (_ : ∀ v : V i, DirectSum.lof ℂ ι V i v ∈ K.toSubmodule),
        LinearMap.range (DirectSum.lof ℂ ι V i)
      apply_mem_toSubmodule := fun g w hw ↦ hinv g ⟨w, hw, rfl⟩ }
  have hle : K₀ ≤ K := by
    change K₀.toSubmodule ≤ K.toSubmodule
    refine iSup₂_le fun i hiS ↦ ?_
    rintro _ ⟨v, rfl⟩
    exact hiS v
  -- If `K₀ < K`, semisimplicity gives a nonzero subrepresentation `C ≤ K` disjoint from `K₀`,
  -- hence an irreducible subrepresentation `W ≤ K` disjoint from `K₀`.
  suffices hge : K ≤ K₀ from le_antisymm hge hle
  by_contra hnot
  obtain ⟨K₀', hK₀'⟩ := hss.exists_isCompl K₀
  let C : Subrepresentation (Representation.directSum τ) := K ⊓ K₀'
  have hC_ne : C ≠ ⊥ := by
    intro hC
    apply hnot
    intro x hx
    have htop : x ∈ (K₀ ⊔ K₀').toSubmodule := by rw [hK₀'.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp htop
    have hzK : z ∈ K.toSubmodule := by
      have : z = (y + z) - y := by abel
      rw [this]
      exact K.toSubmodule.sub_mem hx (hle hy)
    have hzC : z ∈ C.toSubmodule := ⟨hzK, hz⟩
    rw [hC, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hzC
    simpa [hzC] using hy
  obtain ⟨W, hWC, hWatom⟩ := Representation.exists_isAtom_le hC_ne
  have hWirr : W.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_toRepresentation_of_isAtom hWatom
  have hWne : W ≠ ⊥ := hWatom.1
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦
    hWne (Subrepresentation.toSubmodule_injective h)
  -- Some coordinate `j` of `w` is nonzero.
  have hex_j : ∃ j : ι, w j ≠ 0 := by
    by_contra! H
    exact hw0 (DFinsupp.ext H)
  obtain ⟨j, hjw⟩ := hex_j
  -- Define the `j`-th projection `π_j : W → τ j`.
  let proj (i : ι) : Representation.IntertwiningMap W.toRepresentation (τ i) :=
    ((DirectSum.component ℂ ι V i).comp W.toSubmodule.subtype).intertwiningMap_of_isIntertwiningMap
      W.toRepresentation (τ i) fun g ⟨x, hx⟩ ↦ rfl
  -- Any nonzero intertwining map between irreducibles is an equivalence.
  have equiv_of_ne_zero : ∀ (i : ι) (f : Representation.IntertwiningMap W.toRepresentation (τ i)),
      (∃ x, f x ≠ 0) → Nonempty (W.toRepresentation.Equiv (τ i)) := by
    intro i f ⟨x₀, hx₀⟩
    let kerSub : Subrepresentation W.toRepresentation :=
      { toSubmodule := LinearMap.ker f.toLinearMap
        apply_mem_toSubmodule := fun g v hv ↦ by
          rw [LinearMap.mem_ker] at hv ⊢
          have h := LinearMap.congr_fun (f.isIntertwining' g) v
          simp only [LinearMap.comp_apply] at h
          rw [h, hv, map_zero] }
    have hker : kerSub = ⊥ := (eq_bot_or_eq_top kerSub).resolve_right fun htop ↦ by
      have : x₀ ∈ kerSub.toSubmodule := by rw [htop]; trivial
      exact hx₀ this
    let ranSub : Subrepresentation (τ i) :=
      { toSubmodule := LinearMap.range f.toLinearMap
        apply_mem_toSubmodule := fun g _ hv ↦ by
          obtain ⟨v, rfl⟩ := hv
          exact ⟨W.toRepresentation g v, LinearMap.congr_fun (f.isIntertwining' g) v⟩ }
    have hran : ranSub = ⊤ := (eq_bot_or_eq_top ranSub).resolve_left fun hbot ↦ by
      have : f x₀ ∈ ranSub.toSubmodule := ⟨x₀, rfl⟩
      rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at this
      exact hx₀ this
    have hinj : Function.Injective f.toLinearMap :=
      LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule hker)
    have hsurj : Function.Surjective f.toLinearMap :=
      LinearMap.range_eq_top.mp (congrArg Subrepresentation.toSubmodule hran)
    exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective f.toLinearMap ⟨hinj, hsurj⟩)
      fun g ↦ f.isIntertwining' g⟩
  obtain ⟨ej⟩ := equiv_of_ne_zero j (proj j) ⟨⟨w, hwW⟩, hjw⟩
  -- For `i ≠ j`, `proj i` MUST vanish, otherwise `τ j ≃ W ≃ τ i`.
  have hproj_zero : ∀ i : ι, i ≠ j → ∀ x : W.toSubmodule, (x : ⨁ k, V k) i = 0 := by
    intro i hij x
    by_contra hxi
    obtain ⟨ei⟩ := equiv_of_ne_zero i (proj i) ⟨x, hxi⟩
    exact (hneq j i hij.symm).elim (ej.symm.trans ei)
  -- Therefore `W.toSubmodule ≤ range (DirectSum.lof j)`.
  have hW_le_j : W.toSubmodule ≤ LinearMap.range (DirectSum.lof ℂ ι V j) := by
    intro x hx
    refine ⟨x j, ?_⟩
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hi, hproj_zero i hi ⟨x, hx⟩]
  -- Since `proj j` is surjective, `range (DirectSum.lof j) ≤ W.toSubmodule` too!
  have hj_in_S : ∀ v : V j, DirectSum.lof ℂ ι V j v ∈ K.toSubmodule := fun v ↦ by
    have hsurj : Function.Surjective (proj j) := by
      have hne : ∃ x, proj j x ≠ 0 := ⟨⟨w, hwW⟩, hjw⟩
      let ranSub : Subrepresentation (τ j) :=
        { toSubmodule := LinearMap.range (proj j).toLinearMap
          apply_mem_toSubmodule := fun g _ hv ↦ by
            obtain ⟨x, rfl⟩ := hv
            exact ⟨W.toRepresentation g x, LinearMap.congr_fun ((proj j).isIntertwining' g) x⟩ }
      have hran : ranSub = ⊤ := (eq_bot_or_eq_top ranSub).resolve_left fun hbot ↦ by
        obtain ⟨x, hx⟩ := hne
        have : proj j x ∈ ranSub.toSubmodule := ⟨x, rfl⟩
        rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at this
        exact hx this
      exact LinearMap.range_eq_top.mp (congrArg Subrepresentation.toSubmodule hran)
    obtain ⟨⟨x, hxW⟩, hxv⟩ := hsurj v
    have hxeq : DirectSum.lof ℂ ι V j v = x := by
      ext i
      by_cases hi : i = j
      · subst hi
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        exact hxv.symm
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hi, hproj_zero i hi ⟨x, hxW⟩]
    rw [hxeq]
    exact (hWC.trans inf_le_left) hxW
  -- Contradiction: `w ∈ W ≤ K₀` and `w ∈ W ≤ C ≤ K₀'`, so `w = 0`.
  have hwK₀ : w ∈ K₀.toSubmodule := by
    have ⟨v, hv⟩ := hW_le_j hwW
    rw [← hv]
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj_in_S ⟨v, rfl⟩)
  have hwK₀' : w ∈ K₀'.toSubmodule := (hWC.trans inf_le_right) hwW
  have hw_bot : w ∈ (K₀ ⊓ K₀').toSubmodule := ⟨hwK₀, hwK₀'⟩
  rw [hK₀'.inf_eq_bot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hw_bot
  exact hw0 hw_bot

/-- A multivariate complex polynomial vanishing on all tuples of nonzero complex numbers is zero. -/
private theorem mvPolynomial_eq_zero_of_forall_eval_units {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ t : Fin n → ℂˣ, MvPolynomial.eval (fun i ↦ (t i : ℂ)) p = 0) :
    p = 0 := by
  let q : MvPolynomial (Fin n) ℂ := p * ∏ i : Fin n, MvPolynomial.X i
  have hq0 : q = 0 := MvPolynomial.funext fun x ↦ by
    by_cases hx : ∃ i : Fin n, x i = 0
    · obtain ⟨i, hi⟩ := hx
      simp only [q, map_mul, map_prod, map_zero, MvPolynomial.eval_X,
        Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    · push Not at hx
      let t : Fin n → ℂˣ := fun i ↦ Units.mk0 (x i) (hx i)
      have hxt : (fun i ↦ (t i : ℂ)) = x := funext fun i ↦ rfl
      simp [q, ← hxt, hp t]
  have hprod_ne : (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i
  exact (mul_eq_zero.mp hq0).resolve_right hprod_ne

/-- **Weight-space dimension of a Weyl module**: for a Young diagram `μ` and a nonnegative weight
`c : Fin n → ℕ` with `∑ i, c i = μ.card`, the `c`-weight space of `weylRepOfShape ℂ n μ` has
dimension equal to the number of bounded semistandard Young tableaux of shape `μ` and weight `c`. -/
theorem finrank_weightSpace_weylRepOfShape (n : ℕ) (μ : YoungDiagram) (c : Fin n → ℕ)
    (hc : ∑ i, c i = μ.card) :
    Module.finrank ℂ
        (weightSpace (W := (weylModuleOfShape ℂ n μ).toSubmodule)
          (weylRepOfShape ℂ n μ) (fun i ↦ (c i : ℤ))) =
      Nat.card {T : BoundedSSYT n μ // ⇑(BoundedSSYT.weight T) = c} := by
  classical
  let W := (weylModuleOfShape ℂ n μ).toSubmodule
  let ρ := weylRepOfShape ℂ n μ
  let A : Finset (Fin n → ℕ) := Finset.piAntidiag Finset.univ μ.card
  let toInt : (Fin n → ℕ) → (Fin n → ℤ) := fun d i ↦ (d i : ℤ)
  have htoInt_inj : Function.Injective toInt := fun d₁ d₂ h ↦
    funext fun i ↦ Int.ofNat.inj (congrFun h i)
  -- Every nonzero weight space has weight in `toInt '' A`.
  have hsupp : ∀ l : Fin n → ℤ, weightSpace (W := W) ρ l ≠ ⊥ → ∃ d ∈ A, toInt d = l := by
    intro l hl
    obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_weightSpace_weylRepOfShape_ne_bot hl
    refine ⟨fun i ↦ (l i).toNat, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · have h1 : (∑ i, ((l i).toNat : ℤ)) = μ.card := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnn i)
      exact Int.ofNat.inj (by simpa [Nat.cast_sum] using h1)
    · funext i; exact Int.toNat_of_nonneg (hnn i)
  -- Express `ρ.character (diagGL t)` as the sum of `finrank (W_d) * ∏ i, (t i)^(d i)`.
  let fam : A → Submodule ℂ W := fun d ↦ weightSpace (W := W) ρ (toInt d.1)
  have hinternal : DirectSum.IsInternal fam := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hfull := isInternal_weightSpace_weylRepOfShape ℂ n μ
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hfull
    refine ⟨hfull.1.comp (f := fun d : A ↦ toInt d.1)
      (fun d₁ d₂ h ↦ Subtype.ext (htoInt_inj h)), ?_⟩
    rw [← hfull.2]
    refine le_antisymm (iSup_le fun d ↦ le_iSup (fun l ↦ weightSpace (W := W) ρ l) (toInt d.1))
      (iSup_le fun l ↦ ?_)
    by_cases hl : weightSpace (W := W) ρ l = ⊥
    · rw [hl]; exact bot_le
    · obtain ⟨d, hdA, rfl⟩ := hsupp l hl
      exact le_iSup fam ⟨d, hdA⟩
  let e : (⨁ d : A, fam d) ≃ₗ[ℂ] W := LinearEquiv.ofBijective (DirectSum.coeLinearMap fam) hinternal
  let ePi : (∀ d : A, fam d) ≃ₗ[ℂ] W := (DirectSum.linearEquivFunOnFintype ℂ A _).symm.trans e
  have hchar_eq : ∀ t : Fin n → ℂˣ,
      ρ.character (diagGL t) =
        ∑ d ∈ A, (Module.finrank ℂ (weightSpace (W := W) ρ (toInt d)) : ℂ) *
          ∏ i : Fin n, (t i : ℂ) ^ (d i) := by
    intro t
    rw [Representation.character, ← LinearMap.trace_conj' (ρ (diagGL t)) ePi.symm]
    have hconj' : (ePi.symm.toLinearMap ∘ₗ ρ (diagGL t) ∘ₗ ePi.toLinearMap) =
        LinearMap.piMap (fun d : A ↦ ((weightChar ℂ (toInt d.1) t : ℂˣ) : ℂ) •
          (LinearMap.id : fam d →ₗ[ℂ] fam d)) := by
      apply LinearMap.ext
      intro f
      apply ePi.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      have hePi_apply : ∀ h : ∀ d : A, fam d, ePi h = ∑ d : A, (h d : W) := fun h ↦ by
        change DirectSum.coeLinearMap fam ((DirectSum.linearEquivFunOnFintype ℂ A _).symm h) = _
        conv_lhs =>
          rw [← DirectSum.sum_univ_of ((DirectSum.linearEquivFunOnFintype ℂ A _).symm h)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [DirectSum.coeLinearMap_of]
        exact congrArg Subtype.val
          (congrFun ((DirectSum.linearEquivFunOnFintype ℂ A _).apply_symm_apply h) d)
      rw [hePi_apply, hePi_apply, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simpa [LinearMap.coe_piMap, Pi.map_apply] using apply_of_mem_weightSpace (f d).2 t
    change LinearMap.trace ℂ _ (ePi.symm.toLinearMap ∘ₗ ρ (diagGL t) ∘ₗ ePi.toLinearMap) = _
    rw [hconj', LinearMap.trace_piMap]
    rw [← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
    congr 1
    simp [weightChar_apply, torusCharacter_def, toInt]
  -- Compare as polynomials in `MvPolynomial (Fin n) ℂ`.
  let P : MvPolynomial (Fin n) ℂ :=
    ∑ d ∈ A, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d)
      (Module.finrank ℂ (weightSpace (W := W) ρ (toInt d)) : ℂ)
  have hP_eq : P = TauCeti.diagramSchurPoly n ℂ μ := by
    rw [← sub_eq_zero]
    refine mvPolynomial_eq_zero_of_forall_eval_units _ fun t ↦ ?_
    rw [map_sub, sub_eq_zero, ← char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, hchar_eq]
    simp only [P, map_sum, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  have hcA : c ∈ A := Finset.mem_piAntidiag.mpr ⟨hc, fun _ _ ↦ Finset.mem_univ _⟩
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦
    q.coeff (Finsupp.equivFunOnFinite.symm c)) hP_eq
  have hlhs : P.coeff (Finsupp.equivFunOnFinite.symm c) =
      (Module.finrank ℂ (weightSpace (W := W) ρ (toInt c)) : ℂ) := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single c _ (fun h ↦ (h hcA).elim)]
    · simp
    · intro d _ hdc
      have hne : Finsupp.equivFunOnFinite.symm d ≠ Finsupp.equivFunOnFinite.symm c := fun h ↦
        hdc (Finsupp.equivFunOnFinite.symm.injective h)
      simp [hne]
  have hrhs : (TauCeti.diagramSchurPoly n ℂ μ).coeff (Finsupp.equivFunOnFinite.symm c) =
      (Nat.card {T : BoundedSSYT n μ // ⇑(BoundedSSYT.weight T) = c} : ℂ) := by
    rw [TauCeti.coeff_diagramSchurPoly, ← BoundedSSYT.card_weight_eq]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun T ↦ by
      rw [← DFunLike.coe_fn_eq]; rfl)
  rw [hlhs, hrhs] at hcoeff
  exact Nat.cast_injective hcoeff

end RepHelpers

section PsiRepAndLemma42

/-- Canonical coordinate equivalence `(Fin m → ℂ) ⊗ (Fin n → ℂ) ≃ₗ[ℂ] (Fin m × Fin n → ℂ)`. -/
noncomputable def muEquiv (m n : ℕ) :
    ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] (Fin m × Fin n → ℂ) :=
  ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))).equivFun

@[simp]
theorem muEquiv_tmul (m n : ℕ) (v : Fin m → ℂ) (u : Fin n → ℂ) (q : Fin m × Fin n) :
    muEquiv m n (v ⊗ₜ[ℂ] u) q = v q.1 * u q.2 := by
  rcases q with ⟨i, j⟩
  rw [muEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  simp [mul_comm]

/-- The domain representation $\Lambda^p(M \otimes U) \otimes U$ of
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def domRep (m n p : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ)
      (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) :=
  Representation.tprod ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p)
    ((stdRep ℂ n).comp (MonoidHom.snd (GL (Fin m) ℂ) (GL (Fin n) ℂ)) : Representation ℂ _ _)

/-- Action of `domRep m n p` on pure tensors `ω ⊗ₜ u`. -/
@[simp]
theorem domRep_apply_tmul (m n p : ℕ) (g : GL (Fin m) ℂ × GL (Fin n) ℂ)
    (ω : ⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) (u : Fin n → ℂ) :
    domRep m n p g (ω ⊗ₜ[ℂ] u) =
      (exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) g) ω) ⊗ₜ[ℂ] (stdRep ℂ n g.2 u) := by
  simp only [domRep, Representation.tprod_apply, Representation.exteriorPower_apply,
    TensorProduct.map_tmul]; rfl

/-- `domRep m n p` is bi-rational. -/
theorem isBiRationalRep_domRep (m n p : ℕ) : IsBiRationalRep (domRep m n p) :=
  ((IsBiRationalRep.extTprod_isBiRational (isPolynomialRep_stdRep (n := m)).isRationalRep
    (isPolynomialRep_stdRep (n := n)).isRationalRep).exteriorPower p).tprod
    (IsBiRationalRep.comp_snd (isPolynomialRep_stdRep (n := n)).isRationalRep)

/-- Character of `domRep m n p` factors as the character of $\Lambda^p(M \otimes U)$ times the
character of $U$. -/
theorem char_domRep (m n p : ℕ) (g : GL (Fin m) ℂ × GL (Fin n) ℂ) :
    (domRep m n p).character g =
      ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower p).character g *
        (stdRep ℂ n).character g.2 := by
  rw [domRep, Representation.char_tensor, Pi.mul_apply]; rfl

/-- The codomain representation $M^* \otimes \Lambda^{p+1}(M \otimes U)$ of
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def codRep (m n p : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ)
      (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
  Representation.tprod
    ((stdDualRep ℂ m).comp (MonoidHom.fst (GL (Fin m) ℂ) (GL (Fin n) ℂ)) : Representation ℂ _ _)
    ((extTprod (stdRep ℂ m) (stdRep ℂ n)).exteriorPower (p + 1))

/-- The $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-equivariant Koszul map
$\psi_p : \Lambda^p(M \otimes U) \otimes U \to M^* \otimes \Lambda^{p+1}(M \otimes U)$
(Section 3, eq. 3.2 and Section 4). -/
noncomputable def psiRepMap (m n p : ℕ) :
    (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) →ₗ[ℂ]
      (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
  TensorProduct.lift
    { toFun := fun ω ↦
        { toFun := fun u ↦
            ∑ i : Fin m, (Pi.basisFun ℂ (Fin m)).dualBasis i ⊗ₜ[ℂ]
              wedgeRight p ω (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u)
          map_add' := fun u₁ u₂ ↦ by
            simp only [TensorProduct.tmul_add, map_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [RingHom.id_apply, TensorProduct.tmul_smul, map_smul, Finset.smul_sum] }
      map_add' := fun ω₁ ω₂ ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun c ω ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, TensorProduct.tmul_smul, Finset.smul_sum] }

@[simp]
theorem psiRepMap_tmul (m n p : ℕ) (ω : ⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) (u : Fin n → ℂ) :
    psiRepMap m n p (ω ⊗ₜ[ℂ] u) =
      ∑ i : Fin m, (Pi.basisFun ℂ (Fin m)).dualBasis i ⊗ₜ[ℂ]
        wedgeRight p ω (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u) := by
  simp [psiRepMap]

/-- Canonical trace-element invariance: for any `g ∈ GL (Fin m) ℂ`,
`∑ i, (stdDualRep g (e_i^*)) ⊗ₜ (stdRep g (e_i)) = ∑ j, e_j^* ⊗ₜ e_j`. -/
private theorem sum_dualBasis_tmul_basisFun_invariant (m : ℕ) (g : GL (Fin m) ℂ) :
    (∑ i : Fin m, stdDualRep ℂ m g ((Pi.basisFun ℂ (Fin m)).dualBasis i) ⊗ₜ[ℂ]
        stdRep ℂ m g (Pi.basisFun ℂ (Fin m) i)) =
      ∑ j : Fin m, (Pi.basisFun ℂ (Fin m)).dualBasis j ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin m) j := by
  let b := Pi.basisFun ℂ (Fin m)
  have hdual : ∀ i : Fin m,
      stdDualRep ℂ m g (b.dualBasis i) =
        ∑ k : Fin m, ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k • b.dualBasis k := by
    intro i
    apply b.ext
    intro k
    rw [stdDualRep_apply, Module.Dual.transpose_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.dualBasis_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hmul : (((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ b k) =
        fun r ↦ ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) r k := by
      ext r; simp [b, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    change (b.dualBasis i) (((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *ᵥ b k) = _
    rw [hmul, Module.Basis.dualBasis_apply]
    rfl
  have hstd : ∀ i : Fin m,
      stdRep ℂ m g (b i) =
        ∑ j : Fin m, (g : Matrix (Fin m) (Fin m) ℂ) j i • b j := by
    intro i
    ext j
    simp [b, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply]
  change (∑ i : Fin m, stdDualRep ℂ m g (b.dualBasis i) ⊗ₜ[ℂ] stdRep ℂ m g (b i)) =
    ∑ j : Fin m, b.dualBasis j ⊗ₜ[ℂ] b j
  have hstep : (∑ i : Fin m, stdDualRep ℂ m g (b.dualBasis i) ⊗ₜ[ℂ] stdRep ℂ m g (b i)) =
      ∑ k : Fin m, ∑ j : Fin m,
        (∑ i : Fin m, (g : Matrix (Fin m) (Fin m) ℂ) j i *
          ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k) •
          (b.dualBasis k ⊗ₜ[ℂ] b j) := by
    trans ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m,
        ((g : Matrix (Fin m) (Fin m) ℂ) j i *
          ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k) •
          (b.dualBasis k ⊗ₜ[ℂ] b j)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdual i, hstd i, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul]
  rw [hstep]
  have hginv : (g : Matrix (Fin m) (Fin m) ℂ) *
      ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1 := by simp
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : ∀ j : Fin m,
      (∑ i : Fin m, (g : Matrix (Fin m) (Fin m) ℂ) j i *
        ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) i k) =
        if j = k then 1 else 0 := fun j ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hginv j) k
  simp_rw [hmul]
  rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · simp
  · intro j _ hjk; simp [hjk]

/-- `psiRepMap m n p` is `GL (Fin m) ℂ × GL (Fin n) ℂ`-equivariant. -/
theorem psiRepMap_isIntertwining (m n p : ℕ) :
    (domRep m n p).IsIntertwiningMap (codRep m n p) (psiRepMap m n p) := by
  refine ⟨fun ⟨g₁, g₂⟩ z ↦ ?_⟩
  refine TensorProduct.inductionOn z (fun ω u ↦ ?_) (fun x y hx hy ↦ by
    rw [map_add, map_add, map_add, map_add, hx, hy])
  simp only [domRep, codRep, Representation.tprod_apply, MonoidHom.comp_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd, Representation.exteriorPower_apply,
    TensorProduct.map_tmul, psiRepMap_tmul, map_sum]
  simp_rw [map_wedgeRight, extTprod_apply_tmul]
  let Φ : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] (Fin m → ℂ)) →ₗ[ℂ]
      (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
    TensorProduct.lift
      { toFun := fun α ↦
          { toFun := fun v ↦
              α ⊗ₜ[ℂ] wedgeRight p
                (exteriorPower.map p (extTprod (stdRep ℂ m) (stdRep ℂ n) (g₁, g₂)) ω)
                (v ⊗ₜ[ℂ] stdRep ℂ n g₂ u)
            map_add' := fun v₁ v₂ ↦ by
              simp [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add]
            map_smul' := fun c v ↦ by
              simp [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul] }
        map_add' := fun α₁ α₂ ↦ by
          apply LinearMap.ext; intro v; simp [TensorProduct.add_tmul]
        map_smul' := fun c α ↦ by
          apply LinearMap.ext; intro v; simp [← TensorProduct.smul_tmul'] }
  have hΦ := congrArg Φ (sum_dualBasis_tmul_basisFun_invariant m g₁)
  simp only [map_sum, Φ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk] at hΦ
  exact hΦ.symm

/-- `psiRepMap m n p` bundled as a `Representation.IntertwiningMap`. -/
noncomputable def psiRepIntertwining (m n p : ℕ) :
    Representation.IntertwiningMap (domRep m n p) (codRep m n p) :=
  (psiRepMap m n p).intertwiningMap_of_isIntertwiningMap (domRep m n p) (codRep m n p)
    (psiRepMap_isIntertwining m n p).isIntertwining

/-- `psiRepMap m n p` and `psiMap m n p` are linearly conjugate, hence have equal kernel
dimensions. -/
theorem finrank_ker_psiRepMap_eq_psiMap (m n p : ℕ) :
    Module.finrank ℂ (LinearMap.ker (psiRepMap m n p)) =
      Module.finrank ℂ (LinearMap.ker (psiMap m n p)) := by
  let extMu (k : ℕ) :
      ⋀[ℂ]^k ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] ⋀[ℂ]^k (Fin m × Fin n → ℂ) :=
    LinearEquiv.ofLinearMap
      (exteriorPower.map k (muEquiv m n).toLinearMap)
      (exteriorPower.map k (muEquiv m n).symm.toLinearMap)
      (by rw [← exteriorPower.map_comp]; simp)
      (by rw [← exteriorPower.map_comp]; simp)
  let eDom : (⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ]
      (⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :=
    TensorProduct.congr (extMu p) (LinearEquiv.refl ℂ _)
  let eCod : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) ≃ₗ[ℂ]
      ((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) :=
    TensorProduct.congr (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun (extMu (p + 1))
  have hcomm : eCod.toLinearMap.comp (psiRepMap m n p) = (psiMap m n p).comp eDom.toLinearMap := by
    apply TensorProduct.ext'
    intro ω u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eDom, eCod,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, psiRepMap_tmul, psiMap_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdual_eq : (Pi.basisFun ℂ (Fin m)).dualBasis.equivFun
        ((Pi.basisFun ℂ (Fin m)).dualBasis i) = Pi.single i (1 : ℂ) := by
      ext j
      simp [Module.Basis.equivFun_apply, Pi.single_apply, eq_comm]
    have hmu_eq : muEquiv m n (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u) =
        fun q : Fin m × Fin n ↦ if q.1 = i then u q.2 else 0 := by
      funext ⟨i', j'⟩
      simp only [muEquiv_tmul, Pi.basisFun_apply, Pi.single_apply]
      by_cases h : i' = i <;> simp [h]
    rw [hdual_eq]
    congr 1
    rw [← hmu_eq]
    exact map_wedgeRight p (muEquiv m n).toLinearMap ω (Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] u)
  have hker_map : (LinearMap.ker (psiRepMap m n p)).map eDom.toLinearMap =
      LinearMap.ker (psiMap m n p) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := LinearMap.congr_fun hcomm y
      simp only [LinearMap.comp_apply, hy, map_zero] at this
      exact this.symm
    · intro hx
      refine ⟨eDom.symm x, ?_, eDom.apply_symm_apply x⟩
      apply eCod.injective
      rw [map_zero]
      have := LinearMap.congr_fun hcomm (eDom.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] at this
      rw [this, hx]
  rw [← hker_map, LinearEquiv.finrank_map_eq]

/-- Relation between `ker (koszulFlattening p (matrixMulTensor m n l))` and
`ker (psiRepMap m n p)`: the kernel dimension multiplies by `l`. -/
theorem finrank_ker_koszulFlattening_eq_mul_psiRepMap (m n l p : ℕ) :
    Module.finrank ℂ (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))) =
      l * Module.finrank ℂ (LinearMap.ker (psiRepMap m n p)) := by
  have hfac := koszulFlattening_matrixMulTensor_factorization m n l p
  dsimp only at hfac
  set domEquiv : (Module.Dual ℂ (Fin n × Fin l → ℂ) ⊗[ℂ] ⋀[ℂ]^p (Fin m × Fin n → ℂ)) ≃ₗ[ℂ]
      ((⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
    (TensorProduct.congr
      ((Module.Basis.dualBasis (Pi.basisFun ℂ (Fin n × Fin l))).equivFun.trans
        ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm)
      (LinearEquiv.refl ℂ _)).trans
      ((TensorProduct.comm ℂ _ _).trans (TensorProduct.assoc ℂ _ _ _).symm)
  set codEquiv : (⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin m × Fin l → ℂ)) ≃ₗ[ℂ]
      (((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) :=
    (TensorProduct.congr (LinearEquiv.refl ℂ _)
      ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin l))).equivFun.symm).trans
      ((TensorProduct.assoc ℂ _ _ _).symm.trans
        (TensorProduct.congr (TensorProduct.comm ℂ _ _) (LinearEquiv.refl ℂ _)))
  have hker_eq : (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))).map
      domEquiv.toLinearMap = LinearMap.ker ((psiMap m n p).rTensor (Fin l → ℂ)) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := LinearMap.congr_fun hfac y
      simp only [LinearMap.comp_apply, hy, map_zero] at this
      exact this.symm
    · intro hx
      refine ⟨domEquiv.symm x, ?_, domEquiv.apply_symm_apply x⟩
      apply codEquiv.injective
      rw [LinearEquiv.map_zero]
      have := LinearMap.congr_fun hfac (domEquiv.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] at this
      rw [this, hx]
  -- Compute `finrank (ker (f.rTensor L)) = l * finrank (ker f)` via rank-nullity + `range`.
  have hrange_eq : Module.finrank ℂ (LinearMap.range ((psiMap m n p).rTensor (Fin l → ℂ))) =
      Module.finrank ℂ (LinearMap.range (psiMap m n p)) * l := by
    -- Use `ker (f.rTensor (Fin l → ℂ)) ≃ Fin l → ker f`.
    let eDomL : ((⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) ≃ₗ[ℂ]
        (Fin l → (⋀[ℂ]^p (Fin m × Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ))) :=
      TensorProduct.piScalarRight ℂ ℂ _ (Fin l)
    let eCodL : (((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ)) ⊗[ℂ] (Fin l → ℂ)) ≃ₗ[ℂ]
        (Fin l → ((Fin m → ℂ) ⊗[ℂ] ⋀[ℂ]^(p + 1) (Fin m × Fin n → ℂ))) :=
      TensorProduct.piScalarRight ℂ ℂ _ (Fin l)
    have hpi : eCodL.toLinearMap.comp ((psiMap m n p).rTensor (Fin l → ℂ)) =
        (LinearMap.piMap fun _ : Fin l ↦ psiMap m n p).comp eDomL.toLinearMap := by
      apply TensorProduct.ext'
      intro x v
      ext k
      simp [eDomL, eCodL, LinearMap.coe_piMap, Pi.map_apply]
    have hmap_r : (LinearMap.range ((psiMap m n p).rTensor (Fin l → ℂ))).map eCodL.toLinearMap =
        LinearMap.range (LinearMap.piMap fun _ : Fin l ↦ psiMap m n p) := by
      rw [← LinearMap.range_comp, hpi, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have hpi_range : LinearMap.range (LinearMap.piMap fun _ : Fin l ↦ psiMap m n p) =
        Submodule.pi Set.univ fun _ : Fin l ↦ LinearMap.range (psiMap m n p) := by
      ext f
      simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · rintro ⟨g, rfl⟩ k; exact ⟨g k, rfl⟩
      · intro h; choose g hg using h; exact ⟨g, funext hg⟩
    let eRan : (Submodule.pi Set.univ fun _ : Fin l ↦ LinearMap.range (psiMap m n p)) ≃ₗ[ℂ]
        (Fin l → LinearMap.range (psiMap m n p)) :=
      { toFun := fun f k ↦ ⟨f.1 k, f.2 k (Set.mem_univ k)⟩
        invFun := fun g ↦ ⟨fun k ↦ (g k).1, fun k _ ↦ (g k).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [← LinearEquiv.finrank_map_eq eCodL, hmap_r, hpi_range, eRan.finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker ((psiMap m n p).rTensor (Fin l → ℂ))
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (psiMap m n p)
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, hrange_eq] at hrn1
  rw [← LinearEquiv.finrank_map_eq domEquiv, hker_eq, finrank_ker_psiRepMap_eq_psiMap]
  nlinarith

/-- **Target weight bound on `codRep m n p`**: for any `ν, μ : YoungDiagram` with `m < μ.rowLen 0`,
every `GL m ℂ × GL n ℂ`-intertwining map from `S_ν M ⊗ S_μ U` to `codRep m n p` is zero. -/
theorem intertwining_codRep_eq_zero_of_lt_rowLen {m n p : ℕ} {ν μ : YoungDiagram}
    (hμ_row : m < μ.rowLen 0)
    (φ : Representation.IntertwiningMap
      (extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ)) (codRep m n p)) :
    φ = 0 := by
  classical
  -- If `ν.colLen 0 > m` or `μ.colLen 0 > n`, the domain is zero.
  by_cases hν : ν.colLen 0 ≤ m
  swap
  · have hbot : weylModuleOfShape ℂ m ν = ⊥ :=
      (weylModuleOfShape_eq_bot_iff ℂ m ν).mpr (Nat.lt_of_not_le hν)
    have hsub : Subsingleton (weylModuleOfShape ℂ m ν).toSubmodule := by
      rw [hbot, Subrepresentation.toSubmodule_bot]; infer_instance
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro a b
    rw [Subsingleton.elim a 0, TensorProduct.zero_tmul, map_zero, map_zero]
  by_cases hμ : μ.colLen 0 ≤ n
  swap
  · have hbot : weylModuleOfShape ℂ n μ = ⊥ :=
      (weylModuleOfShape_eq_bot_iff ℂ n μ).mpr (Nat.lt_of_not_le hμ)
    have hsub : Subsingleton (weylModuleOfShape ℂ n μ).toSubmodule := by
      rw [hbot, Subrepresentation.toSubmodule_bot]; infer_instance
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro a b
    rw [Subsingleton.elim b 0, TensorProduct.tmul_zero, map_zero, map_zero]
  -- Both Weyl modules are irreducible, so `extTprod` is irreducible.
  have hirr : (extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ)).IsIrreducible :=
    isIrreducible_extTprod ((isIrreducible_weylRepOfShape_iff ν).mpr hν)
      ((isIrreducible_weylRepOfShape_iff μ).mpr hμ)
  -- Since `ker φ` is a subrepresentation of an irreducible representation, either `φ = 0` or `φ`
  -- is injective. Suppose `φ ≠ 0` and derive a contradiction at `(1, diagGL t)`, `t = (2,1,...,1)`.
  by_contra hφne
  let kerSub : Subrepresentation (extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ)) :=
    { toSubmodule := LinearMap.ker φ.toLinearMap
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [LinearMap.mem_ker] at hv ⊢
        have hcomp := LinearMap.congr_fun (φ.isIntertwining' g) v
        simp only [LinearMap.comp_apply] at hcomp
        rw [hcomp, hv, map_zero] }
  have hker_bot : kerSub = ⊥ := (eq_bot_or_eq_top kerSub).resolve_right fun htop ↦ by
    apply hφne
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ kerSub.toSubmodule := by rw [htop]; trivial
    exact hv
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp
    (congrArg Subrepresentation.toSubmodule hker_bot)
  -- Pick nonzero `v₀ ∈ S_ν M` and highest-weight vector `u₀ ∈ (S_μ U)_{weightOfShape n μ}`.
  have : Nontrivial (weylModuleOfShape ℂ m ν).toSubmodule :=
    ((isIrreducible_weylRepOfShape_iff ν).mpr hν).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : (weylModuleOfShape ℂ m ν).toSubmodule)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := ℂ) hμ)
  have hw_ne : φ (v₀ ⊗ₜ[ℂ] u₀) ≠ 0 := by
    intro h0
    exact tmul_ne_zero hv₀ hu₀_ne (hinj (h0.trans (map_zero φ).symm))
  -- Note `0 < n` because `0 < m + 1 ≤ μ.rowLen 0`, so `(0, 0) ∈ μ`, so `1 ≤ μ.colLen 0 ≤ n`.
  have hn_pos : 0 < n := by
    have h00 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hcol : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h00
    omega
  -- Choose `t : Fin n → ℂˣ` with `t 0 = 2` and `t j = 1` for `j ≠ 0`.
  let twoU : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let t : Fin n → ℂˣ := fun j ↦ if j = ⟨0, hn_pos⟩ then twoU else 1
  -- Compute the action of `(1, diagGL t)` on `w := φ (v₀ ⊗ₜ u₀)`.
  set w := φ (v₀ ⊗ₜ[ℂ] u₀)
  have hw_eig : codRep m n p (1, diagGL t) w = ((2 : ℂ) ^ (μ.rowLen 0)) • w := by
    have h1 := LinearMap.congr_fun (φ.isIntertwining' (1, diagGL t)) (v₀ ⊗ₜ[ℂ] u₀)
    simp only [LinearMap.comp_apply] at h1
    have h2 : extTprod (weylRepOfShape ℂ m ν) (weylRepOfShape ℂ n μ) (1, diagGL t)
        (v₀ ⊗ₜ[ℂ] u₀) = ((weightChar ℂ (weightOfShape n μ).1 t : ℂˣ) : ℂ) • (v₀ ⊗ₜ[ℂ] u₀) := by
      simp only [extTprod_apply_tmul, map_one, one_apply_eq_self,
        apply_of_mem_weightSpace hu₀_mem t, TensorProduct.tmul_smul]
    rw [h2, map_smul] at h1
    have hwt : ((weightChar ℂ (weightOfShape n μ).1 t : ℂˣ) : ℂ) = (2 : ℂ) ^ (μ.rowLen 0) := by
      rw [weightChar_apply, torusCharacter_def]
      rw [Finset.prod_eq_single (⟨0, hn_pos⟩ : Fin n) _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · simp [t, twoU, weightOfShape_apply]
      · intro j _ hj; simp [t, hj]
    rw [hwt] at h1
    exact h1.symm
  -- Now expand `w` in the standard basis of `M* ⊗ ⋀^(p + 1)(M ⊗ U)`:
  let _ : LinearOrder (Fin m × Fin n) :=
    LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  let bM := Pi.basisFun ℂ (Fin m)
  let bU := Pi.basisFun ℂ (Fin n)
  let bMU := bM.tensorProduct bU
  let bExt := bMU.exteriorPower (p + 1)
  let bCod := bM.dualBasis.tensorProduct bExt
  have hex_coord : ∃ idx, bCod.repr w idx ≠ 0 := by
    by_contra! H
    exact hw_ne (bCod.repr.injective (by rw [LinearEquiv.map_zero]; exact Finsupp.ext H))
  obtain ⟨⟨a, S⟩, hcoord_ne⟩ := hex_coord
  have hdiag_ext : ∀ (S' : Set.powersetCard (Fin m × Fin n) (p + 1)),
      exteriorPower.map (p + 1) (extTprod (stdRep ℂ m) (stdRep ℂ n) (1, diagGL t)) (bExt S') =
        ((2 : ℂ) ^ (S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card) •
          bExt S' := by
    intro S'
    have hmu : ∀ q : Fin m × Fin n,
        extTprod (stdRep ℂ m) (stdRep ℂ n) (1, diagGL t) (bMU q) = (t q.2 : ℂ) • bMU q := by
      rintro ⟨i, j⟩
      simp only [bMU, bM, bU, Module.Basis.tensorProduct_apply, extTprod_apply_tmul, map_one,
        one_apply_eq_self, stdRep_diagGL_apply_basisFun, TensorProduct.tmul_smul]
    rw [bMU.map_exteriorPower_of_apply _ (fun q ↦ (t q.2 : ℂ)) hmu (p + 1) S']
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)]
    have h1 : (∏ q ∈ S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩),
        (t q.2 : ℂ)) =
        (2 : ℂ) ^ (S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card := by
      trans ∏ _q ∈ S'.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩), (2 : ℂ)
      · exact Finset.prod_congr rfl fun q hq ↦ by simp [t, twoU, (Finset.mem_filter.mp hq).2]
      · simp
    have h2 : (∏ q ∈ S'.1.filter (fun q : Fin m × Fin n ↦ ¬ q.2 = ⟨0, hn_pos⟩),
        (t q.2 : ℂ)) = 1 :=
      Finset.prod_eq_one fun q hq ↦ by simp [t, (Finset.mem_filter.mp hq).2]
    rw [h1, h2, mul_one]
  have hcoord_act : bCod.repr (codRep m n p (1, diagGL t) w) (a, S) =
      ((2 : ℂ) ^ (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card) *
        bCod.repr w (a, S) := by
    let coord : (Module.Dual ℂ (Fin m → ℂ) ⊗[ℂ]
        ⋀[ℂ]^(p + 1) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) →ₗ[ℂ] ℂ :=
      (Finsupp.lapply (a, S)).comp bCod.repr.toLinearMap
    change coord (codRep m n p (1, diagGL t) w) = _
    conv_lhs => rw [← bCod.sum_repr w]
    rw [map_sum, map_sum]
    have hb_act : ∀ idx : Fin m × Set.powersetCard (Fin m × Fin n) (p + 1),
        codRep m n p (1, diagGL t) (bCod idx) =
          ((2 : ℂ) ^ (idx.2.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card) •
            bCod idx := fun ⟨i, S'⟩ ↦ by
      have htr_id : Module.Dual.transpose
          (LinearMap.id : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (bM.coord i) = bM.coord i :=
        LinearMap.ext fun _ ↦ rfl
      simp [bCod, codRep, hdiag_ext S', TensorProduct.tmul_smul, htr_id]
    simp_rw [map_smul, hb_act, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single (a, S)]
    · have hself : coord (bCod (a, S)) = 1 := by simp [coord, Module.Basis.repr_self]
      rw [hself]; ring
    · intro idx _ hidx
      have hzero : coord (bCod idx) = 0 := by simp [coord, Module.Basis.repr_self, hidx]
      simp [hzero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hcoord_eig : bCod.repr (codRep m n p (1, diagGL t) w) (a, S) =
      ((2 : ℂ) ^ (μ.rowLen 0)) * bCod.repr w (a, S) := by
    rw [hw_eig, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hpow_eq : (2 : ℂ) ^ (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card =
      (2 : ℂ) ^ (μ.rowLen 0) :=
    mul_right_cancel₀ hcoord_ne (hcoord_act.symm.trans hcoord_eig)
  have hpow_nat : 2 ^ (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card =
      2 ^ (μ.rowLen 0) := by
    exact_mod_cast hpow_eq
  have hcard_eq : (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card =
      μ.rowLen 0 := Nat.pow_right_injective (by norm_num) hpow_nat
  have hcard_le : (S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩)).card ≤ m := by
    have hsub : S.1.filter (fun q : Fin m × Fin n ↦ q.2 = ⟨0, hn_pos⟩) ⊆
        Finset.univ.image (fun i : Fin m ↦ (i, (⟨0, hn_pos⟩ : Fin n))) := by
      intro ⟨i, j⟩ hq
      have hj := (Finset.mem_filter.mp hq).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext rfl hj.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  omega

/-- Add one box to the first row of a Young diagram `d`, producing `d + (1)`. -/
def addFirstRowBox (d : YoungDiagram) : YoungDiagram where
  cells := insert (0, d.rowLen 0) d.cells
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_insert] at ha ⊢
    rcases ha with rfl | had
    · have hb0 : b.1 = 0 := Nat.eq_zero_of_le_zero hba.1
      have hb1 : b.2 ≤ d.rowLen 0 := hba.2
      rcases eq_or_lt_of_le hb1 with hEq | hLt
      · left; exact Prod.ext hb0 hEq
      · right
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hb0]
        exact hLt
    · right
      exact d.isLowerSet hba had

@[simp]
theorem addFirstRowBox_rowLen_zero (d : YoungDiagram) :
    (addFirstRowBox d).rowLen 0 = d.rowLen 0 + 1 := by
  have h1 : ∀ j, (0, j) ∈ addFirstRowBox d ↔ j < d.rowLen 0 + 1 := fun j ↦ by
    change (0, j) ∈ insert (0, d.rowLen 0) d.cells ↔ j < d.rowLen 0 + 1
    rw [Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Prod.mk.injEq]
    simp only [true_and]
    omega
  exact le_antisymm
    (by
      by_contra hlt
      push Not at hlt
      have hmem : (0, d.rowLen 0 + 1) ∈ addFirstRowBox d :=
        YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      exact (lt_irrefl _) ((h1 _).mp hmem))
    (Nat.succ_le_of_lt
      (YoungDiagram.mem_iff_lt_rowLen.mp ((h1 (d.rowLen 0)).mpr (Nat.lt_succ_self _))))

@[simp]
theorem addFirstRowBox_rowLen_succ (d : YoungDiagram) (i : ℕ) :
    (addFirstRowBox d).rowLen (i + 1) = d.rowLen (i + 1) := by
  have h1 : ∀ j, (i + 1, j) ∈ addFirstRowBox d ↔ (i + 1, j) ∈ d := fun j ↦ by
    change (i + 1, j) ∈ insert (0, d.rowLen 0) d.cells ↔ (i + 1, j) ∈ d
    rw [Finset.mem_insert, YoungDiagram.mem_cells, Prod.mk.injEq]
    simp
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hm : (i + 1, d.rowLen (i + 1)) ∈ addFirstRowBox d :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp ((h1 _).mp hm))
  · by_contra hlt
    push Not at hlt
    have hm : (i + 1, (addFirstRowBox d).rowLen (i + 1)) ∈ d :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp ((h1 _).mpr hm))

@[simp]
theorem addFirstRowBox_card (d : YoungDiagram) :
    (addFirstRowBox d).card = d.card + 1 := by
  change (insert (0, d.rowLen 0) d.cells).card = d.cells.card + 1
  have hnot : (0, d.rowLen 0) ∉ d.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    exact lt_irrefl _
  exact Finset.card_insert_of_notMem hnot

/-- `addFirstRowBox d` is interlaced by `d`. -/
theorem addFirstRowBox_interlacedBy (d : YoungDiagram) :
    (addFirstRowBox d).InterlacedBy d := by
  rw [YoungDiagram.interlacedBy_iff]
  intro i
  rw [addFirstRowBox_rowLen_succ]
  refine ⟨d.rowLen_anti i (i + 1) (Nat.le_succ i), ?_⟩
  cases i with
  | zero => rw [addFirstRowBox_rowLen_zero]; omega
  | succ i => rw [addFirstRowBox_rowLen_succ]

/-- Partition `π + (1)` obtained by adding `1` to the first part of `π : p.Partition`. -/
noncomputable def addFirstRowPartition {p : ℕ} (π : p.Partition) : (p + 1).Partition :=
  (addFirstRowBox (YoungDiagram.ofPartition π)).toPartition
    (by rw [addFirstRowBox_card, YoungDiagram.card_ofPartition])

@[simp]
theorem ofPartition_addFirstRowPartition {p : ℕ} (π : p.Partition) :
    YoungDiagram.ofPartition (addFirstRowPartition π) =
      addFirstRowBox (YoungDiagram.ofPartition π) :=
  YoungDiagram.ofPartition_toPartition _

/-- The finite set of partitions $\pi = (m, \nu_1, \dots, \nu_{n-1}) \vdash p$ indexing the
kernel summands in Lemma 4.2: first part equals `m` and at most `n` parts. -/
noncomputable def kernelPartitions (m n p : ℕ) : Finset p.Partition := by
  classical
  exact Finset.univ.filter fun π : p.Partition ↦
    (YoungDiagram.ofPartition π).rowLen 0 = m ∧ (YoungDiagram.ofPartition π).colLen 0 ≤ n

/-- Membership characterization of `kernelPartitions m n p`. -/
theorem mem_kernelPartitions_iff {m n p : ℕ} {π : p.Partition} :
    π ∈ kernelPartitions m n p ↔
      (YoungDiagram.ofPartition π).rowLen 0 = m ∧ (YoungDiagram.ofPartition π).colLen 0 ≤ n := by
  classical simp [kernelPartitions]

/-- **Decomposition of $\Lambda^p(M \otimes U) \otimes U$**:
as a $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-representation,
$$
  \Lambda^p(M \otimes U) \otimes U \cong
    \bigoplus_{\pi \vdash p} \bigoplus_{\mu = \pi + \square}
      S_{\pi'} M \otimes S_\mu U.
$$ -/
theorem domRep_decomp_equiv (m n p : ℕ) :
    Nonempty ((domRep m n p).Equiv
      (Representation.directSum fun pair :
          Σ π : p.Partition,
            {μ : (p + 1).Partition //
              (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)))) := by
  classical
  have hL : IsBiRationalRep (domRep m n p) := isBiRationalRep_domRep m n p
  have hR : IsBiRationalRep (Representation.directSum fun pair :
      Σ π : p.Partition,
        {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
      extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1))) :=
    IsBiRationalRep.directSum
      (τ := fun pair :
          Σ π : p.Partition,
            {μ : (p + 1).Partition //
              (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)))
      fun pair ↦ IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_weylRepOfShape m _).isRationalRep
        (isPolynomialRep_weylRepOfShape n _).isRationalRep
  refine IsBiRationalRep.nonempty_equiv_of_forall_trace_diagGL_eq hL hR fun s t ↦ ?_
  rw [IsBiRationalRep.trace_directSum]
  change (domRep m n p).character (diagGL s, diagGL t) =
    ∑ pair :
        Σ π : p.Partition,
          {μ : (p + 1).Partition //
            (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)},
      (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition pair.2.1))).character (diagGL s, diagGL t)
  rw [domRep, Representation.char_tensor, Pi.mul_apply, char_extPower_extTprod_diagonal]
  have htr : Representation.character
      ((stdRep ℂ n).comp (MonoidHom.snd (GL (Fin m) ℂ) (GL (Fin n) ℂ)) : Representation ℂ _ _)
      (diagGL s, diagGL t) =
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ 1) := by
    change (stdRep ℂ n).character (diagGL t) = _
    rw [char_stdRep, eval_hsymm_one]
    simp only [Matrix.trace, Matrix.diag_apply, diagGL_coe, Matrix.diagonal_apply_eq]
  rw [htr]
  -- Expand LHS by dual Cauchy (with conjugate reindexing) and Pieri `h_1 * s_π`.
  have hcauchy := dual_cauchy_schurPoly (R := ℂ) (fun i : Fin m ↦ (s i : ℂ))
    (fun j : Fin n ↦ (t j : ℂ)) p
  simp only [MvPolynomial.aeval_eq_eval] at hcauchy
  rw [← hcauchy]
  -- Reindex `π ↦ π.conjugate` in `hcauchy`.
  have hreidx :
      (∑ μ : p.Partition,
        MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ μ) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ.conjugate)) =
      ∑ π : p.Partition,
        MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ π.conjugate) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ π) :=
    Fintype.sum_equiv
      { toFun := Nat.Partition.conjugate
        invFun := Nat.Partition.conjugate
        left_inv := Nat.Partition.conjugate_conjugate
        right_inv := Nat.Partition.conjugate_conjugate }
      _ _ fun π ↦ by simp [Nat.Partition.conjugate_conjugate]
  rw [hreidx, Finset.sum_mul, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have heq_diag : ∀ {k : ℕ} (ν : k.Partition),
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ ν) =
        MvPolynomial.eval (fun j ↦ (t j : ℂ))
          (TauCeti.diagramSchurPoly n ℂ (YoungDiagram.ofPartition ν)) := fun ν ↦ by
    rw [← char_weylRepOfShape_ofPartition_diagonal,
      char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  have hpieri : MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ π) *
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ 1) =
      ∑ μ : (p + 1).Partition with
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π),
        MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ) := by
    rw [heq_diag, mul_comm, ← map_mul]
    have h0 := TauCeti.hsymm_mul_diagramSchurPoly (R := ℂ) (N := n) (YoungDiagram.ofPartition π) 1
    rw [YoungDiagram.card_ofPartition] at h0
    rw [h0, map_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ (heq_diag μ).symm
  rw [mul_assoc, hpieri, Finset.mul_sum]
  symm
  have hterm : ∀ μ : {μ : (p + 1).Partition //
      (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)},
      (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.conjugate))
        (weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.1))).character (diagGL s, diagGL t) =
      MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ π.conjugate) *
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ.1) := fun μ ↦ by
    simp [char_extTprod, char_weylRepOfShape_ofPartition_diagonal]
  simp_rw [hterm]
  exact (Finset.sum_subtype
    (Finset.univ.filter fun μ : (p + 1).Partition ↦
      (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π))
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun μ ↦
      MvPolynomial.eval (fun i ↦ (s i : ℂ)) (TauCeti.schurPoly (Fin m) ℂ π.conjugate) *
      MvPolynomial.eval (fun j ↦ (t j : ℂ)) (TauCeti.schurPoly (Fin n) ℂ μ))).symm

/-- **Lemma 4.2 (equivariant $\psi_p$ form)**: there exists an injective
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-intertwining map from
$\bigoplus_{\pi \in \mathrm{kernelPartitions}(m, n, p)} S_{\pi'} M \otimes S_{\pi + (1)} U$
into $\ker \psi_p$. -/
theorem lemma_4_2_psi (m n p : ℕ) :
    ∃ ι : (⨁ π : kernelPartitions m n p,
        (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))).toSubmodule)
      →ₗ[ℂ] LinearMap.ker (psiRepMap m n p),
      Function.Injective ι ∧
      ∀ (g : GL (Fin m) ℂ × GL (Fin n) ℂ) (x),
        (ι ((Representation.directSum fun π : kernelPartitions m n p ↦
          extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
            (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1)))) g x) :
          ⋀[ℂ]^p ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) =
          domRep m n p g (ι x) := by
  classical
  obtain ⟨e⟩ := domRep_decomp_equiv m n p
  -- Index embedding `π ↦ ⟨π.1, ⟨addFirstRowPartition π.1, ...⟩⟩`.
  let emb : kernelPartitions m n p →
      Σ π : p.Partition,
        {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} :=
    fun π ↦ ⟨π.1, ⟨addFirstRowPartition π.1, by
      rw [ofPartition_addFirstRowPartition]
      exact addFirstRowBox_interlacedBy _⟩⟩
  have hemb_inj : Function.Injective emb := fun π₁ π₂ h ↦ Subtype.ext (congrArg Sigma.fst h)
  let incl : (⨁ π : kernelPartitions m n p,
      (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate)).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))).toSubmodule)
      →ₗ[ℂ] (⨁ pair : Σ π : p.Partition, {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)},
      (weylModuleOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate)).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)).toSubmodule) :=
    DirectSum.toModule ℂ _ _ fun π ↦ DirectSum.lof ℂ _
      (fun pair : Σ π : p.Partition, {μ : (p + 1).Partition //
          (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition π)} ↦
        (weylModuleOfShape ℂ m (YoungDiagram.ofPartition pair.1.conjugate)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition pair.2.1)).toSubmodule)
      (emb π)
  have hincl_inj : Function.Injective incl := by
    intro x y hxy
    ext π
    have hcomp_eq : (DirectSum.component ℂ _ _ (emb π)).comp incl = DirectSum.component ℂ _ _ π :=
      DirectSum.linearMap_ext ℂ fun π' ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, incl, DirectSum.toModule_lof]
        by_cases h : π' = π
        · subst h; rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
        · have hne : emb π' ≠ emb π := fun h' ↦ h (hemb_inj h')
          rw [DirectSum.component.of, DirectSum.component.of]
          simp only [hne, h, ↓reduceDIte]
    have hx := LinearMap.congr_fun hcomp_eq x
    have hy := LinearMap.congr_fun hcomp_eq y
    change incl x (emb π) = x π at hx
    change incl y (emb π) = y π at hy
    rw [← hx, ← hy, hxy]
  let rawMap := e.symm.toLinearEquiv.toLinearMap.comp incl
  have hraw_inter : ∀ g,
      rawMap.comp ((Representation.directSum fun π : kernelPartitions m n p ↦
        extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
          (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1)))) g) =
        (domRep m n p g).comp rawMap := fun g ↦
    DirectSum.linearMap_ext ℂ fun π ↦ LinearMap.ext fun v ↦ by
      change rawMap ((Representation.directSum fun π : kernelPartitions m n p ↦
          extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
            (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1)))) g
          (DirectSum.lof ℂ _ _ π v)) =
        domRep m n p g (rawMap (DirectSum.lof ℂ _ _ π v))
      rw [Representation.directSum_apply, DirectSum.lmap_lof]
      change e.symm.toLinearMap (incl (DirectSum.lof ℂ _ _ π _)) =
        domRep m n p g (e.symm.toLinearMap (incl (DirectSum.lof ℂ _ _ π v)))
      simp only [incl, DirectSum.toModule_lof]
      have h := LinearMap.congr_fun (e.symm.isIntertwining' g) (DirectSum.lof ℂ _ _ (emb π) v)
      simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof] at h
      exact h
  have hvanish : (psiRepMap m n p).comp rawMap = 0 :=
    DirectSum.linearMap_ext ℂ fun π ↦ LinearMap.ext fun v ↦ by
      change psiRepMap m n p (rawMap (DirectSum.lof ℂ _ _ π v)) = 0
      let φπ : Representation.IntertwiningMap
          (extTprod (weylRepOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate))
            (weylRepOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))))
          (codRep m n p) :=
        ((psiRepMap m n p).comp
          (rawMap.comp (DirectSum.lof ℂ _ _ π))).intertwiningMap_of_isIntertwiningMap
          _ _ fun g w ↦ by
            simp only [LinearMap.comp_apply]
            have h1 := LinearMap.congr_fun (hraw_inter g) (DirectSum.lof ℂ _ _ π w)
            simp only [LinearMap.comp_apply, Representation.directSum_apply,
              DirectSum.lmap_lof] at h1
            rw [h1]; exact (psiRepMap_isIntertwining m n p).isIntertwining g _
      have hrow : m < (YoungDiagram.ofPartition (addFirstRowPartition π.1)).rowLen 0 := by
        rw [ofPartition_addFirstRowPartition, addFirstRowBox_rowLen_zero,
          (mem_kernelPartitions_iff.mp π.2).1]; omega
      exact congrArg (fun f ↦ f v) (intertwining_codRep_eq_zero_of_lt_rowLen hrow φπ)
  refine ⟨rawMap.codRestrict (LinearMap.ker (psiRepMap m n p)) (LinearMap.congr_fun hvanish),
    fun _ _ hxy ↦ hincl_inj (e.symm.injective (congrArg Subtype.val hxy)),
    fun g ↦ LinearMap.congr_fun (hraw_inter g)⟩

/-- **Lemma 4.2** (Landsberg–Ottaviani, `toc-v011a011`, §4.1):
$\ker (M_{\langle m, n, l \rangle})_A^{\wedge p}$ contains a subspace isomorphic to
$\bigoplus_{\pi} S_{\pi'} M \otimes S_{\pi + (1)} U \otimes L$ over
$\pi \in \mathrm{kernelPartitions}(m, n, p)$. -/
theorem lemma_4_2 (m n l p : ℕ) :
    ∃ ι : ((⨁ π : kernelPartitions m n p,
        (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))).toSubmodule)
        ⊗[ℂ] (Fin l → ℂ)) →ₗ[ℂ]
      LinearMap.ker (koszulFlattening p (matrixMulTensor m n l)),
      Function.Injective ι := by
  classical
  obtain ⟨ι₀, hι₀_inj, _⟩ := lemma_4_2_psi m n p
  let DS := ⨁ π : kernelPartitions m n p,
    (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.1.conjugate)).toSubmodule ⊗[ℂ]
    (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π.1))).toSubmodule
  let _ : AddCommGroup DS := Module.addCommMonoidToAddCommGroup ℂ
  have hdim_le : Module.finrank ℂ (DS ⊗[ℂ] (Fin l → ℂ)) ≤
      Module.finrank ℂ (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))) := by
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun,
      finrank_ker_koszulFlattening_eq_mul_psiRepMap, mul_comm]
    exact Nat.mul_le_mul_left l (LinearMap.finrank_le_finrank_of_injective hι₀_inj)
  let b1 := Module.finBasis ℂ (DS ⊗[ℂ] (Fin l → ℂ))
  let b2 := Module.finBasis ℂ (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l)))
  refine ⟨b1.constr ℂ (fun i ↦ b2 (Fin.castLE hdim_le i)),
    LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx ↦ b1.repr.injective (by
      rw [LinearMap.mem_ker, ← b1.sum_repr x] at hx
      rw [LinearEquiv.map_zero]
      exact Finsupp.ext (Fintype.linearIndependent_iff.mp
        (b2.linearIndependent.comp (Fin.castLE hdim_le) (Fin.castLE_injective hdim_le)) _
        (by simpa [map_sum, map_smul, Module.Basis.constr_basis] using hx))))⟩

/-- **Lemma 4.2 (dimension lower bound)**:
$\dim \ker (M_{\langle m, n, l \rangle})_A^{\wedge p} \ge
l \sum_{\pi \in \mathrm{kernelPartitions}(m, n, p)}
\dim S_{\pi'} M \cdot \dim S_{\pi + (1)} U$. -/
theorem lemma_4_2_finrank_ker (m n l p : ℕ) :
    l * (∑ π ∈ kernelPartitions m n p,
        Module.finrank ℂ
          (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.conjugate)).toSubmodule *
        Module.finrank ℂ
          (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π))).toSubmodule) ≤
      Module.finrank ℂ (LinearMap.ker (koszulFlattening p (matrixMulTensor m n l))) := by
  classical
  obtain ⟨ι₀, hι₀, _⟩ := lemma_4_2_psi m n p
  rw [finrank_ker_koszulFlattening_eq_mul_psiRepMap]; refine Nat.mul_le_mul_left l ?_
  let F : p.Partition → Type := fun π ↦
    (weylModuleOfShape ℂ m (YoungDiagram.ofPartition π.conjugate)).toSubmodule ⊗[ℂ]
    (weylModuleOfShape ℂ n (YoungDiagram.ofPartition (addFirstRowPartition π))).toSubmodule
  have hds := (DirectSum.linearEquivFunOnFintype ℂ (kernelPartitions m n p)
    (fun π ↦ F π.1)).finrank_eq
  rw [Module.finrank_pi_fintype,
    Finset.sum_coe_sort (kernelPartitions m n p) (fun π ↦ Module.finrank ℂ (F π))] at hds
  exact (hds.trans (Finset.sum_congr rfl fun _ _ ↦ Module.finrank_tensorProduct)).symm.trans_le
    (LinearMap.finrank_le_finrank_of_injective hι₀)

end PsiRepAndLemma42

end Papers.toc_v011a011
