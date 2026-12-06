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

public import Papers.toc_v011a011.RepTheory
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Representation-theoretic helpers for Section 4

This module provides general representation-theoretic lemmas for
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-representations, bi-weight spaces,
and Weyl-module weight spaces used in `Papers.toc_v011a011.KernelRep` and
`Papers.toc_v011a011.Example41`.

## Main definitions

* `Papers.toc_v011a011.biWeightSpace`: bi-weight space of a
  $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$-representation.

## Main results

* `Papers.toc_v011a011.isIrreducible_extTprod`: irreducibility of external tensor products.
* `Papers.toc_v011a011.eq_of_equiv_extTprod_weylRepOfShape`: uniqueness of Weyl-module factors
  under equivalence.
* `Papers.toc_v011a011.subrep_eq_iSup_of_pairwise_not_equiv`: subrepresentations of
  multiplicity-free semisimple direct sums.
* `Papers.toc_v011a011.finrank_weightSpace_weylRepOfShape`: weight-space dimensions via bounded
  semistandard Young tableaux.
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
  have hex_j : ∃ j : ι, w j ≠ 0 := by
    by_contra! H
    exact hw0 (DFinsupp.ext H)
  obtain ⟨j, hjw⟩ := hex_j
  let proj (i : ι) : Representation.IntertwiningMap W.toRepresentation (τ i) :=
    ((DirectSum.component ℂ ι V i).comp W.toSubmodule.subtype).intertwiningMap_of_isIntertwiningMap
      W.toRepresentation (τ i) fun g ⟨x, hx⟩ ↦ rfl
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
  have hproj_zero : ∀ i : ι, i ≠ j → ∀ x : W.toSubmodule, (x : ⨁ k, V k) i = 0 := by
    intro i hij x
    by_contra hxi
    obtain ⟨ei⟩ := equiv_of_ne_zero i (proj i) ⟨x, hxi⟩
    exact (hneq j i hij.symm).elim (ej.symm.trans ei)
  have hW_le_j : W.toSubmodule ≤ LinearMap.range (DirectSum.lof ℂ ι V j) := by
    intro x hx
    refine ⟨x j, ?_⟩
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hi, hproj_zero i hi ⟨x, hx⟩]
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
  have hsupp : ∀ l : Fin n → ℤ, weightSpace (W := W) ρ l ≠ ⊥ → ∃ d ∈ A, toInt d = l := by
    intro l hl
    obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_weightSpace_weylRepOfShape_ne_bot hl
    refine ⟨fun i ↦ (l i).toNat, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · have h1 : (∑ i, ((l i).toNat : ℤ)) = μ.card := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnn i)
      exact Int.ofNat.inj (by simpa [Nat.cast_sum] using h1)
    · funext i; exact Int.toNat_of_nonneg (hnn i)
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

end Papers.toc_v011a011
