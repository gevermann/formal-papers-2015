module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Pouzet, Hamza Si Kaddour,
   "Isomorphy up to complementation", arXiv:1501.05181, https://arxiv.org/abs/1501.05181.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1501_05181.Defs
public import Papers.arxiv_1501_05181.IncidenceMatrices

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Rat.Init
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Tactic.FinCases

/-!
# `W`-Valued `h`-Uniform Hypergraphs, Complementation Bridges, and Section 5.1 Example

This module formalizes the core definitions and Section 5.1 bridge/example of Maurice Pouzet
and Hamza Si Kaddour, *Isomorphy up to complementation* (`arXiv:1501.05181v1`), under standard
Lean axioms. It defines `W`-valued `h`-uniform hypergraphs (`ValuedHypergraph`), induced
restrictions, isomorphy, equality, and `k`-hypomorphy up to a subgroup `𝔊 : Subgroup
(Equiv.Perm W)`, bridges to uniform hypergraph complementation and multigraph complementation,
and the `ℕ` negative example of Section 5.1 showing `k`-hypomorphy does not imply equality up
to `𝔊`.

## Main declarations

- `Papers.«arxiv-1501.05181».ValuedHypergraph`, `ValuedHypergraph.induce`,
  `IsValuedIsoMapUpToGroup`, `IsValuedIsoUpToGroup`, `IsValuedEqUpToGroup`,
  `IsValuedKHypomorphicUpToGroup`: `W`-valued `h`-uniform hypergraphs and equivalence/isomorphy
  relations up to a permutation subgroup `𝔊`.
- `Papers.«arxiv-1501.05181».hypergraphToValued`, `isValuedIsoUpToGroup_top_iff_isIsoUpToCompl`,
  `isValuedEqUpToGroup_top_iff_isEqUpToCompl`,
  `isValuedKHypomorphicUpToGroup_top_iff_isKHypomorphicUpToCompl`, `multigraphComplPerm`,
  `multigraphComplGroup`: bridges between `h`-uniform hypergraph complementation, Boolean-valued
  hypergraphs, and multigraph complementation on `Fin n → ZMod 2`.
- `Papers.«arxiv-1501.05181».natThreeValuedH`, `natThreeValuedH'`,
  `not_isValuedEqUpToGroup_natThree`, `isValuedIsoUpToGroup_natThree`,
  `isValuedKHypomorphicUpToGroup_natThree`: Section 5.1 negative example showing `k`-hypomorphy
  does not imply equality up to `𝔊`.

## Source correspondence

- `main.tex`, Section 5 (lines 610–612, 697): `ValuedHypergraph`,
  `ValuedHypergraph.induce`, `IsValuedIsoMapUpToGroup`, `IsValuedIsoUpToGroup`,
  `IsValuedEqUpToGroup`, `IsValuedKHypomorphicUpToGroup`, `hypergraphToValued`, and
  `multigraphComplGroup`.
- Section 5.1 (lines 618–621): `natThreeValuedH`, `natThreeValuedH'`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Function
open scoped Hypergraph

namespace Papers.arxiv_1501_05181

/-! ### 1. `W`-Valued `h`-Uniform Hypergraphs, Induced Restrictions, and `𝔊`-Relations -/

section ValuedHypergraphDefs

/-- A `W`-valued `h`-uniform hypergraph `(V, c)` consists of an `h`-subset coloring
`coloring : Set.powersetCard V h → W`. -/
@[ext]
structure ValuedHypergraph (h : ℕ) (V : Type*) (W : Type*) where
  /-- Assignment of a value in `W` to each `h`-element subset of `V`. -/
  coloring : Set.powersetCard V h → W

namespace ValuedHypergraph

variable {h : ℕ} {V W : Type*}

/-- The induced `W`-valued `h`-uniform hypergraph `H.induce K` on `K : Set V`, obtained by
restricting `H.coloring` along `Set.powersetCard.map h (Function.Embedding.subtype (· ∈ K))`. -/
def induce (H : ValuedHypergraph h V W) (K : Set V) : ValuedHypergraph h ↥K W where
  coloring e := H.coloring (Set.powersetCard.map h (Function.Embedding.subtype (· ∈ K)) e)

/-- Definitional unfolding of `ValuedHypergraph.induce`. -/
theorem induce_def (H : ValuedHypergraph h V W) (K : Set V) :
    H.induce K =
      { coloring := fun e ↦
          H.coloring (Set.powersetCard.map h (Function.Embedding.subtype (· ∈ K)) e) } :=
  rfl

/-- Evaluation of `(H.induce K).coloring` on `e : Set.powersetCard ↥K h`. -/
@[simp, grind =]
theorem induce_coloring (H : ValuedHypergraph h V W) (K : Set V) (e : Set.powersetCard ↥K h) :
    (H.induce K).coloring e =
      H.coloring (Set.powersetCard.map h (Function.Embedding.subtype (· ∈ K)) e) :=
  rfl

/-- Inducing `H` on `Set.univ` gives `H.coloring` evaluated on the mapped `h`-subset. -/
theorem induce_univ_coloring (H : ValuedHypergraph h V W)
    (e : Set.powersetCard ↥(Set.univ : Set V) h) :
    (H.induce Set.univ).coloring e =
      H.coloring (Set.powersetCard.map h
        (Function.Embedding.subtype (· ∈ (Set.univ : Set V))) e) :=
  rfl

end ValuedHypergraph

section GroupRelations

variable {h : ℕ} {V V' V'' W : Type*}

/-- A map `f : V → V'` is an isomorphism up to `𝔊 : Subgroup (Equiv.Perm W)` from `H` to `H'`
if `f` is bijective and there exists `σ ∈ 𝔊` such that `H'.coloring (f̄ e) = σ (H.coloring e)` for
every `e : Set.powersetCard V h`. -/
def IsValuedIsoMapUpToGroup (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W) (f : V → V') : Prop :=
  ∃ (hf : Function.Bijective f) (σ : Equiv.Perm W), σ ∈ 𝔊 ∧
    ∀ e : Set.powersetCard V h,
      H'.coloring (powersetCardEquiv (Equiv.ofBijective f hf) h e) = σ (H.coloring e)

/-- Definitional unfolding of `IsValuedIsoMapUpToGroup`. -/
theorem isValuedIsoMapUpToGroup_def (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W) (f : V → V') :
    IsValuedIsoMapUpToGroup 𝔊 H H' f ↔
      ∃ (hf : Function.Bijective f) (σ : Equiv.Perm W), σ ∈ 𝔊 ∧
        ∀ e : Set.powersetCard V h,
          H'.coloring (powersetCardEquiv (Equiv.ofBijective f hf) h e) = σ (H.coloring e) :=
  Iff.rfl

/-- Characterization of `IsValuedIsoMapUpToGroup` when an equivalence `f : V ≃ V'` is given. -/
theorem isValuedIsoMapUpToGroup_equiv_iff (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W) (f : V ≃ V') :
    IsValuedIsoMapUpToGroup 𝔊 H H' f ↔
      ∃ σ ∈ 𝔊, ∀ e : Set.powersetCard V h,
        H'.coloring (powersetCardEquiv f h e) = σ (H.coloring e) := by
  constructor
  · rintro ⟨hf, σ, hσ, hcol⟩
    refine ⟨σ, hσ, fun e ↦ ?_⟩
    have hEq : powersetCardEquiv f h e = powersetCardEquiv (Equiv.ofBijective f hf) h e := by
      ext x
      simp [powersetCardEquiv_val]
    rw [hEq]
    exact hcol e
  · rintro ⟨σ, hσ, hcol⟩
    refine ⟨f.bijective, σ, hσ, fun e ↦ ?_⟩
    have hEq : powersetCardEquiv (Equiv.ofBijective f f.bijective) h e =
        powersetCardEquiv f h e := by
      ext x
      simp [powersetCardEquiv_val]
    rw [hEq]
    exact hcol e

/-- Two `W`-valued `h`-uniform hypergraphs `H` and `H'` are isomorphic up to `𝔊` if there exists
a vertex map `f : V → V'` satisfying `IsValuedIsoMapUpToGroup 𝔊 H H' f`. -/
def IsValuedIsoUpToGroup (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W) : Prop :=
  ∃ f : V → V', IsValuedIsoMapUpToGroup 𝔊 H H' f

/-- Definitional unfolding of `IsValuedIsoUpToGroup`. -/
theorem isValuedIsoUpToGroup_def (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W) :
    IsValuedIsoUpToGroup 𝔊 H H' ↔ ∃ f : V → V', IsValuedIsoMapUpToGroup 𝔊 H H' f :=
  Iff.rfl

/-- Characterization of `IsValuedIsoUpToGroup` via equivalences `f : V ≃ V'` and `σ ∈ 𝔊`. -/
@[simp, grind =]
theorem isValuedIsoUpToGroup_iff (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W) :
    IsValuedIsoUpToGroup 𝔊 H H' ↔
      ∃ (f : V ≃ V') (σ : Equiv.Perm W), σ ∈ 𝔊 ∧
        ∀ e : Set.powersetCard V h,
          H'.coloring (powersetCardEquiv f h e) = σ (H.coloring e) := by
  constructor
  · rintro ⟨f, hf, σ, hσ, hcol⟩
    exact ⟨Equiv.ofBijective f hf, σ, hσ, hcol⟩
  · rintro ⟨f, σ, hσ, hcol⟩
    exact ⟨f, (isValuedIsoMapUpToGroup_equiv_iff 𝔊 H H' f).mpr ⟨σ, hσ, hcol⟩⟩

/-- Reflexivity of `IsValuedIsoUpToGroup 𝔊`. -/
@[refl]
theorem IsValuedIsoUpToGroup.refl (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) : IsValuedIsoUpToGroup 𝔊 H H :=
  (isValuedIsoUpToGroup_iff 𝔊 H H).mpr ⟨Equiv.refl V, 1, 𝔊.one_mem, fun e ↦ by
    have hEq : powersetCardEquiv (Equiv.refl V) h e = e := by
      ext x
      simp [powersetCardEquiv_val]
    rw [hEq]
    rfl⟩

/-- Symmetry of `IsValuedIsoUpToGroup 𝔊`. -/
@[symm]
theorem IsValuedIsoUpToGroup.symm {𝔊 : Subgroup (Equiv.Perm W)}
    {H : ValuedHypergraph h V W} {H' : ValuedHypergraph h V' W}
    (hiso : IsValuedIsoUpToGroup 𝔊 H H') : IsValuedIsoUpToGroup 𝔊 H' H := by
  rw [isValuedIsoUpToGroup_iff] at hiso ⊢
  obtain ⟨f, σ, hσ, hcol⟩ := hiso
  refine ⟨f.symm, σ⁻¹, 𝔊.inv_mem hσ, fun e' ↦ ?_⟩
  let e : Set.powersetCard V h := powersetCardEquiv f.symm h e'
  have hback : powersetCardEquiv f h e = e' := by
    ext x
    simp [e, powersetCardEquiv_val]
  have heq : σ⁻¹ (H'.coloring e') = H.coloring e := by
    have hc := congrArg (fun w ↦ σ⁻¹ w) (hcol e)
    simpa [hback] using hc
  exact heq.symm

/-- Transitivity of `IsValuedIsoUpToGroup 𝔊`. -/
theorem IsValuedIsoUpToGroup.trans {𝔊 : Subgroup (Equiv.Perm W)}
    {H₁ : ValuedHypergraph h V W} {H₂ : ValuedHypergraph h V' W}
    {H₃ : ValuedHypergraph h V'' W}
    (h₁₂ : IsValuedIsoUpToGroup 𝔊 H₁ H₂) (h₂₃ : IsValuedIsoUpToGroup 𝔊 H₂ H₃) :
    IsValuedIsoUpToGroup 𝔊 H₁ H₃ := by
  rw [isValuedIsoUpToGroup_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨f₁, σ₁, hσ₁, hcol₁⟩ := h₁₂
  obtain ⟨f₂, σ₂, hσ₂, hcol₂⟩ := h₂₃
  refine ⟨f₁.trans f₂, σ₂ * σ₁, 𝔊.mul_mem hσ₂ hσ₁, fun e ↦ ?_⟩
  have hcomp : powersetCardEquiv (f₁.trans f₂) h e =
      powersetCardEquiv f₂ h (powersetCardEquiv f₁ h e) := by
    ext x
    simp only [Set.powersetCard.mem_coe_iff, powersetCardEquiv_val, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.coe_trans, Function.comp_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨f₁ a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [hcomp, hcol₂, hcol₁]
  rfl

/-- Congruence along a vertex equivalence `f : V ≃ V'` preserves `IsValuedIsoUpToGroup 𝔊`. -/
theorem IsValuedIsoUpToGroup.of_equiv (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) (f : V ≃ V') :
    IsValuedIsoUpToGroup 𝔊 H
      { coloring := fun e' ↦ H.coloring (powersetCardEquiv f.symm h e') } := by
  rw [isValuedIsoUpToGroup_iff]
  refine ⟨f, 1, 𝔊.one_mem, fun e ↦ ?_⟩
  have hback : powersetCardEquiv f.symm h (powersetCardEquiv f h e) = e := by
    ext x
    simp [powersetCardEquiv_val]
  simp [hback]

/-- Two `W`-valued `h`-uniform hypergraphs `H, H'` on the same vertex type `V` are equal up to
`𝔊` if there exists `σ ∈ 𝔊` such that `H'.coloring = σ ∘ H.coloring`. -/
def IsValuedEqUpToGroup (𝔊 : Subgroup (Equiv.Perm W))
    (H H' : ValuedHypergraph h V W) : Prop :=
  ∃ σ ∈ 𝔊, ∀ e : Set.powersetCard V h, H'.coloring e = σ (H.coloring e)

/-- Definitional unfolding of `IsValuedEqUpToGroup`. -/
theorem isValuedEqUpToGroup_def (𝔊 : Subgroup (Equiv.Perm W))
    (H H' : ValuedHypergraph h V W) :
    IsValuedEqUpToGroup 𝔊 H H' ↔
      ∃ σ ∈ 𝔊, ∀ e : Set.powersetCard V h, H'.coloring e = σ (H.coloring e) :=
  Iff.rfl

/-- Characterization of `IsValuedEqUpToGroup` via `IsValuedIsoMapUpToGroup · · · id`. -/
@[simp, grind =]
theorem isValuedEqUpToGroup_iff_isoMap_id (𝔊 : Subgroup (Equiv.Perm W))
    (H H' : ValuedHypergraph h V W) :
    IsValuedEqUpToGroup 𝔊 H H' ↔ IsValuedIsoMapUpToGroup 𝔊 H H' id := by
  constructor
  · rintro ⟨σ, hσ, hcol⟩
    refine ⟨Function.bijective_id, σ, hσ, fun e ↦ ?_⟩
    have hEq : powersetCardEquiv (Equiv.ofBijective id Function.bijective_id) h e = e := by
      ext x
      simp only [Set.powersetCard.mem_coe_iff, powersetCardEquiv_val, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.ofBijective_apply, id_eq]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [hEq]
    exact hcol e
  · rintro ⟨hf, σ, hσ, hcol⟩
    refine ⟨σ, hσ, fun e ↦ ?_⟩
    have hEq : powersetCardEquiv (Equiv.ofBijective id hf) h e = e := by
      ext x
      simp only [Set.powersetCard.mem_coe_iff, powersetCardEquiv_val, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.ofBijective_apply, id_eq]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hc := hcol e
    rwa [hEq] at hc

/-- Reflexivity of `IsValuedEqUpToGroup 𝔊`. -/
@[refl]
theorem IsValuedEqUpToGroup.refl (𝔊 : Subgroup (Equiv.Perm W))
    (H : ValuedHypergraph h V W) : IsValuedEqUpToGroup 𝔊 H H :=
  ⟨1, 𝔊.one_mem, fun _ ↦ rfl⟩

/-- Symmetry of `IsValuedEqUpToGroup 𝔊`. -/
@[symm]
theorem IsValuedEqUpToGroup.symm {𝔊 : Subgroup (Equiv.Perm W)}
    {H H' : ValuedHypergraph h V W}
    (heq : IsValuedEqUpToGroup 𝔊 H H') : IsValuedEqUpToGroup 𝔊 H' H := by
  obtain ⟨σ, hσ, hcol⟩ := heq
  refine ⟨σ⁻¹, 𝔊.inv_mem hσ, fun e ↦ ?_⟩
  rw [hcol e]
  exact (σ.symm_apply_apply (H.coloring e)).symm

/-- Transitivity of `IsValuedEqUpToGroup 𝔊`. -/
theorem IsValuedEqUpToGroup.trans {𝔊 : Subgroup (Equiv.Perm W)}
    {H₁ H₂ H₃ : ValuedHypergraph h V W}
    (h₁₂ : IsValuedEqUpToGroup 𝔊 H₁ H₂) (h₂₃ : IsValuedEqUpToGroup 𝔊 H₂ H₃) :
    IsValuedEqUpToGroup 𝔊 H₁ H₃ := by
  obtain ⟨σ₁, hσ₁, hcol₁⟩ := h₁₂
  obtain ⟨σ₂, hσ₂, hcol₂⟩ := h₂₃
  refine ⟨σ₂ * σ₁, 𝔊.mul_mem hσ₂ hσ₁, fun e ↦ ?_⟩
  rw [hcol₂ e, hcol₁ e]
  rfl

/-- Equality up to `𝔊` implies isomorphy up to `𝔊`. -/
theorem IsValuedEqUpToGroup.isValuedIsoUpToGroup {𝔊 : Subgroup (Equiv.Perm W)}
    {H H' : ValuedHypergraph h V W} (heq : IsValuedEqUpToGroup 𝔊 H H') :
    IsValuedIsoUpToGroup 𝔊 H H' :=
  ⟨id, (isValuedEqUpToGroup_iff_isoMap_id 𝔊 H H').mp heq⟩

/-- Two `W`-valued `h`-uniform hypergraphs `H, H'` on `V` are `k`-hypomorphic up to `𝔊` if for
every `k`-element subset `K : Set.powersetCard V k`, `H.induce (K : Set V)` and
`H'.induce (K : Set V)` are isomorphic up to `𝔊`. -/
def IsValuedKHypomorphicUpToGroup (𝔊 : Subgroup (Equiv.Perm W)) (k : ℕ)
    (H H' : ValuedHypergraph h V W) : Prop :=
  ∀ K : Set.powersetCard V k,
    IsValuedIsoUpToGroup 𝔊 (H.induce (K : Set V)) (H'.induce (K : Set V))

/-- Definitional unfolding of `IsValuedKHypomorphicUpToGroup`. -/
theorem isValuedKHypomorphicUpToGroup_def (𝔊 : Subgroup (Equiv.Perm W)) (k : ℕ)
    (H H' : ValuedHypergraph h V W) :
    IsValuedKHypomorphicUpToGroup 𝔊 k H H' ↔
      ∀ K : Set.powersetCard V k,
        IsValuedIsoUpToGroup 𝔊 (H.induce (K : Set V)) (H'.induce (K : Set V)) :=
  Iff.rfl

/-- Equivalence between `Set.powersetCard V k` and `kSubsetsOn (Set.univ : Set V) k`. -/
theorem isValuedKHypomorphicUpToGroup_iff_kSubsetsOn (𝔊 : Subgroup (Equiv.Perm W)) (k : ℕ)
    (H H' : ValuedHypergraph h V W) :
    IsValuedKHypomorphicUpToGroup 𝔊 k H H' ↔
      ∀ K ∈ kSubsetsOn (Set.univ : Set V) k, IsValuedIsoUpToGroup 𝔊 (H.induce K) (H'.induce K) := by
  constructor
  · intro hhyp K hK
    have hp : (K : Set V).Finite := hK.2.1
    let K' : Set.powersetCard V k := ⟨hp.toFinset, by
      rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card _ hp]
      exact hK.2.2⟩
    have hK' : (K' : Set V) = K := Set.Finite.coe_toFinset hp
    rw [← hK']
    exact hhyp K'
  · intro hhyp K
    have hKmem : (K : Set V) ∈ kSubsetsOn (Set.univ : Set V) k :=
      ⟨Set.subset_univ _, (K : Finset V).finite_toSet, Set.powersetCard.ncard_eq K⟩
    exact hhyp (K : Set V) hKmem

/-- Reflexivity of `IsValuedKHypomorphicUpToGroup 𝔊 k`. -/
@[refl]
theorem IsValuedKHypomorphicUpToGroup.refl (𝔊 : Subgroup (Equiv.Perm W)) (k : ℕ)
    (H : ValuedHypergraph h V W) : IsValuedKHypomorphicUpToGroup 𝔊 k H H :=
  fun K ↦ IsValuedIsoUpToGroup.refl 𝔊 (H.induce (K : Set V))

/-- Symmetry of `IsValuedKHypomorphicUpToGroup 𝔊 k`. -/
@[symm]
theorem IsValuedKHypomorphicUpToGroup.symm {𝔊 : Subgroup (Equiv.Perm W)} {k : ℕ}
    {H H' : ValuedHypergraph h V W}
    (hhyp : IsValuedKHypomorphicUpToGroup 𝔊 k H H') :
    IsValuedKHypomorphicUpToGroup 𝔊 k H' H :=
  fun K ↦ (hhyp K).symm

/-- Transitivity of `IsValuedKHypomorphicUpToGroup 𝔊 k`. -/
theorem IsValuedKHypomorphicUpToGroup.trans {𝔊 : Subgroup (Equiv.Perm W)} {k : ℕ}
    {H₁ H₂ H₃ : ValuedHypergraph h V W}
    (h₁₂ : IsValuedKHypomorphicUpToGroup 𝔊 k H₁ H₂)
    (h₂₃ : IsValuedKHypomorphicUpToGroup 𝔊 k H₂ H₃) :
    IsValuedKHypomorphicUpToGroup 𝔊 k H₁ H₃ :=
  fun K ↦ (h₁₂ K).trans (h₂₃ K)

end GroupRelations

end ValuedHypergraphDefs

/-! ### 2. Complementation Bridges (`Bool` and `Fin n → ZMod 2`) -/

section ComplementationBridges

private lemma bool_perm_eq_one_or_not (σ : Equiv.Perm Bool) :
    σ = 1 ∨ σ = Equiv.swap false true := by
  by_cases h0 : σ false = false
  · left
    ext b
    cases b
    · exact h0
    · by_contra h1
      have h1f : σ true = false := Bool.eq_false_iff.mpr h1
      exact Bool.false_ne_true (σ.injective (h0.trans h1f.symm))
  · right
    have h0t : σ false = true := by
      cases h : σ false
      · exact (h0 h).elim
      · rfl
    ext b
    cases b
    · simp [h0t]
    · by_contra h1
      have h1t : σ true = true := Bool.ne_false_iff.mp (by simpa using h1)
      exact Bool.false_ne_true (σ.injective (h0t.trans h1t.symm))

private lemma powersetCard_to_kSubsetsOn {V : Type*} {h : ℕ} (e : Set.powersetCard V h) :
    ((e : Finset V) : Set V) ∈ kSubsetsOn (Set.univ : Set V) h :=
  ⟨Set.subset_univ _, (e : Finset V).finite_toSet, Set.powersetCard.ncard_eq e⟩

/-- A hypergraph `H : Hypergraph V` yields a `Bool`-valued `h`-uniform hypergraph sending
`e : Set.powersetCard V h` to `decide ((e : Set V) ∈ E(H))`. -/
noncomputable def hypergraphToValued (h : ℕ) {V : Type*} (H : Hypergraph V) :
    ValuedHypergraph h V Bool where
  coloring e := by classical exact decide (((e : Finset V) : Set V) ∈ E(H))

/-- Definitional unfolding of `hypergraphToValued`. -/
theorem hypergraphToValued_def (h : ℕ) {V : Type*} (H : Hypergraph V) :
    hypergraphToValued h H =
      { coloring := fun e ↦ by classical exact decide (((e : Finset V) : Set V) ∈ E(H)) } :=
  rfl

/-- Evaluation of `(hypergraphToValued h H).coloring` on `e : Set.powersetCard V h`. -/
@[simp, grind =]
theorem hypergraphToValued_coloring (h : ℕ) {V : Type*} (H : Hypergraph V)
    (e : Set.powersetCard V h) :
    (hypergraphToValued h H).coloring e =
      by classical exact decide (((e : Finset V) : Set V) ∈ E(H)) :=
  rfl

/-- Complementing an `h`-uniform hypergraph with `V(H) = Set.univ` corresponds to applying
`Equiv.swap false true` (`Bool.not`) to the coloring of `hypergraphToValued h H`. -/
theorem hypergraphToValued_ucompl {h : ℕ} {V : Type*} {H : Hypergraph V}
    (hV : V(H) = Set.univ) (e : Set.powersetCard V h) :
    (hypergraphToValued h (ucompl h H)).coloring e =
      Equiv.swap false true ((hypergraphToValued h H).coloring e) := by
  classical
  simp only [hypergraphToValued_coloring, mem_ucompl_edgeSet_iff, hV]
  have he : ((e : Finset V) : Set V) ∈ kSubsetsOn (Set.univ : Set V) h :=
    powersetCard_to_kSubsetsOn e
  have hmem : decide (((e : Finset V) : Set V) ∈ kSubsetsOn (Set.univ : Set V) h ∧
      ((e : Finset V) : Set V) ∉ E(H)) =
      !decide (((e : Finset V) : Set V) ∈ E(H)) := by
    by_cases hE : ((e : Finset V) : Set V) ∈ E(H)
    · simp only [hE, not_true_eq_false, and_false, decide_false, decide_true, Bool.not_true]
    · simp only [he, hE, not_false_eq_true, and_self, decide_true, decide_false, Bool.not_false]
  change decide (((e : Finset V) : Set V) ∈ kSubsetsOn (Set.univ : Set V) h ∧
      ((e : Finset V) : Set V) ∉ E(H)) =
      Equiv.swap false true (decide (((e : Finset V) : Set V) ∈ E(H)))
  rw [hmem]
  cases decide (((e : Finset V) : Set V) ∈ E(H)) <;> decide

private theorem isIso_iff_valued_one {h : ℕ} {V V' : Type*}
    {H : Hypergraph V} {H' : Hypergraph V'}
    (hVH : V(H) = Set.univ) (hVH' : V(H') = Set.univ)
    (hHu : H.IsUniform h) (hH'u : H'.IsUniform h) :
    IsIso H H' ↔
      IsValuedIsoUpToGroup (⊥ : Subgroup (Equiv.Perm Bool))
        (hypergraphToValued h H) (hypergraphToValued h H') := by
  classical
  rw [isIso_iff, isValuedIsoUpToGroup_iff]
  constructor
  · rintro ⟨φ⟩
    let f : V ≃ V' :=
      (Equiv.Set.univ V).symm.trans ((Set.equivOfEq hVH.symm).trans
        (φ.toEquiv.trans ((Set.equivOfEq hVH').trans (Equiv.Set.univ V'))))
    refine ⟨f, 1, Subgroup.one_mem _, fun e ↦ ?_⟩
    simp only [hypergraphToValued_coloring, Equiv.Perm.coe_one, id_eq, decide_eq_decide]
    have hmap : Hypergraph.mapSet φ.toEquiv ((e : Finset V) : Set V) =
        ((powersetCardEquiv f h e : Finset V') : Set V') := by
      ext y
      simp only [Hypergraph.mem_mapSet_iff, SetLike.mem_coe, powersetCardEquiv_val,
        Finset.coe_map, Set.mem_image, Set.powersetCard.mem_coe_iff,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hVH ▸ Set.mem_univ x⟩, hx, rfl⟩
    rw [← hmap]
    exact φ.mapSet_mem_edgeSet_iff (hVH ▸ Set.subset_univ _)
  · rintro ⟨f, σ, hσ, hcol⟩
    rw [Subgroup.mem_bot] at hσ
    subst hσ
    let eV : V(H) ≃ V(H') :=
      (Set.equivOfEq hVH).trans ((Equiv.Set.univ V).trans
        (f.trans ((Equiv.Set.univ V').symm.trans (Set.equivOfEq hVH'.symm))))
    refine ⟨⟨eV, Set.ext fun s ↦ ?_⟩⟩
    simp only [Set.mem_image]
    constructor
    · rintro ⟨t, htE, rfl⟩
      have htu : t ∈ kSubsetsOn (Set.univ : Set V) h :=
        hVH ▸ isUniform_iff_edgeSet_subset_kSubsetsOn.mp hHu htE
      let e0 : Set.powersetCard V h :=
        ⟨htu.2.1.toFinset, by
          rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card _ htu.2.1]
          exact htu.2.2⟩
      have he0 : ((e0 : Finset V) : Set V) = t := Set.Finite.coe_toFinset htu.2.1
      have hmap : Hypergraph.mapSet eV t = ((powersetCardEquiv f h e0 : Finset V') : Set V') := by
        ext y
        simp only [Hypergraph.mem_mapSet_iff, SetLike.mem_coe, powersetCardEquiv_val,
          Finset.coe_map, Set.mem_image, Set.powersetCard.mem_coe_iff,
          Equiv.coe_toEmbedding]
        rw [← he0]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hVH ▸ Set.mem_univ x⟩, hx, rfl⟩
      have hc := hcol e0
      simp only [hypergraphToValued_coloring, Equiv.Perm.coe_one, id_eq, decide_eq_decide] at hc
      rw [hmap, hc, he0]
      exact htE
    · intro hsE
      have hsu : s ∈ kSubsetsOn (Set.univ : Set V') h :=
        hVH' ▸ isUniform_iff_edgeSet_subset_kSubsetsOn.mp hH'u hsE
      let e1 : Set.powersetCard V' h :=
        ⟨hsu.2.1.toFinset, by
          rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card _ hsu.2.1]
          exact hsu.2.2⟩
      have he1 : ((e1 : Finset V') : Set V') = s := Set.Finite.coe_toFinset hsu.2.1
      let e0 : Set.powersetCard V h := powersetCardEquiv f.symm h e1
      have hfback : powersetCardEquiv f h e0 = e1 := by
        ext x
        simp [e0, powersetCardEquiv_val]
      have hc := hcol e0
      simp only [hypergraphToValued_coloring, Equiv.Perm.coe_one, id_eq, decide_eq_decide,
        hfback, he1] at hc
      refine ⟨((e0 : Finset V) : Set V), hc.mp hsE, ?_⟩
      ext y
      simp only [Hypergraph.mem_mapSet_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← he1]
        have hx' : f x.1 ∈ ((e1 : Finset V') : Set V') := by
          simpa [e0, powersetCardEquiv_val] using hx
        exact hx'
      · intro hy
        rw [← he1] at hy
        refine ⟨⟨f.symm y, hVH ▸ Set.mem_univ _⟩, ?_, by simp [eV]⟩
        simpa [e0, powersetCardEquiv_val] using hy

/-- On full vertex sets `V(H) = Set.univ` and `V(H') = Set.univ`, `h`-uniform hypergraph
isomorphism up to complementation is equivalent to valued isomorphism up to `⊤ : Subgroup
(Equiv.Perm Bool)` under `hypergraphToValued`. -/
theorem isValuedIsoUpToGroup_top_iff_isIsoUpToCompl {h : ℕ} {V V' : Type*}
    {H : Hypergraph V} {H' : Hypergraph V'}
    (hVH : V(H) = Set.univ) (hVH' : V(H') = Set.univ)
    (hHu : H.IsUniform h) (hH'u : H'.IsUniform h) :
    IsValuedIsoUpToGroup (⊤ : Subgroup (Equiv.Perm Bool))
        (hypergraphToValued h H) (hypergraphToValued h H') ↔
      IsIsoUpToCompl h H H' := by
  rw [isValuedIsoUpToGroup_iff, isIsoUpToCompl_iff]
  constructor
  · rintro ⟨f, σ, -, hcol⟩
    rcases bool_perm_eq_one_or_not σ with rfl | rfl
    · left
      exact (isIso_iff_valued_one hVH hVH' hHu hH'u).mpr
        (isValuedIsoUpToGroup_iff _ _ _ |>.mpr ⟨f, 1, Subgroup.one_mem _, hcol⟩)
    · right
      refine (isIso_iff_valued_one hVH (ucompl_vertexSet h H' ▸ hVH') hHu
        (isUniform_ucompl h H')).mpr ?_
      rw [isValuedIsoUpToGroup_iff]
      refine ⟨f, 1, Subgroup.one_mem _, fun e ↦ ?_⟩
      simp only [Equiv.Perm.coe_one, id_eq]
      rw [hypergraphToValued_ucompl hVH', hcol e, Equiv.swap_apply_self]
  · rintro (hiso | hiso)
    · obtain ⟨f, σ, hσ, hcol⟩ := (isValuedIsoUpToGroup_iff _ _ _).mp
        ((isIso_iff_valued_one hVH hVH' hHu hH'u).mp hiso)
      exact ⟨f, σ, Subgroup.mem_top _, hcol⟩
    · obtain ⟨f, σ, hσ, hcol⟩ := (isValuedIsoUpToGroup_iff _ _ _).mp
        ((isIso_iff_valued_one hVH (ucompl_vertexSet h H' ▸ hVH') hHu
          (isUniform_ucompl h H')).mp hiso)
      rw [Subgroup.mem_bot] at hσ
      subst hσ
      refine ⟨f, Equiv.swap false true, Subgroup.mem_top _, fun e ↦ ?_⟩
      have hc := hcol e
      simp only [Equiv.Perm.coe_one, id_eq] at hc
      rw [hypergraphToValued_ucompl hVH'] at hc
      have hc' := congrArg (Equiv.swap false true) hc
      simpa using hc'

/-- On full vertex sets `V(H) = Set.univ` and `V(H') = Set.univ`, `h`-uniform hypergraph
equality up to complementation is equivalent to valued equality up to `⊤ : Subgroup
(Equiv.Perm Bool)` under `hypergraphToValued`. -/
theorem isValuedEqUpToGroup_top_iff_isEqUpToCompl {h : ℕ} {V : Type*}
    {H H' : Hypergraph V} (hVH : V(H) = Set.univ) (hVH' : V(H') = Set.univ)
    (hHu : H.IsUniform h) (hH'u : H'.IsUniform h) :
    IsValuedEqUpToGroup (⊤ : Subgroup (Equiv.Perm Bool))
        (hypergraphToValued h H) (hypergraphToValued h H') ↔
      IsEqUpToCompl h H H' := by
  classical
  rw [isValuedEqUpToGroup_def, isEqUpToCompl_iff]
  constructor
  · rintro ⟨σ, -, hcol⟩
    refine ⟨hVH.trans hVH'.symm, ?_⟩
    rcases bool_perm_eq_one_or_not σ with rfl | rfl
    · left
      refine ext_of_isUniform_edgeInd (hVH.trans hVH'.symm) hHu hH'u fun A hA ↦ ?_
      rw [hVH] at hA
      let e : Set.powersetCard V h :=
        ⟨hA.2.1.toFinset, by
          rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card _ hA.2.1]
          exact hA.2.2⟩
      have he : ((e : Finset V) : Set V) = A := Set.Finite.coe_toFinset hA.2.1
      have hc := hcol e
      simp only [hypergraphToValued_coloring, Equiv.Perm.coe_one, id_eq, decide_eq_decide,
        he] at hc
      exact edgeInd_eq_edgeInd_iff.mpr hc.symm
    · right
      refine ext_of_isUniform_edgeInd (hVH.trans (ucompl_vertexSet h H' ▸ hVH').symm) hHu
        (isUniform_ucompl h H') fun A hA ↦ ?_
      rw [hVH] at hA
      let e : Set.powersetCard V h :=
        ⟨hA.2.1.toFinset, by
          rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card _ hA.2.1]
          exact hA.2.2⟩
      have he : ((e : Finset V) : Set V) = A := Set.Finite.coe_toFinset hA.2.1
      have hc := hcol e
      rw [← Equiv.swap_apply_eq_iff, ← hypergraphToValued_ucompl hVH' e] at hc
      simp only [hypergraphToValued_coloring, decide_eq_decide, he] at hc
      exact edgeInd_eq_edgeInd_iff.mpr hc.symm
  · rintro ⟨-, hEq | hCompl⟩
    · subst hEq
      exact ⟨1, Subgroup.mem_top _, fun _ ↦ rfl⟩
    · subst hCompl
      exact ⟨Equiv.swap false true, Subgroup.mem_top _, fun e ↦
        (hypergraphToValued_ucompl hVH' e).symm ▸ (Equiv.swap_apply_self _ _ _).symm⟩

private lemma transportToUniv_induce_valued_equiv {h : ℕ} {V : Type*}
    {H : Hypergraph V} (hVH : V(H) = Set.univ) (K : Set V) :
    ∀ e : Set.powersetCard ↥K h,
      (hypergraphToValued h
          ((H.induce K).transportToUniv
            (Set.equivOfEq (induce_vertexSet_of_subset (hVH ▸ Set.subset_univ K))))).coloring e =
        ((hypergraphToValued h H).induce K).coloring e := by
  classical
  have hVK : V(H.induce K) = K := induce_vertexSet_of_subset (hVH ▸ Set.subset_univ K)
  let eH : V(H.induce K) ≃ ↥K := Set.equivOfEq hVK
  let φ := (H.induce K).transportToUnivIso eH
  intro e
  simp only [hypergraphToValued_coloring, ValuedHypergraph.induce_coloring, decide_eq_decide]
  let s : Set V :=
    ((Set.powersetCard.map h (Function.Embedding.subtype (· ∈ K)) e : Finset V) : Set V)
  have hsK : s ⊆ K := by
    intro x hx
    simp only [s, SetLike.mem_coe, Set.powersetCard.val_map, Finset.coe_map, Set.mem_image,
      Set.powersetCard.mem_coe_iff, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hsV : s ⊆ V(H.induce K) := by rw [hVK]; exact hsK
  have hmap : Hypergraph.mapSet φ.toEquiv s = ((e : Finset ↥K) : Set ↥K) := by
    ext z
    simp only [Hypergraph.mem_mapSet_iff, SetLike.mem_coe, Set.powersetCard.mem_coe_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simp only [s, SetLike.mem_coe, Set.powersetCard.val_map, Finset.coe_map, Set.mem_image,
        Set.powersetCard.mem_coe_iff, Function.Embedding.coe_subtype] at ha
      obtain ⟨b, hb, hba⟩ := ha
      have hφeq : φ.toEquiv a = eH a := rfl
      rw [hφeq]
      have hzb : ((eH a : ↥K) : V) = (b : V) := hba.symm
      exact Subtype.ext hzb ▸ hb
    · intro hz
      have hzV : z.1 ∈ V(H.induce K) := by rw [hVK]; exact z.2
      refine ⟨⟨z.1, hzV⟩, ?_, ?_⟩
      · simp only [s, SetLike.mem_coe, Set.powersetCard.val_map, Finset.coe_map, Set.mem_image,
          Set.powersetCard.mem_coe_iff, Function.Embedding.coe_subtype]
        exact ⟨z, hz, rfl⟩
      · rfl
  rw [← hmap, φ.mapSet_mem_edgeSet_iff hsV, Hypergraph.mem_induce_edgeSet_iff]
  exact ⟨fun ⟨hE, _⟩ ↦ hE, fun hE ↦ ⟨hE, hsK⟩⟩

/-- On full vertex sets `V(H) = Set.univ` and `V(H') = Set.univ`, `k`-hypomorphy up to
complementation of `h`-uniform hypergraphs is equivalent to valued `k`-hypomorphy up to
`⊤ : Subgroup (Equiv.Perm Bool)` under `hypergraphToValued`. -/
theorem isValuedKHypomorphicUpToGroup_top_iff_isKHypomorphicUpToCompl {h k : ℕ} {V : Type*}
    {H H' : Hypergraph V} (hVH : V(H) = Set.univ) (hVH' : V(H') = Set.univ)
    (hHu : H.IsUniform h) (hH'u : H'.IsUniform h) :
    IsValuedKHypomorphicUpToGroup (⊤ : Subgroup (Equiv.Perm Bool)) k
        (hypergraphToValued h H) (hypergraphToValued h H') ↔
      IsKHypomorphicUpToCompl h k H H' := by
  rw [isValuedKHypomorphicUpToGroup_iff_kSubsetsOn, isKHypomorphicUpToCompl_iff, hVH, hVH']
  refine ⟨fun hhyp ↦ ⟨rfl, fun K hK ↦ ?_⟩, fun ⟨_, hhyp⟩ K hK ↦ ?_⟩
  · have hiso := hhyp K hK
    have hVHK : V(H.induce K) = K := induce_vertexSet_of_subset (hVH ▸ Set.subset_univ K)
    have hVH'K : V(H'.induce K) = K := induce_vertexSet_of_subset (hVH' ▸ Set.subset_univ K)
    let eH : V(H.induce K) ≃ ↥K := Set.equivOfEq hVHK
    let eH' : V(H'.induce K) ≃ ↥K := Set.equivOfEq hVH'K
    let H₀ := (H.induce K).transportToUniv eH
    let H'₀ := (H'.induce K).transportToUniv eH'
    have hH₀u : H₀.IsUniform h := (H.induce K).transportToUnivIso eH |>.isUniform
      (isUniform_induce hHu K)
    have hH'₀u : H'₀.IsUniform h := (H'.induce K).transportToUnivIso eH' |>.isUniform
      (isUniform_induce hH'u K)
    have h0 : IsValuedIsoUpToGroup (⊤ : Subgroup (Equiv.Perm Bool))
        (hypergraphToValued h H₀) (hypergraphToValued h H'₀) := by
      rw [isValuedIsoUpToGroup_iff] at hiso ⊢
      obtain ⟨f, σ, hσ, hcol⟩ := hiso
      refine ⟨f, σ, hσ, fun e ↦ ?_⟩
      rw [transportToUniv_induce_valued_equiv hVH K,
        transportToUniv_induce_valued_equiv hVH' K]
      exact hcol e
    have hiso0 := (isValuedIsoUpToGroup_top_iff_isIsoUpToCompl (rfl : V(H₀) = Set.univ)
      (rfl : V(H'₀) = Set.univ) hH₀u hH'₀u).mp h0
    have hLiso : IsIso (H.induce K) H₀ := ⟨(H.induce K).transportToUnivIso eH⟩
    have hRiso : IsIso (H'.induce K) H'₀ := ⟨(H'.induce K).transportToUnivIso eH'⟩
    rcases hiso0 with hiso1 | hiso2
    · exact Or.inl ((hLiso.trans hiso1).trans hRiso.symm)
    · exact Or.inr ((hLiso.trans hiso2).trans (hRiso.ucompl h).symm)
  · have hiso := hhyp K hK
    have hVHK : V(H.induce K) = K := induce_vertexSet_of_subset (hVH ▸ Set.subset_univ K)
    have hVH'K : V(H'.induce K) = K := induce_vertexSet_of_subset (hVH' ▸ Set.subset_univ K)
    let eH : V(H.induce K) ≃ ↥K := Set.equivOfEq hVHK
    let eH' : V(H'.induce K) ≃ ↥K := Set.equivOfEq hVH'K
    let H₀ := (H.induce K).transportToUniv eH
    let H'₀ := (H'.induce K).transportToUniv eH'
    have hH₀u : H₀.IsUniform h := (H.induce K).transportToUnivIso eH |>.isUniform
      (isUniform_induce hHu K)
    have hH'₀u : H'₀.IsUniform h := (H'.induce K).transportToUnivIso eH' |>.isUniform
      (isUniform_induce hH'u K)
    have hLiso : IsIso (H.induce K) H₀ := ⟨(H.induce K).transportToUnivIso eH⟩
    have hRiso : IsIso (H'.induce K) H'₀ := ⟨(H'.induce K).transportToUnivIso eH'⟩
    have hiso0 : IsIsoUpToCompl h H₀ H'₀ := by
      rcases hiso with h1 | h2
      · exact Or.inl ((hLiso.symm.trans h1).trans hRiso)
      · exact Or.inr ((hLiso.symm.trans h2).trans (hRiso.ucompl h))
    have h0 := (isValuedIsoUpToGroup_top_iff_isIsoUpToCompl (rfl : V(H₀) = Set.univ)
      (rfl : V(H'₀) = Set.univ) hH₀u hH'₀u).mpr hiso0
    rw [isValuedIsoUpToGroup_iff] at h0 ⊢
    obtain ⟨f, σ, hσ, hcol⟩ := h0
    refine ⟨f, σ, hσ, fun e ↦ ?_⟩
    rw [← transportToUniv_induce_valued_equiv hVH K,
      ← transportToUniv_induce_valued_equiv hVH' K]
    exact hcol e

private lemma zmod_two_add_one_add_one (z : ZMod 2) : z + 1 + 1 = z := by
  fin_cases z
  · rfl
  · rfl

/-- The involution `u ↦ fun i ↦ u i + 1` on `Fin n → ZMod 2` representing complementation of an
`n`-tuple multigraph. -/
def multigraphComplPerm (n : ℕ) : Equiv.Perm (Fin n → ZMod 2) where
  toFun u := fun i ↦ u i + 1
  invFun u := fun i ↦ u i + 1
  left_inv u := by
    ext i
    exact zmod_two_add_one_add_one (u i)
  right_inv u := by
    ext i
    exact zmod_two_add_one_add_one (u i)

@[simp]
theorem multigraphComplPerm_apply (n : ℕ) (u : Fin n → ZMod 2) (i : Fin n) :
    multigraphComplPerm n u i = u i + 1 :=
  rfl

/-- `multigraphComplPerm n` is an involution (`^ 2 = 1`). -/
@[simp]
theorem multigraphComplPerm_sq (n : ℕ) : multigraphComplPerm n ^ 2 = 1 := by
  ext u i
  simp only [Equiv.Perm.coe_pow, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, multigraphComplPerm_apply, Equiv.Perm.coe_one]
  exact zmod_two_add_one_add_one (u i)

/-- The two-element subgroup of `Equiv.Perm (Fin n → ZMod 2)` generated by
`multigraphComplPerm n`. -/
def multigraphComplGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n → ZMod 2)) :=
  Subgroup.zpowers (multigraphComplPerm n)

/-- Every element of `multigraphComplGroup n` is either `1` or `multigraphComplPerm n`. -/
theorem mem_multigraphComplGroup_iff (n : ℕ) (σ : Equiv.Perm (Fin n → ZMod 2)) :
    σ ∈ multigraphComplGroup n ↔ σ = 1 ∨ σ = multigraphComplPerm n := by
  rw [multigraphComplGroup, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hsq : multigraphComplPerm n ^ 2 = 1 := multigraphComplPerm_sq n
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul]
      simp [hsq]
    · right
      rw [zpow_add, zpow_one, zpow_mul]
      simp [hsq]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

/-- The complement `\overline{G}` of a `(Fin n → ZMod 2)`-valued `2`-uniform hypergraph `G`. -/
def multigraphCompl {n : ℕ} {V : Type*} (G : ValuedHypergraph 2 V (Fin n → ZMod 2)) :
    ValuedHypergraph 2 V (Fin n → ZMod 2) where
  coloring e := multigraphComplPerm n (G.coloring e)

@[simp]
theorem multigraphCompl_coloring {n : ℕ} {V : Type*}
    (G : ValuedHypergraph 2 V (Fin n → ZMod 2)) (e : Set.powersetCard V 2) :
    (multigraphCompl G).coloring e = multigraphComplPerm n (G.coloring e) :=
  rfl

/-- Isomorphy up to `multigraphComplGroup n` is equivalent to ordinary valued isomorphism (with
trivial palette group `⊥`) to `G'` or to `multigraphCompl G'`. -/
theorem isValuedIsoUpToGroup_multigraphComplGroup_iff {n : ℕ} {V V' : Type*}
    (G : ValuedHypergraph 2 V (Fin n → ZMod 2))
    (G' : ValuedHypergraph 2 V' (Fin n → ZMod 2)) :
    IsValuedIsoUpToGroup (multigraphComplGroup n) G G' ↔
      IsValuedIsoUpToGroup ⊥ G G' ∨ IsValuedIsoUpToGroup ⊥ G (multigraphCompl G') := by
  rw [isValuedIsoUpToGroup_iff, isValuedIsoUpToGroup_iff, isValuedIsoUpToGroup_iff]
  constructor
  · rintro ⟨f, σ, hσ, hcol⟩
    rcases (mem_multigraphComplGroup_iff n σ).mp hσ with rfl | rfl
    · exact Or.inl ⟨f, 1, Subgroup.one_mem _, hcol⟩
    · refine Or.inr ⟨f, 1, Subgroup.one_mem _, fun e ↦ ?_⟩
      simp only [Equiv.Perm.coe_one, id_eq, multigraphCompl_coloring, hcol e]
      have hsq := congrArg (fun p : Equiv.Perm (Fin n → ZMod 2) ↦ p (G.coloring e))
        (multigraphComplPerm_sq n)
      simpa [pow_two] using hsq
  · rintro (⟨f, σ, hσ, hcol⟩ | ⟨f, σ, hσ, hcol⟩)
    · rw [Subgroup.mem_bot] at hσ
      subst hσ
      exact ⟨f, 1, (mem_multigraphComplGroup_iff n 1).mpr (Or.inl rfl), hcol⟩
    · rw [Subgroup.mem_bot] at hσ
      subst hσ
      refine ⟨f, multigraphComplPerm n,
        (mem_multigraphComplGroup_iff n _).mpr (Or.inr rfl), fun e ↦ ?_⟩
      have hc := hcol e
      simp only [Equiv.Perm.coe_one, id_eq, multigraphCompl_coloring] at hc
      have hc' := congrArg (multigraphComplPerm n) hc
      have hinv := congrArg (fun p : Equiv.Perm (Fin n → ZMod 2) ↦
        p (G'.coloring (powersetCardEquiv f 2 e))) (multigraphComplPerm_sq n)
      have hinv' : multigraphComplPerm n (multigraphComplPerm n
          (G'.coloring (powersetCardEquiv f 2 e))) =
          G'.coloring (powersetCardEquiv f 2 e) := by
        simpa [pow_two] using hinv
      exact hinv'.symm.trans hc'

end ComplementationBridges

/-! ### 3. Section 5.1 Negative Example on `V = ℕ`, `W = Fin 3`, `h = 2` -/

section NatThreeValuedExample

/-- Coloring for `natThreeValuedH`: `c({0,1}) = c({1,2}) = 0`, `c({0,2}) = 1`, `c(e) = 2`. -/
noncomputable def natThreeColoring (e : Set.powersetCard ℕ 2) : Fin 3 := by
  classical
  exact if ({0, 1} : Finset ℕ) = (e : Finset ℕ) ∨ ({1, 2} : Finset ℕ) = (e : Finset ℕ) then 0
    else if ({0, 2} : Finset ℕ) = (e : Finset ℕ) then 1 else 2

/-- Coloring for `natThreeValuedH'`: `c'({0,1}) = c'({0,2}) = 0`, `c'({1,2}) = 1`, `c'(e) = 2`. -/
noncomputable def natThreeColoring' (e : Set.powersetCard ℕ 2) : Fin 3 := by
  classical
  exact if ({0, 1} : Finset ℕ) = (e : Finset ℕ) ∨ ({0, 2} : Finset ℕ) = (e : Finset ℕ) then 0
    else if ({1, 2} : Finset ℕ) = (e : Finset ℕ) then 1 else 2

/-- First `Fin 3`-valued `2`-uniform hypergraph on `ℕ` in Section 5.1: `c({0,1}) = c({1,2}) = 0`,
`c({0,2}) = 1`, and `c(e) = 2` otherwise. -/
noncomputable def natThreeValuedH : ValuedHypergraph 2 ℕ (Fin 3) where
  coloring := natThreeColoring

/-- Second `Fin 3`-valued `2`-uniform hypergraph on `ℕ` in Section 5.1: `c'({0,1}) = c'({0,2}) = 0`,
`c'({1,2}) = 1`, and `c'(e) = 2` otherwise. -/
noncomputable def natThreeValuedH' : ValuedHypergraph 2 ℕ (Fin 3) where
  coloring := natThreeColoring'

private lemma natThreeColoring_eq (e : Set.powersetCard ℕ 2) :
    natThreeColoring e = by
      classical
      exact if ({0, 1} : Finset ℕ) = (e : Finset ℕ) ∨ ({1, 2} : Finset ℕ) = (e : Finset ℕ)
        then 0 else if ({0, 2} : Finset ℕ) = (e : Finset ℕ) then 1 else 2 := by
  classical
  rfl

private lemma natThreeColoring'_eq (e : Set.powersetCard ℕ 2) :
    natThreeColoring' e = by
      classical
      exact if ({0, 1} : Finset ℕ) = (e : Finset ℕ) ∨ ({0, 2} : Finset ℕ) = (e : Finset ℕ)
        then 0 else if ({1, 2} : Finset ℕ) = (e : Finset ℕ) then 1 else 2 := by
  classical
  rfl

/-- `natThreeValuedH` and `natThreeValuedH'` are not equal up to `⊤` (`Equiv.Perm (Fin 3)`). -/
theorem not_isValuedEqUpToGroup_natThree :
    ¬ IsValuedEqUpToGroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) natThreeValuedH natThreeValuedH' := by
  classical
  rintro ⟨σ, -, hcol⟩
  let e01 : Set.powersetCard ℕ 2 := ⟨{0, 1}, Finset.card_pair (by omega)⟩
  let e12 : Set.powersetCard ℕ 2 := ⟨{1, 2}, Finset.card_pair (by omega)⟩
  have hc01 : natThreeValuedH.coloring e01 = 0 := by
    change natThreeColoring e01 = 0
    rw [natThreeColoring_eq]
    simp [e01]
  have hc12 : natThreeValuedH.coloring e12 = 0 := by
    change natThreeColoring e12 = 0
    rw [natThreeColoring_eq]
    simp [e12]
  have hc'01 : natThreeValuedH'.coloring e01 = 0 := by
    change natThreeColoring' e01 = 0
    rw [natThreeColoring'_eq]
    simp [e01]
  have hc'12 : natThreeValuedH'.coloring e12 = 1 := by
    change natThreeColoring' e12 = 1
    rw [natThreeColoring'_eq]
    have h1 : ¬ (({0, 1} : Finset ℕ) = {1, 2} ∨ ({0, 2} : Finset ℕ) = {1, 2}) := by
      rintro (h | h)
      · have : (0 : ℕ) ∈ ({1, 2} : Finset ℕ) := h ▸ Finset.mem_insert_self 0 {1}
        simp at this
      · have : (0 : ℕ) ∈ ({1, 2} : Finset ℕ) := h ▸ Finset.mem_insert_self 0 {2}
        simp at this
    simp [e12, h1]
  have h1 := hcol e01
  have h2 := hcol e12
  rw [hc01, hc'01] at h1
  rw [hc12, hc'12] at h2
  have h01 : (0 : Fin 3) = 1 := h1.trans h2.symm
  exact absurd h01 (by decide)

private lemma swap_zero_one_finset_two (s : Finset ℕ) :
    ({0, 1} : Finset ℕ) = s.map (Equiv.swap (0 : ℕ) 1).toEmbedding ↔
      ({0, 1} : Finset ℕ) = s := by
  rw [Finset.ext_iff, Finset.ext_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h x
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨a, ha, ha0⟩ := (h 1).mp (Or.inr rfl)
      have ha1 : a = 0 := by
        have := congrArg (Equiv.swap 0 1) ha0
        simpa using this
      subst ha1
      exact ⟨fun _ ↦ ha, fun _ ↦ Or.inl rfl⟩
    · rcases eq_or_ne x 1 with rfl | hx1
      · obtain ⟨a, ha, ha1⟩ := (h 0).mp (Or.inl rfl)
        have ha0 : a = 1 := by
          have := congrArg (Equiv.swap 0 1) ha1
          simpa using this
        subst ha0
        exact ⟨fun _ ↦ ha, fun _ ↦ Or.inr rfl⟩
      · constructor
        · rintro (rfl | rfl) <;> contradiction
        · intro hx
          have hs := (h x).mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hx0 hx1⟩
          rcases hs with rfl | rfl <;> contradiction
  · intro h x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨fun _ ↦ ⟨1, (h 1).mp (Or.inr rfl), by simp⟩, fun _ ↦ Or.inl rfl⟩
    · rcases eq_or_ne x 1 with rfl | hx1
      · exact ⟨fun _ ↦ ⟨0, (h 0).mp (Or.inl rfl), by simp⟩, fun _ ↦ Or.inr rfl⟩
      · constructor
        · rintro (rfl | rfl) <;> contradiction
        · rintro ⟨a, ha, hax⟩
          have ha' : a = x := by
            have := congrArg (Equiv.swap 0 1) hax
            rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hx0 hx1] at this
          subst ha'
          exact (h a).mpr ha

private lemma swap_zero_one_finset_zero_two (s : Finset ℕ) :
    ({0, 2} : Finset ℕ) = s.map (Equiv.swap (0 : ℕ) 1).toEmbedding ↔
      ({1, 2} : Finset ℕ) = s := by
  rw [Finset.ext_iff, Finset.ext_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h x
    rcases eq_or_ne x 1 with rfl | hx1
    · obtain ⟨a, ha, ha0⟩ := (h 0).mp (Or.inl rfl)
      have ha1 : a = 1 := by
        have := congrArg (Equiv.swap 0 1) ha0
        simpa using this
      subst ha1
      exact ⟨fun _ ↦ ha, fun _ ↦ Or.inl rfl⟩
    · rcases eq_or_ne x 2 with rfl | hx2
      · obtain ⟨a, ha, ha2⟩ := (h 2).mp (Or.inr rfl)
        have ha2' : a = 2 := by
          have := congrArg (Equiv.swap 0 1) ha2
          simpa [Equiv.swap_apply_of_ne_of_ne (by omega : (2 : ℕ) ≠ 0) (by omega)] using this
        subst ha2'
        exact ⟨fun _ ↦ ha, fun _ ↦ Or.inr rfl⟩
      · constructor
        · rintro (rfl | rfl) <;> contradiction
        · intro hx
          rcases eq_or_ne x 0 with rfl | hx0
          · have hs := (h 1).mpr ⟨0, hx, by simp⟩
            rcases hs with h1 | h1 <;> omega
          · have hs := (h x).mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hx0 hx1⟩
            rcases hs with rfl | rfl <;> contradiction
  · intro h x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨fun _ ↦ ⟨1, (h 1).mp (Or.inl rfl), by simp⟩, fun _ ↦ Or.inl rfl⟩
    · rcases eq_or_ne x 2 with rfl | hx2
      · have h20 : (2 : ℕ) ≠ 0 := by omega
        have h21 : (2 : ℕ) ≠ 1 := by omega
        refine ⟨fun _ ↦ ⟨2, (h 2).mp (Or.inr rfl), ?_⟩, fun _ ↦ Or.inr rfl⟩
        rw [Equiv.swap_apply_of_ne_of_ne h20 h21]
      · constructor
        · rintro (rfl | rfl) <;> contradiction
        · rintro ⟨a, ha, hax⟩
          rcases eq_or_ne x 1 with rfl | hx1'
          · have ha0 : a = 0 := by
              have := congrArg (Equiv.swap 0 1) hax
              simpa using this
            subst ha0
            have := (h 0).mpr ha
            rcases this with h0 | h0 <;> omega
          · have ha' : a = x := by
              have := congrArg (Equiv.swap 0 1) hax
              rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hx0 hx1'] at this
            subst ha'
            rcases (h a).mpr ha with rfl | rfl
            · exact (hx1' rfl).elim
            · exact Or.inr rfl

private lemma swap_zero_one_finset_one_two (s : Finset ℕ) :
    ({1, 2} : Finset ℕ) = s.map (Equiv.swap (0 : ℕ) 1).toEmbedding ↔
      ({0, 2} : Finset ℕ) = s := by
  have h1 := swap_zero_one_finset_zero_two (s.map (Equiv.swap (0 : ℕ) 1).toEmbedding)
  have hmap : (s.map (Equiv.swap (0 : ℕ) 1).toEmbedding).map
      (Equiv.swap (0 : ℕ) 1).toEmbedding = s := by
    ext x
    simp
  rw [hmap] at h1
  exact h1.symm

/-- `natThreeValuedH` and `natThreeValuedH'` are isomorphic up to `⊤` via `Equiv.swap 0 1`. -/
theorem isValuedIsoUpToGroup_natThree :
    IsValuedIsoUpToGroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) natThreeValuedH natThreeValuedH' := by
  rw [isValuedIsoUpToGroup_iff]
  refine ⟨Equiv.swap 0 1, 1, Subgroup.mem_top _, fun e ↦ ?_⟩
  classical
  simp only [Equiv.Perm.coe_one, id_eq]
  change natThreeColoring' (powersetCardEquiv (Equiv.swap (0 : ℕ) 1) 2 e) =
    natThreeColoring e
  rw [natThreeColoring_eq, natThreeColoring'_eq]
  simp only [powersetCardEquiv_val, swap_zero_one_finset_two, swap_zero_one_finset_zero_two,
    swap_zero_one_finset_one_two]

/-- `natThreeValuedH` and `natThreeValuedH'` are `k`-hypomorphic up to `⊤` for every `k : ℕ`. -/
theorem isValuedKHypomorphicUpToGroup_natThree (k : ℕ) :
    IsValuedKHypomorphicUpToGroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) k
      natThreeValuedH natThreeValuedH' := by
  classical
  intro K
  rw [isValuedIsoUpToGroup_iff]
  by_cases h01 : (0 : ℕ) ∈ (K : Set ℕ) ↔ (1 : ℕ) ∈ (K : Set ℕ)
  · let fK : ↥(K : Set ℕ) ≃ ↥(K : Set ℕ) :=
      { toFun := fun x ↦ ⟨Equiv.swap 0 1 x.1, by
          rcases eq_or_ne x.1 0 with h0 | hx0
          · rw [h0, Equiv.swap_apply_left]; exact h01.mp (h0 ▸ x.2)
          · rcases eq_or_ne x.1 1 with h1 | hx1
            · rw [h1, Equiv.swap_apply_right]; exact h01.mpr (h1 ▸ x.2)
            · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]; exact x.2⟩
        invFun := fun x ↦ ⟨Equiv.swap 0 1 x.1, by
          rcases eq_or_ne x.1 0 with h0 | hx0
          · rw [h0, Equiv.swap_apply_left]; exact h01.mp (h0 ▸ x.2)
          · rcases eq_or_ne x.1 1 with h1 | hx1
            · rw [h1, Equiv.swap_apply_right]; exact h01.mpr (h1 ▸ x.2)
            · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]; exact x.2⟩
        left_inv := fun x ↦ Subtype.ext (Equiv.swap_apply_self 0 1 x.1)
        right_inv := fun x ↦ Subtype.ext (Equiv.swap_apply_self 0 1 x.1) }
    refine ⟨fK, 1, Subgroup.mem_top _, fun e ↦ ?_⟩
    simp only [ValuedHypergraph.induce_coloring, Equiv.Perm.coe_one, id_eq]
    change natThreeColoring'
        (Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ)))
          (powersetCardEquiv fK 2 e)) =
      natThreeColoring
        (Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ))) e)
    rw [natThreeColoring_eq, natThreeColoring'_eq]
    have hmap :
        ((Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ)))
            (powersetCardEquiv fK 2 e) : Finset ℕ)) =
          ((Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ))) e : Finset ℕ)).map
            (Equiv.swap (0 : ℕ) 1).toEmbedding := by
      ext y
      simp only [Set.powersetCard.val_map, powersetCardEquiv_val, Finset.mem_map,
        Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨fK b, ⟨b, hb, rfl⟩, rfl⟩
    simp only [Set.powersetCard.val_map] at hmap ⊢
    set t : Finset ℕ := (e : Finset ↥(K : Set ℕ)).map (Function.Embedding.subtype (· ∈ (K : Set ℕ)))
    have h01_eq : (({0, 1} : Finset ℕ) = t.map (Equiv.swap (0 : ℕ) 1).toEmbedding) ↔
        ({0, 1} : Finset ℕ) = t := swap_zero_one_finset_two t
    have h02_eq : (({0, 2} : Finset ℕ) = t.map (Equiv.swap (0 : ℕ) 1).toEmbedding) ↔
        ({1, 2} : Finset ℕ) = t := swap_zero_one_finset_zero_two t
    have h12_eq : (({1, 2} : Finset ℕ) = t.map (Equiv.swap (0 : ℕ) 1).toEmbedding) ↔
        ({0, 2} : Finset ℕ) = t := swap_zero_one_finset_one_two t
    have ht_eq :
        ((powersetCardEquiv fK 2 e : Finset ↥(K : Set ℕ)).map
          (Function.Embedding.subtype (· ∈ (K : Set ℕ)))) =
          t.map (Equiv.swap (0 : ℕ) 1).toEmbedding := hmap
    change (if ({0, 1} : Finset ℕ) =
        (powersetCardEquiv fK 2 e : Finset ↥(K : Set ℕ)).map
          (Function.Embedding.subtype (· ∈ (K : Set ℕ))) ∨
        ({0, 2} : Finset ℕ) =
          (powersetCardEquiv fK 2 e : Finset ↥(K : Set ℕ)).map
            (Function.Embedding.subtype (· ∈ (K : Set ℕ))) then (0 : Fin 3)
      else if ({1, 2} : Finset ℕ) =
        (powersetCardEquiv fK 2 e : Finset ↥(K : Set ℕ)).map
          (Function.Embedding.subtype (· ∈ (K : Set ℕ))) then 1 else 2) =
      if ({0, 1} : Finset ℕ) = t ∨ ({1, 2} : Finset ℕ) = t then 0
      else if ({0, 2} : Finset ℕ) = t then 1 else 2
    simp only [ht_eq, h01_eq, h02_eq, h12_eq]
  · refine ⟨Equiv.refl ↥(K : Set ℕ), Equiv.swap 0 1, Subgroup.mem_top _, fun e ↦ ?_⟩
    simp only [ValuedHypergraph.induce_coloring]
    have hmap :
        Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ)))
            (powersetCardEquiv (Equiv.refl ↥(K : Set ℕ)) 2 e) =
          Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ))) e := by
      ext x
      simp [powersetCardEquiv_val]
    rw [hmap]
    change natThreeColoring'
        (Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ))) e) =
      Equiv.swap (0 : Fin 3) 1
        (natThreeColoring
          (Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ (K : Set ℕ))) e))
    rw [natThreeColoring_eq, natThreeColoring'_eq]
    set s : Finset ℕ :=
      (e : Finset ↥(K : Set ℕ)).map (Function.Embedding.subtype (· ∈ (K : Set ℕ)))
    have hs_sub : ∀ x ∈ s, x ∈ (K : Set ℕ) := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    have h01_ne : ({0, 1} : Finset ℕ) ≠ s := by
      intro hEq
      have h0s : (0 : ℕ) ∈ s := hEq ▸ Finset.mem_insert_self 0 {1}
      have h1s : (1 : ℕ) ∈ s := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
      exact h01 ⟨fun _ ↦ hs_sub 1 h1s, fun _ ↦ hs_sub 0 h0s⟩
    have not_both : ¬ (({0, 2} : Finset ℕ) = s ∧ ({1, 2} : Finset ℕ) = s) := by
      rintro ⟨h02, h12⟩
      have : (0 : ℕ) ∈ ({1, 2} : Finset ℕ) := h12 ▸ h02.symm ▸ Finset.mem_insert_self 0 {2}
      simp at this
    simp only [Set.powersetCard.val_map]
    change (if ({0, 1} : Finset ℕ) = s ∨ ({0, 2} : Finset ℕ) = s then (0 : Fin 3)
      else if ({1, 2} : Finset ℕ) = s then 1 else 2) =
      Equiv.swap (0 : Fin 3) 1
        (if ({0, 1} : Finset ℕ) = s ∨ ({1, 2} : Finset ℕ) = s then 0
          else if ({0, 2} : Finset ℕ) = s then 1 else 2)
    by_cases h02 : ({0, 2} : Finset ℕ) = s
    · have h12 : ({1, 2} : Finset ℕ) ≠ s := fun h ↦ not_both ⟨h02, h⟩
      simp [h01_ne, h02, h12]
    · by_cases h12 : ({1, 2} : Finset ℕ) = s
      · simp [h01_ne, h02, h12]
      · have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        simp [h01_ne, h02, h12, hsw2]

end NatThreeValuedExample

end Papers.arxiv_1501_05181
