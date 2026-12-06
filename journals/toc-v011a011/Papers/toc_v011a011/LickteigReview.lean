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
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Review of Lickteig's bound (Section 5) and intended-domain non-vacuity witnesses

This module formalizes Section 5 of J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the
Border Rank of Matrix Multiplication* (Theory of Computing, 2015,
`doi:10.4086/toc.2015.v011a011`):

## Main definitions

* `Papers.toc_v011a011.MemSubspaceVariety`: membership in the subspace variety
  $\mathrm{Sub}_s(A \otimes B \otimes C)$.

## Main results

* `Papers.toc_v011a011.hasBorderRankLe_memSubspaceVariety`: the secant variety inclusion
  $\sigma_s(\mathrm{Seg}(\mathbb{P}A \times \mathbb{P}B \times \mathbb{P}C)) \subseteq
  \mathrm{Sub}_s(A \otimes B \otimes C)$.
* `Papers.toc_v011a011.lickteig_eq_5_1`: Lickteig's closed rank condition (eq. 5.1),
  showing that for any $T$ of border rank at most $r + s$ there exist $s$-dimensional subspaces
  $A' \subseteq A$, $B' \subseteq B$ such that
  $\dim(T((A')^\perp \otimes B^* + A^* \otimes (B')^\perp)) \le r$.
* `Papers.toc_v011a011.lickteig_eq_5_1_symmetric`: three-factor symmetric form giving
  $s$-dimensional subspaces $A' \subseteq A$, $B' \subseteq B$, $C' \subseteq C$ satisfying
  eq. (5.1) simultaneously across all three cyclic flattenings.
-/

public section

open scoped TensorProduct Topology Matrix
open Filter

namespace Papers.toc_v011a011

section SubspaceVariety

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]

/-- The canonical inclusion `(A' ⊗ B' ⊗ C') →ₗ[ℂ] (A ⊗ B ⊗ C)` induced by subspaces
`A' ≤ A`, `B' ≤ B`, `C' ≤ C`. -/
noncomputable def subspaceTensorIncl (A' : Submodule ℂ A) (B' : Submodule ℂ B)
    (C' : Submodule ℂ C) :
    (A' ⊗[ℂ] B' ⊗[ℂ] C') →ₗ[ℂ] (A ⊗[ℂ] B ⊗[ℂ] C) :=
  TensorProduct.map (TensorProduct.map A'.subtype B'.subtype) C'.subtype

/-- Membership in the subspace variety $\mathrm{Sub}_s(A \otimes B \otimes C)$ (Section 5):
there exist $s$-dimensional subspaces $A' \subseteq A$, $B' \subseteq B$, $C' \subseteq C$
such that $T \in A' \otimes B' \otimes C'$. -/
def MemSubspaceVariety (s : ℕ) (T : A ⊗[ℂ] B ⊗[ℂ] C) : Prop :=
  ∃ (A' : Submodule ℂ A) (B' : Submodule ℂ B) (C' : Submodule ℂ C),
    Module.finrank ℂ A' = s ∧ Module.finrank ℂ B' = s ∧ Module.finrank ℂ C' = s ∧
    T ∈ LinearMap.range (subspaceTensorIncl A' B' C')

/-- Any subspace `W ≤ V` of a finite-dimensional vector space with `finrank W ≤ s ≤ finrank V`
can be enlarged to a subspace `W' ≥ W` with `finrank W' = s`. -/
private theorem exists_submodule_ge_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (W : Submodule ℂ V) {s : ℕ}
    (hWs : Module.finrank ℂ W ≤ s) (hsV : s ≤ Module.finrank ℂ V) :
    ∃ W' : Submodule ℂ V, W ≤ W' ∧ Module.finrank ℂ W' = s := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl W
  have hsum : Module.finrank ℂ W + Module.finrank ℂ K = Module.finrank ℂ V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W K
    rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  let bK := Module.finBasis ℂ K
  set k := s - Module.finrank ℂ W
  have hk_le : k ≤ Module.finrank ℂ K := by omega
  let S : Submodule ℂ V :=
    Submodule.span ℂ (Set.range (fun i : Fin k ↦ (bK (Fin.castLE hk_le i) : V)))
  have hSK : S ≤ K := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bK _).2)
  have hli : LinearIndependent ℂ (fun i : Fin k ↦ (bK (Fin.castLE hk_le i) : V)) := by
    have h1 := bK.linearIndependent.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)
    exact (LinearMap.linearIndependent_iff_of_injOn K.subtype
      (Subtype.val_injective.injOn)).mpr h1
  have hS_dim : Module.finrank ℂ S = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdisj : W ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    exact (inf_le_inf_left W hSK).trans hK.inf_eq_bot.le
  refine ⟨W ⊔ S, le_sup_left, ?_⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W S
  rw [hdisj, finrank_bot, add_zero, hS_dim] at hdim
  omega

/-- Injectivity of `flatteningA` on finite-dimensional spaces. -/
private theorem flatteningA_injective [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] :
    Function.Injective (flatteningA (A := A) (B := B) (C := C)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro T hT
  rw [LinearMap.mem_ker] at hT
  let bA := Module.finBasis ℂ A
  let bB := Module.finBasis ℂ B
  let bC := Module.finBasis ℂ C
  let bABC := (bA.tensorProduct bB).tensorProduct bC
  apply bABC.repr.injective
  rw [map_zero]
  ext ⟨⟨i, j⟩, k⟩
  have h0 : flatteningA T (bA.dualBasis i) = 0 := by rw [hT]; rfl
  have h1 : (bB.tensorProduct bC).repr (flatteningA T (bA.dualBasis i)) (j, k) = 0 := by
    rw [h0, map_zero, Finsupp.zero_apply]
  have hcoeff : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C,
      (bB.tensorProduct bC).repr (flatteningA S (bA.dualBasis i)) (j, k) =
        bABC.repr S ((i, j), k) := by
    intro S
    refine TensorProduct.inductionOn S (fun ab c ↦ ?_) (fun x y hx hy ↦ ?_)
    · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
      · simp only [flatteningA_pureTensor, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Module.Basis.tensorProduct_repr_tmul_apply, bABC, Module.Basis.dualBasis_apply]
        ring
      · rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply, map_add, map_add,
          Finsupp.add_apply, Finsupp.add_apply, hx, hy]
    · rw [map_add, LinearMap.add_apply, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
        hx, hy]
  rw [← hcoeff T]
  exact h1

/-- Injectivity of `flatteningB` on finite-dimensional spaces. -/
private theorem flatteningB_injective [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] :
    Function.Injective (flatteningB (A := A) (B := B) (C := C)) := by
  intro T₁ T₂ h
  have hA : flatteningA ((TensorProduct.comm ℂ A B).toLinearMap.rTensor C T₁) =
      flatteningA ((TensorProduct.comm ℂ A B).toLinearMap.rTensor C T₂) := by
    have heq : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C,
        flatteningA ((TensorProduct.comm ℂ A B).toLinearMap.rTensor C S) = flatteningB S := by
      intro S
      refine TensorProduct.inductionOn S (fun ab c ↦ ?_) (fun x y hx hy ↦ ?_)
      · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
        · apply LinearMap.ext; intro β
          change flatteningA (pureTensor b a c) β = flatteningB (pureTensor a b c) β
          simp
        · rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx, hy]
      · rw [map_add, map_add, map_add, hx, hy]
    rw [heq, heq]
    exact h
  exact (TensorProduct.congr (TensorProduct.comm ℂ A B) (LinearEquiv.refl ℂ C)).injective
    (flatteningA_injective hA)

/-- Injectivity of `flatteningC` on finite-dimensional spaces. -/
private theorem flatteningC_injective [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] :
    Function.Injective (flatteningC (A := A) (B := B) (C := C)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro T hT
  rw [LinearMap.mem_ker] at hT
  let bA := Module.finBasis ℂ A
  let bB := Module.finBasis ℂ B
  let bC := Module.finBasis ℂ C
  let bABC := (bA.tensorProduct bB).tensorProduct bC
  apply bABC.repr.injective
  rw [map_zero]
  ext ⟨⟨i, j⟩, k⟩
  have h0 : flatteningC T (bC.dualBasis k) = 0 := by rw [hT]; rfl
  have h1 : (bA.tensorProduct bB).repr (flatteningC T (bC.dualBasis k)) (i, j) = 0 := by
    rw [h0, map_zero, Finsupp.zero_apply]
  have hcoeff : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C,
      (bA.tensorProduct bB).repr (flatteningC S (bC.dualBasis k)) (i, j) =
        bABC.repr S ((i, j), k) := by
    intro S
    refine TensorProduct.inductionOn S (fun ab c ↦ ?_) (fun x y hx hy ↦ ?_)
    · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
      · simp only [flatteningC_pureTensor, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Module.Basis.tensorProduct_repr_tmul_apply, bABC, Module.Basis.dualBasis_apply]
      · rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply, map_add, map_add,
          Finsupp.add_apply, Finsupp.add_apply, hx, hy]
    · rw [map_add, LinearMap.add_apply, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
        hx, hy]
  rw [← hcoeff T]
  exact h1

/-- Support subspace of `T` in `A`: the dual coannihilator of `ker (flatteningA T)`. -/
private noncomputable def supportA (T : A ⊗[ℂ] B ⊗[ℂ] C) : Submodule ℂ A :=
  (LinearMap.ker (flatteningA T)).dualCoannihilator

/-- Support subspace of `T` in `B`: the dual coannihilator of `ker (flatteningB T)`. -/
private noncomputable def supportB (T : A ⊗[ℂ] B ⊗[ℂ] C) : Submodule ℂ B :=
  (LinearMap.ker (flatteningB T)).dualCoannihilator

/-- Support subspace of `T` in `C`: the dual coannihilator of `ker (flatteningC T)`. -/
private noncomputable def supportC (T : A ⊗[ℂ] B ⊗[ℂ] C) : Submodule ℂ C :=
  (LinearMap.ker (flatteningC T)).dualCoannihilator

/-- **Section 5 ($\sigma_s(\mathrm{Seg}) \subseteq \mathrm{Sub}_s$)**: every tensor `T` of border
rank at most `s` (with `s ≤ min (dim A) (dim B) (dim C)`) belongs to the subspace variety
$\mathrm{Sub}_s(A \otimes B \otimes C)$. -/
theorem hasBorderRankLe_memSubspaceVariety [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] {s : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (hT : HasBorderRankLe s T)
    (hsA : s ≤ Module.finrank ℂ A) (hsB : s ≤ Module.finrank ℂ B)
    (hsC : s ≤ Module.finrank ℂ C) :
    MemSubspaceVariety s T := by
  have hbr : borderRank T ≤ s := borderRank_le_iff.mpr hT
  have hdimA : Module.finrank ℂ (supportA T) ≤ s := by
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.ker (flatteningA T))
    have h2 := LinearMap.finrank_range_add_finrank_ker (flatteningA T)
    rw [Subspace.dual_finrank_eq] at h2
    have h3 := (finrank_range_flatteningA_le_borderRank T).trans hbr
    change Module.finrank ℂ (LinearMap.ker (flatteningA T)).dualCoannihilator ≤ s
    omega
  have hdimB : Module.finrank ℂ (supportB T) ≤ s := by
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.ker (flatteningB T))
    have h2 := LinearMap.finrank_range_add_finrank_ker (flatteningB T)
    rw [Subspace.dual_finrank_eq] at h2
    have h3 := (finrank_range_flatteningB_le_borderRank T).trans hbr
    change Module.finrank ℂ (LinearMap.ker (flatteningB T)).dualCoannihilator ≤ s
    omega
  have hdimC : Module.finrank ℂ (supportC T) ≤ s := by
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.ker (flatteningC T))
    have h2 := LinearMap.finrank_range_add_finrank_ker (flatteningC T)
    rw [Subspace.dual_finrank_eq] at h2
    have h3 := (finrank_range_flatteningC_le_borderRank T).trans hbr
    change Module.finrank ℂ (LinearMap.ker (flatteningC T)).dualCoannihilator ≤ s
    omega
  obtain ⟨A', hA'ge, hA'dim⟩ := exists_submodule_ge_finrank_eq (supportA T) hdimA hsA
  obtain ⟨B', hB'ge, hB'dim⟩ := exists_submodule_ge_finrank_eq (supportB T) hdimB hsB
  obtain ⟨C', hC'ge, hC'dim⟩ := exists_submodule_ge_finrank_eq (supportC T) hdimC hsC
  refine ⟨A', B', C', hA'dim, hB'dim, hC'dim, ?_⟩
  obtain ⟨KA, hKA⟩ := Submodule.exists_isCompl A'
  obtain ⟨KB, hKB⟩ := Submodule.exists_isCompl B'
  obtain ⟨KC, hKC⟩ := Submodule.exists_isCompl C'
  let πA : A →ₗ[ℂ] A' := A'.projectionOnto KA hKA
  let πB : B →ₗ[ℂ] B' := B'.projectionOnto KB hKB
  let πC : C →ₗ[ℂ] C' := C'.projectionOnto KC hKC
  have hfixA : mapA (A'.subtype.comp πA) T = T := by
    apply flatteningA_injective
    ext α
    have hcomp : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C,
        flatteningA (mapA (A'.subtype.comp πA) S) α =
          flatteningA S (α.comp (A'.subtype.comp πA)) := by
      intro S
      refine TensorProduct.inductionOn S (fun ab c ↦ ?_) (fun x y hx hy ↦ ?_)
      · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp
        · rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.add_apply,
            LinearMap.add_apply, hx, hy]
      · rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    rw [hcomp, ← sub_eq_zero, ← map_sub]
    have hmem : α.comp (A'.subtype.comp πA) - α ∈ LinearMap.ker (flatteningA T) := by
      have hdd : (LinearMap.ker (flatteningA T)).dualCoannihilator.dualAnnihilator =
          LinearMap.ker (flatteningA T) := Subspace.dualCoannihilator_dualAnnihilator_eq
      rw [← hdd, Submodule.mem_dualAnnihilator]
      intro a ha
      have ha' : a ∈ A' := hA'ge ha
      have hπ : πA a = ⟨a, ha'⟩ := Submodule.projectionOnto_apply_left hKA ⟨a, ha'⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype, hπ, sub_self]
    exact LinearMap.mem_ker.mp hmem
  have hfixB : mapB (B'.subtype.comp πB) T = T := by
    apply flatteningB_injective
    ext β
    have hcomp : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C,
        flatteningB (mapB (B'.subtype.comp πB) S) β =
          flatteningB S (β.comp (B'.subtype.comp πB)) := by
      intro S
      refine TensorProduct.inductionOn S (fun ab c ↦ ?_) (fun x y hx hy ↦ ?_)
      · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp
        · rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.add_apply,
            LinearMap.add_apply, hx, hy]
      · rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    rw [hcomp, ← sub_eq_zero, ← map_sub]
    have hmem : β.comp (B'.subtype.comp πB) - β ∈ LinearMap.ker (flatteningB T) := by
      have hdd : (LinearMap.ker (flatteningB T)).dualCoannihilator.dualAnnihilator =
          LinearMap.ker (flatteningB T) := Subspace.dualCoannihilator_dualAnnihilator_eq
      rw [← hdd, Submodule.mem_dualAnnihilator]
      intro b hb
      have hb' : b ∈ B' := hB'ge hb
      have hπ : πB b = ⟨b, hb'⟩ := Submodule.projectionOnto_apply_left hKB ⟨b, hb'⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype, hπ, sub_self]
    exact LinearMap.mem_ker.mp hmem
  have hfixC : mapC (C'.subtype.comp πC) T = T := by
    apply flatteningC_injective
    ext γ
    have hcomp : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C,
        flatteningC (mapC (C'.subtype.comp πC) S) γ =
          flatteningC S (γ.comp (C'.subtype.comp πC)) := by
      intro S
      refine TensorProduct.inductionOn S (fun ab c ↦ ?_) (fun x y hx hy ↦ ?_)
      · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp
        · rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.add_apply,
            LinearMap.add_apply, hx, hy]
      · rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    rw [hcomp, ← sub_eq_zero, ← map_sub]
    have hmem : γ.comp (C'.subtype.comp πC) - γ ∈ LinearMap.ker (flatteningC T) := by
      have hdd : (LinearMap.ker (flatteningC T)).dualCoannihilator.dualAnnihilator =
          LinearMap.ker (flatteningC T) := Subspace.dualCoannihilator_dualAnnihilator_eq
      rw [← hdd, Submodule.mem_dualAnnihilator]
      intro c hc
      have hc' : c ∈ C' := hC'ge hc
      have hπ : πC c = ⟨c, hc'⟩ := Submodule.projectionOnto_apply_left hKC ⟨c, hc'⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype, hπ, sub_self]
    exact LinearMap.mem_ker.mp hmem
  refine ⟨mapC πC (mapB πB (mapA πA T)), ?_⟩
  have hfac : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C,
      subspaceTensorIncl A' B' C' (mapC πC (mapB πB (mapA πA S))) =
        mapC (C'.subtype.comp πC) (mapB (B'.subtype.comp πB) (mapA (A'.subtype.comp πA) S)) := by
    intro S
    refine TensorProduct.inductionOn S (fun ab c ↦ ?_) (fun x y hx hy ↦ ?_)
    · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
      · change subspaceTensorIncl A' B' C' (mapC πC (mapB πB (mapA πA (pureTensor a b c)))) =
          mapC (C'.subtype.comp πC) (mapB (B'.subtype.comp πB)
            (mapA (A'.subtype.comp πA) (pureTensor a b c)))
        simp only [mapA_pureTensor, mapB_pureTensor, mapC_pureTensor, subspaceTensorIncl,
          TensorProduct.map_tmul, LinearMap.comp_apply]
      · rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
          hx, hy]
    · rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]
  rw [hfac, hfixA, hfixB, hfixC]

end SubspaceVariety

section TensorPerms

/-- Swap the second and third tensor factors: `A ⊗ B ⊗ C ≃ₗ[ℂ] A ⊗ C ⊗ B`. -/
noncomputable def swapBC {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] :
    (A ⊗[ℂ] B ⊗[ℂ] C) ≃ₗ[ℂ] (A ⊗[ℂ] C ⊗[ℂ] B) :=
  (TensorProduct.assoc ℂ A B C).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ A) (TensorProduct.comm ℂ B C)).trans
      (TensorProduct.assoc ℂ A C B).symm)

@[simp]
theorem swapBC_pureTensor {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (a : A) (b : B) (c : C) :
    swapBC (pureTensor a b c) = pureTensor a c b := by rfl

/-- Cyclically rotate the tensor factors: `A ⊗ B ⊗ C ≃ₗ[ℂ] B ⊗ C ⊗ A`. -/
noncomputable def rotBCA {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] :
    (A ⊗[ℂ] B ⊗[ℂ] C) ≃ₗ[ℂ] (B ⊗[ℂ] C ⊗[ℂ] A) :=
  (TensorProduct.assoc ℂ A B C).trans (TensorProduct.comm ℂ A (B ⊗[ℂ] C))

@[simp]
theorem rotBCA_pureTensor {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (a : A) (b : B) (c : C) :
    rotBCA (pureTensor a b c) = pureTensor b c a := by rfl

end TensorPerms

section LickteigEq51

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/-- Linear functional `v ↦ dotProduct w v` on `Fin d → ℂ`. -/
private noncomputable def dotDual {d : ℕ} (w : Fin d → ℂ) : Module.Dual ℂ (Fin d → ℂ) where
  toFun v := dotProduct w v
  map_add' v₁ v₂ := dotProduct_add w v₁ v₂
  map_smul' c v := by simp [dotProduct_smul]

/-- Given an `s`-dimensional subspace `W ≤ (Fin d → ℂ)` (with `s ≤ d`), there exists a unitary
matrix `U ∈ Matrix.unitaryGroup (Fin d) ℂ` whose first `s` columns span `W`. -/
private theorem exists_unitary_first_cols_span {d s : ℕ} (hsd : s ≤ d)
    (W : Submodule ℂ (Fin d → ℂ)) (hW : Module.finrank ℂ W = s) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      Submodule.span ℂ
          (Set.range fun j : Fin s ↦ fun i : Fin d ↦ (U : Matrix (Fin d) (Fin d) ℂ) i
            (Fin.castLE hsd j)) = W := by
  let eE := EuclideanSpace.equiv (Fin d) ℂ
  let WE : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := W.comap eE.toLinearMap
  have hWE_dim : Module.finrank ℂ WE = s := by
    have hmap : WE.map eE.toLinearMap = W := Submodule.map_comap_eq_of_surjective eE.surjective W
    rw [← hW, ← hmap, LinearEquiv.finrank_map_eq]
  let bW : OrthonormalBasis (Fin s) ℂ WE := (stdOrthonormalBasis ℂ WE).reindex (finCongr hWE_dim)
  let v : Fin d → EuclideanSpace ℂ (Fin d) :=
    fun j ↦ if hj : j.val < s then (bW ⟨j.val, hj⟩ : EuclideanSpace ℂ (Fin d)) else 0
  have hv_orth : Orthonormal ℂ ({j : Fin d | j.val < s}.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hj₁' : j₁.val < s := hj₁
    have hj₂' : j₂.val < s := hj₂
    have hv1 : ({j : Fin d | j.val < s}.domRestrict v) ⟨j₁, hj₁⟩ =
        (bW ⟨j₁.val, hj₁'⟩ : EuclideanSpace ℂ (Fin d)) := by
      simp only [Set.domRestrict_apply, v, hj₁', ↓reduceDIte]
    have hv2 : ({j : Fin d | j.val < s}.domRestrict v) ⟨j₂, hj₂⟩ =
        (bW ⟨j₂.val, hj₂'⟩ : EuclideanSpace ℂ (Fin d)) := by
      simp only [Set.domRestrict_apply, v, hj₂', ↓reduceDIte]
    rw [hv1, hv2]
    change inner ℂ (bW ⟨j₁.val, hj₁'⟩) (bW ⟨j₂.val, hj₂'⟩) = _
    rw [orthonormal_iff_ite.mp bW.orthonormal]
    simp [Fin.ext_iff, Subtype.ext_iff]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by
    simp
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let stdB := EuclideanSpace.basisFun (Fin d) ℂ
  have hmem : stdB.toBasis.toMatrix b ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    stdB.toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨⟨stdB.toBasis.toMatrix b, hmem⟩, ?_⟩
  have hcol : (fun j : Fin s ↦ fun i : Fin d ↦ (stdB.toBasis.toMatrix b) i (Fin.castLE hsd j)) =
      fun j : Fin s ↦ eE (bW j : EuclideanSpace ℂ (Fin d)) := by
    funext j i
    rw [Module.Basis.toMatrix_apply]
    have hbj : b (Fin.castLE hsd j) = (bW j : EuclideanSpace ℂ (Fin d)) := by
      rw [hb (Fin.castLE hsd j) j.isLt]
      simp [v, j.isLt]
    rw [hbj, OrthonormalBasis.coe_toBasis_repr_apply]
    simp only [stdB, EuclideanSpace.basisFun_repr]
    rfl
  change Submodule.span ℂ
      (Set.range fun j : Fin s ↦ fun i : Fin d ↦ (stdB.toBasis.toMatrix b) i (Fin.castLE hsd j)) =
    W
  rw [hcol]
  have hspan_bW : Submodule.span ℂ (Set.range fun j : Fin s ↦ (bW j : EuclideanSpace ℂ (Fin d))) =
      WE := by
    conv_rhs => rw [← WE.range_subtype, ← Submodule.map_top, ← bW.toBasis.span_eq,
      Submodule.map_span]
    congr 1; ext x; simp
  have himg : (Set.range fun j : Fin s ↦ eE (bW j : EuclideanSpace ℂ (Fin d))) =
      eE.toLinearMap '' (Set.range fun j : Fin s ↦ (bW j : EuclideanSpace ℂ (Fin d))) := by
    ext x; simp
  rw [himg, ← Submodule.map_span, hspan_bW]
  exact Submodule.map_comap_eq_of_surjective eE.surjective W

/-- The dual annihilator of the span of the first `s` columns of a unitary matrix `U` equals the
span of the functionals `v ↦ ∑ i, (star U) k i * v i` for `k ≥ s`. -/
private theorem dualAnnihilator_first_cols_unitary {d s : ℕ} (hsd : s ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (Submodule.span ℂ
      (Set.range fun j : Fin s ↦ fun i : Fin d ↦
        (U : Matrix (Fin d) (Fin d) ℂ) i (Fin.castLE hsd j))).dualAnnihilator =
      Submodule.span ℂ
        (Set.range fun k : Fin (d - s) ↦
          dotDual (fun i : Fin d ↦ star (U : Matrix (Fin d) (Fin d) ℂ)
            ⟨s + k.val, by omega⟩ i)) := by
  let M : Matrix (Fin d) (Fin d) ℂ := U
  have hUstar : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hle : Submodule.span ℂ
      (Set.range fun k : Fin (d - s) ↦
        dotDual (fun i : Fin d ↦ (star M) ⟨s + k.val, by omega⟩ i)) ≤
      (Submodule.span ℂ
        (Set.range fun j : Fin s ↦ fun i : Fin d ↦ M i (Fin.castLE hsd j))).dualAnnihilator := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by simp only [map_smul, smul_eq_mul, hx, mul_zero]) hv
    rintro _ ⟨j, rfl⟩
    have hmul := congrFun (congrFun hUstar ⟨s + k.val, by omega⟩) (Fin.castLE hsd j)
    rw [Matrix.mul_apply, Matrix.one_apply_ne (by
      intro h; have := congrArg Fin.val h; simp at this; omega)] at hmul
    simpa [dotDual, dotProduct] using hmul
  -- Compare dimensions: both subspaces have dimension `d - s`.
  have hli_cols : LinearIndependent ℂ
      (fun j : Fin s ↦ fun i : Fin d ↦ M i (Fin.castLE hsd j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : M *ᵥ (fun j : Fin d ↦ if hj : j.val < s then c ⟨j.val, hj⟩ else 0) = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      calc ∑ j : Fin d, M i j * (if hj : j.val < s then c ⟨j.val, hj⟩ else 0)
          = ∑ j ∈ Finset.univ.image (Fin.castLE hsd),
              M i j * (if hj : j.val < s then c ⟨j.val, hj⟩ else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
            have hlt : ¬ j.val < s := fun hlt ↦
              hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hlt]
        _ = ∑ j : Fin s, c j * M i (Fin.castLE hsd j) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hsd h)]
            refine Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt, mul_comm]
        _ = 0 := hci
    have hzero := congrArg (fun x ↦ (star M) *ᵥ x) hmul
    rw [Matrix.mulVec_mulVec, hUstar, Matrix.one_mulVec, Matrix.mulVec_zero] at hzero
    intro j
    have hj := congrFun hzero (Fin.castLE hsd j)
    simpa [j.isLt] using hj
  have hli_rows : LinearIndependent ℂ
      (fun k : Fin (d - s) ↦
        dotDual (fun i : Fin d ↦ (star M) ⟨s + k.val, by omega⟩ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hval := congrArg (fun f : Module.Dual ℂ (Fin d → ℂ) ↦
      f (fun i : Fin d ↦ M i ⟨s + k.val, by omega⟩)) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      dotDual, LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hdot : ∀ k' : Fin (d - s),
        dotProduct (fun i ↦ (star M) ⟨s + k'.val, by omega⟩ i)
          (fun i ↦ M i ⟨s + k.val, by omega⟩) = if k' = k then (1 : ℂ) else 0 := by
      intro k'
      have hmul := congrFun (congrFun hUstar ⟨s + k'.val, by omega⟩) ⟨s + k.val, by omega⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      have hiff : (⟨s + k'.val, by omega⟩ : Fin d) = ⟨s + k.val, by omega⟩ ↔ k' = k := by
        simp [Fin.ext_iff]
      simpa [dotProduct, hiff] using hmul
    simp only [hdot, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hval
    exact hval
  have hdim_lhs : Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range fun k : Fin (d - s) ↦
          dotDual (fun i : Fin d ↦ (star M) ⟨s + k.val, by omega⟩ i))) = d - s := by
    rw [finrank_span_eq_card hli_rows, Fintype.card_fin]
  have hdim_rhs : Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range fun j : Fin s ↦ fun i : Fin d ↦ M i (Fin.castLE hsd j))).dualAnnihilator =
      d - s := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (Submodule.span ℂ (Set.range fun j : Fin s ↦ fun i : Fin d ↦ M i (Fin.castLE hsd j)))
    rw [finrank_span_eq_card hli_cols, Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_lhs, hdim_rhs])).symm

/-- The span of `n` vectors in a complex vector space has dimension at most `n`. -/
private theorem finrank_span_range_le {W : Type*} [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (g : Fin n → W) : Module.finrank ℂ (Submodule.span ℂ (Set.range g)) ≤ n := by
  classical
  let L : (Fin n → ℂ) →ₗ[ℂ] W :=
    { toFun := fun x ↦ ∑ i, x i • g i
      map_add' := fun x₁ x₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun z x ↦ by simp [Finset.smul_sum, mul_smul] }
  have hle : Submodule.span ℂ (Set.range g) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by simp [L, Pi.single_apply]⟩
  exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le L).trans (by simp))

private noncomputable def dualRow {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (bV : Module.Basis (Fin d) ℂ V) (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    Module.Dual ℂ V :=
  (dotDual (fun i : Fin d ↦ (star (U : Matrix (Fin d) (Fin d) ℂ)) k i)).comp
    bV.equivFun.toLinearMap

private noncomputable def unitarySub {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (bV : Module.Basis (Fin d) ℂ V) {s : ℕ} (hsd : s ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : Submodule ℂ V :=
  (Submodule.span ℂ (Set.range fun j : Fin s ↦ fun i : Fin d ↦
    (U : Matrix (Fin d) (Fin d) ℂ) i (Fin.castLE hsd j))).map bV.equivFun.symm.toLinearMap

private theorem unitarySub_finrank {V : Type*} [AddCommGroup V] [Module ℂ V] {d s : ℕ}
    (bV : Module.Basis (Fin d) ℂ V) (hsd : s ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Module.finrank ℂ (unitarySub bV hsd U) = s := by
  rw [unitarySub, LinearEquiv.finrank_map_eq]
  have hUstar : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hli : LinearIndependent ℂ
      (fun j : Fin s ↦ fun i : Fin d ↦ (U : Matrix (Fin d) (Fin d) ℂ) i (Fin.castLE hsd j)) := by
    rw [Fintype.linearIndependent_iff]
    intro d_coeff hd_sum j
    have hmul : (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        (fun k : Fin d ↦ if hk : k.val < s then d_coeff ⟨k.val, hk⟩ else 0) = 0 := by
      ext i
      have hi := congrFun hd_sum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      calc ∑ k : Fin d, (U : Matrix (Fin d) (Fin d) ℂ) i k *
            (if hk : k.val < s then d_coeff ⟨k.val, hk⟩ else 0)
          = ∑ k ∈ Finset.univ.image (Fin.castLE hsd),
              (U : Matrix (Fin d) (Fin d) ℂ) i k *
              (if hk : k.val < s then d_coeff ⟨k.val, hk⟩ else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
            have hlt : ¬ k.val < s := fun hlt ↦
              hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hlt]
        _ = ∑ k : Fin s, d_coeff k * (U : Matrix (Fin d) (Fin d) ℂ) i (Fin.castLE hsd k) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hsd h)]
            refine Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt, mul_comm]
        _ = 0 := hi
    have hz := congrArg (fun x ↦ (star (U : Matrix (Fin d) (Fin d) ℂ)) *ᵥ x) hmul
    rw [Matrix.mulVec_mulVec, hUstar, Matrix.one_mulVec, Matrix.mulVec_zero] at hz
    simpa [j.isLt] using congrFun hz (Fin.castLE hsd j)
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private theorem unitarySub_dualAnnihilator {V : Type*} [AddCommGroup V] [Module ℂ V] {d s : ℕ}
    (bV : Module.Basis (Fin d) ℂ V) (hsd : s ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (unitarySub bV hsd U).dualAnnihilator =
      Submodule.span ℂ
        (Set.range fun i : Fin (d - s) ↦ dualRow bV U ⟨s + i.val, by omega⟩) := by
  have h0 := dualAnnihilator_first_cols_unitary hsd U
  ext α
  simp only [Submodule.mem_dualAnnihilator]
  constructor
  · intro hα
    have hα' : α.comp bV.equivFun.symm.toLinearMap ∈
        (Submodule.span ℂ (Set.range fun j : Fin s ↦ fun i : Fin d ↦
          (U : Matrix (Fin d) (Fin d) ℂ) i (Fin.castLE hsd j))).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      exact hα (bV.equivFun.symm v) ⟨v, hv, rfl⟩
    rw [h0] at hα'
    have hmap : α = (α.comp bV.equivFun.symm.toLinearMap).comp bV.equivFun.toLinearMap := by
      ext x; simp
    rw [hmap]
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by
        have : (x + y).comp bV.equivFun.toLinearMap =
            x.comp bV.equivFun.toLinearMap + y.comp bV.equivFun.toLinearMap := by ext z; simp
        rw [this]; exact Submodule.add_mem _ hx hy)
      (fun z x _ hx ↦ by
        have : (z • x).comp bV.equivFun.toLinearMap =
            z • x.comp bV.equivFun.toLinearMap := by ext w; simp
        rw [this]; exact Submodule.smul_mem _ z hx) hα'
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  · intro hα x hx
    obtain ⟨v, hv, rfl⟩ := hx
    refine Submodule.span_induction ?_ (by simp)
      (fun f g _ _ hf hg ↦ by rw [LinearMap.add_apply, hf, hg, add_zero])
      (fun z f _ hf ↦ by rw [LinearMap.smul_apply, hf, smul_zero]) hα
    rintro _ ⟨i, rfl⟩
    have hmem : dotDual
        (fun l : Fin d ↦ star (U : Matrix (Fin d) (Fin d) ℂ) ⟨s + i.val, by omega⟩ l) ∈
        (Submodule.span ℂ (Set.range fun j : Fin s ↦ fun l : Fin d ↦
          (U : Matrix (Fin d) (Fin d) ℂ) l (Fin.castLE hsd j))).dualAnnihilator := by
      rw [h0]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_dualAnnihilator] at hmem
    simp only [dualRow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact hmem v hv

private theorem span_dualRow_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} (bV : Module.Basis (Fin d) ℂ V)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Submodule.span ℂ (Set.range (dualRow bV U)) = ⊤ := by
  have hUstar : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hli : LinearIndependent ℂ (dualRow bV U) := by
    rw [Fintype.linearIndependent_iff]
    intro c_coeff hd k
    have hval := congrArg (fun f : Module.Dual ℂ V ↦
      f (bV.equivFun.symm fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ) i k)) hd
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      dualRow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      dotDual, LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hdot : ∀ k' : Fin d,
        dotProduct (fun i ↦ (star (U : Matrix (Fin d) (Fin d) ℂ)) k' i)
          (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ) i k) = if k' = k then 1 else 0 := fun k' ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using
        congrFun (congrFun hUstar k') k
    simp only [hdot, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hval
    exact hval
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card hli, Subspace.dual_finrank_eq, Module.finrank_eq_card_basis bV]

private theorem exists_unitarySub_ge {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {d s : ℕ} (bV : Module.Basis (Fin d) ℂ V) (hsd : s ≤ d)
    (W : Submodule ℂ V) (hWs : Module.finrank ℂ W ≤ s) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ, W ≤ unitarySub bV hsd U := by
  have hds : s ≤ Module.finrank ℂ V := by
    rwa [Module.finrank_eq_card_basis bV, Fintype.card_fin]
  obtain ⟨V', hV'ge, hV'dim⟩ := exists_submodule_ge_finrank_eq W hWs hds
  obtain ⟨U, hU⟩ := exists_unitary_first_cols_span hsd (V'.map bV.equivFun.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq, hV'dim])
  have hsub_eq : unitarySub bV hsd U = V' := by
    ext x
    simp only [unitarySub, hU, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx; exact ⟨bV.equivFun x, ⟨x, hx, rfl⟩, bV.equivFun.symm_apply_apply x⟩
  exact ⟨U, hsub_eq ▸ hV'ge⟩

private noncomputable def lickteigEvalMat {X Y Z : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {a b c s : ℕ} (bX : Module.Basis (Fin a) ℂ X) (bY : Module.Basis (Fin b) ℂ Y)
    (bZ : Module.Basis (Fin c) ℂ Z) (hsX : s ≤ a) (hsY : s ≤ b)
    (S : X ⊗[ℂ] Y ⊗[ℂ] Z)
    (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ) :
    Matrix (Fin c) ((Fin (a - s) × Fin b) ⊕ (Fin a × Fin (b - s))) ℂ :=
  Matrix.of fun r_idx col ↦
    match col with
    | Sum.inl (i, j) =>
        bZ.equivFun (tensorToBilin S (dualRow bX U ⟨s + i.val, by omega⟩) (dualRow bY V j)) r_idx
    | Sum.inr (i, j) =>
        bZ.equivFun (tensorToBilin S (dualRow bX U i) (dualRow bY V ⟨s + j.val, by omega⟩)) r_idx

private theorem rank_lickteigEvalMat {X Y Z : Type*}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    {a b c s : ℕ} (bX : Module.Basis (Fin a) ℂ X) (bY : Module.Basis (Fin b) ℂ Y)
    (bZ : Module.Basis (Fin c) ℂ Z) (hsX : s ≤ a) (hsY : s ≤ b)
    (S : X ⊗[ℂ] Y ⊗[ℂ] Z)
    (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ) :
    (lickteigEvalMat bX bY bZ hsX hsY S U V).rank =
      Module.finrank ℂ
        (Submodule.map (TensorProduct.lift (tensorToBilin S))
          (LinearMap.range (((unitarySub bX hsX U).dualAnnihilator).subtype.rTensor
            (Module.Dual ℂ Y)) ⊔
           LinearMap.range (((unitarySub bY hsY V).dualAnnihilator).subtype.lTensor
            (Module.Dual ℂ X)))) := by
  rw [Matrix.rank, Matrix.range_mulVecLin]
  have hspan_annX := unitarySub_dualAnnihilator bX hsX U
  have hspan_annY := unitarySub_dualAnnihilator bY hsY V
  have hspan_allX := span_dualRow_eq_top bX U
  have hspan_allY := span_dualRow_eq_top bY V
  have hmap :
      Submodule.span ℂ (Set.range (lickteigEvalMat bX bY bZ hsX hsY S U V).col) =
      (Submodule.map (TensorProduct.lift (tensorToBilin S))
        (LinearMap.range (((unitarySub bX hsX U).dualAnnihilator).subtype.rTensor
          (Module.Dual ℂ Y)) ⊔
         LinearMap.range (((unitarySub bY hsY V).dualAnnihilator).subtype.lTensor
          (Module.Dual ℂ X)))).map bZ.equivFun.toLinearMap := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨col, rfl⟩
      rcases col with ⟨i, j⟩ | ⟨i, j⟩
      · refine ⟨tensorToBilin S (dualRow bX U ⟨s + i.val, by omega⟩) (dualRow bY V j), ?_, rfl⟩
        refine ⟨dualRow bX U ⟨s + i.val, by omega⟩ ⊗ₜ[ℂ] dualRow bY V j,
          Submodule.mem_sup_left ⟨⟨dualRow bX U ⟨s + i.val, by omega⟩, ?_⟩ ⊗ₜ[ℂ]
            dualRow bY V j, rfl⟩, rfl⟩
        rw [hspan_annX]; exact Submodule.subset_span ⟨i, rfl⟩
      · refine ⟨tensorToBilin S (dualRow bX U i) (dualRow bY V ⟨s + j.val, by omega⟩), ?_, rfl⟩
        refine ⟨dualRow bX U i ⊗ₜ[ℂ] dualRow bY V ⟨s + j.val, by omega⟩,
          Submodule.mem_sup_right ⟨dualRow bX U i ⊗ₜ[ℂ]
            ⟨dualRow bY V ⟨s + j.val, by omega⟩, ?_⟩, rfl⟩, rfl⟩
        rw [hspan_annY]; exact Submodule.subset_span ⟨j, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap, sup_le_iff]
      constructor
      · rintro _ ⟨w, rfl⟩
        refine TensorProduct.inductionOn w (fun αs β ↦ ?_)
          (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        rcases αs with ⟨α, hα⟩
        rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, Submodule.mem_comap,
          Submodule.mem_comap, TensorProduct.lift.tmul]
        change bZ.equivFun (tensorToBilin S α β) ∈
          Submodule.span ℂ (Set.range (lickteigEvalMat bX bY bZ hsX hsY S U V).col)
        rw [hspan_annX] at hα
        refine Submodule.span_induction (p := fun α' _ ↦
            bZ.equivFun (tensorToBilin S α' β) ∈
              Submodule.span ℂ (Set.range (lickteigEvalMat bX bY bZ hsX hsY S U V).col))
          ?_ (by simp)
          (fun f g _ _ hf hg ↦ by
            simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hf hg)
          (fun z f _ hf ↦ by
            simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ z hf) hα
        rintro _ ⟨i, rfl⟩
        have hβ : β ∈ Submodule.span ℂ (Set.range (dualRow bY V)) := by rw [hspan_allY]; trivial
        refine Submodule.span_induction (p := fun β' _ ↦
            bZ.equivFun (tensorToBilin S (dualRow bX U ⟨s + i.val, by omega⟩) β') ∈
              Submodule.span ℂ (Set.range (lickteigEvalMat bX bY bZ hsX hsY S U V).col))
          ?_ (by simp)
          (fun f g _ _ hf hg ↦ by simp only [map_add]; exact Submodule.add_mem _ hf hg)
          (fun z f _ hf ↦ by simp only [map_smul]; exact Submodule.smul_mem _ z hf) hβ
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl (i, j), rfl⟩
      · rintro _ ⟨w, rfl⟩
        refine TensorProduct.inductionOn w (fun α βs ↦ ?_)
          (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        rcases βs with ⟨β, hβ⟩
        rw [LinearMap.lTensor_tmul, Submodule.coe_subtype, Submodule.mem_comap,
          Submodule.mem_comap, TensorProduct.lift.tmul]
        change bZ.equivFun (tensorToBilin S α β) ∈
          Submodule.span ℂ (Set.range (lickteigEvalMat bX bY bZ hsX hsY S U V).col)
        have hα : α ∈ Submodule.span ℂ (Set.range (dualRow bX U)) := by rw [hspan_allX]; trivial
        refine Submodule.span_induction (p := fun α' _ ↦
            bZ.equivFun (tensorToBilin S α' β) ∈
              Submodule.span ℂ (Set.range (lickteigEvalMat bX bY bZ hsX hsY S U V).col))
          ?_ (by simp)
          (fun f g _ _ hf hg ↦ by
            simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hf hg)
          (fun z f _ hf ↦ by
            simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ z hf) hα
        rintro _ ⟨i, rfl⟩
        rw [hspan_annY] at hβ
        refine Submodule.span_induction (p := fun β' _ ↦
            bZ.equivFun (tensorToBilin S (dualRow bX U i) β') ∈
              Submodule.span ℂ (Set.range (lickteigEvalMat bX bY bZ hsX hsY S U V).col))
          ?_ (by simp)
          (fun f g _ _ hf hg ↦ by simp only [map_add]; exact Submodule.add_mem _ hf hg)
          (fun z f _ hf ↦ by simp only [map_smul]; exact Submodule.smul_mem _ z hf) hβ
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr (i, j), rfl⟩
  rw [hmap, LinearEquiv.finrank_map_eq]

private theorem rank_lickteigEvalMat_le_of_sum {X Y Z : Type*}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    {a b c r s : ℕ} (bX : Module.Basis (Fin a) ℂ X) (bY : Module.Basis (Fin b) ℂ Y)
    (bZ : Module.Basis (Fin c) ℂ Z) (hsX : s ≤ a) (hsY : s ≤ b)
    (xx : Fin (r + s) → X) (yy : Fin (r + s) → Y) (zz : Fin (r + s) → Z)
    {U : Matrix.unitaryGroup (Fin a) ℂ} {V : Matrix.unitaryGroup (Fin b) ℂ}
    (hX : Submodule.span ℂ (Set.range fun i : Fin s ↦ xx (Fin.natAdd r i)) ≤
      unitarySub bX hsX U)
    (hY : Submodule.span ℂ (Set.range fun i : Fin s ↦ yy (Fin.natAdd r i)) ≤
      unitarySub bY hsY V) :
    (lickteigEvalMat bX bY bZ hsX hsY
      (∑ i, pureTensor (xx i) (yy i) (zz i)) U V).rank ≤ r := by
  rw [rank_lickteigEvalMat]
  let WZ : Submodule ℂ Z := Submodule.span ℂ (Set.range fun k : Fin r ↦ zz (Fin.castAdd s k))
  have hle_WZ : Submodule.map (TensorProduct.lift (tensorToBilin
      (∑ i, pureTensor (xx i) (yy i) (zz i))))
      (LinearMap.range (((unitarySub bX hsX U).dualAnnihilator).subtype.rTensor
        (Module.Dual ℂ Y)) ⊔
       LinearMap.range (((unitarySub bY hsY V).dualAnnihilator).subtype.lTensor
        (Module.Dual ℂ X))) ≤ WZ := by
    rw [Submodule.map_le_iff_le_comap, sup_le_iff]
    constructor
    · rintro _ ⟨w, rfl⟩
      refine TensorProduct.inductionOn w (fun ⟨α, hα⟩ β ↦ ?_)
        (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, Submodule.mem_comap,
        TensorProduct.lift.tmul, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
        Fin.sum_univ_add]
      have hsecond : (∑ i : Fin s, tensorToBilin (pureTensor (xx (Fin.natAdd r i))
          (yy (Fin.natAdd r i)) (zz (Fin.natAdd r i))) α β) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [tensorToBilin_pureTensor]
        rw [Submodule.mem_dualAnnihilator] at hα
        have hα0 : α (xx (Fin.natAdd r i)) = 0 := hα _ (hX (Submodule.subset_span ⟨i, rfl⟩))
        simp [hα0]
      rw [hsecond, add_zero]
      refine Submodule.sum_mem WZ fun k _ ↦ ?_
      rw [tensorToBilin_pureTensor]
      exact Submodule.smul_mem WZ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨w, rfl⟩
      refine TensorProduct.inductionOn w (fun α ⟨β, hβ⟩ ↦ ?_)
        (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      rw [LinearMap.lTensor_tmul, Submodule.coe_subtype, Submodule.mem_comap,
        TensorProduct.lift.tmul, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
        Fin.sum_univ_add]
      have hsecond : (∑ i : Fin s, tensorToBilin (pureTensor (xx (Fin.natAdd r i))
          (yy (Fin.natAdd r i)) (zz (Fin.natAdd r i))) α β) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [tensorToBilin_pureTensor]
        rw [Submodule.mem_dualAnnihilator] at hβ
        have hβ0 : β (yy (Fin.natAdd r i)) = 0 := hβ _ (hY (Submodule.subset_span ⟨i, rfl⟩))
        simp [hβ0]
      rw [hsecond, add_zero]
      refine Submodule.sum_mem WZ fun k _ ↦ ?_
      rw [tensorToBilin_pureTensor]
      exact Submodule.smul_mem WZ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact (Submodule.finrank_mono hle_WZ).trans (finrank_span_range_le _)

private theorem tendsto_lickteigEvalMat {X Y Z : Type*}
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    {a b c s : ℕ} (bX : Module.Basis (Fin a) ℂ X) (bY : Module.Basis (Fin b) ℂ Y)
    (bZ : Module.Basis (Fin c) ℂ Z) (hsX : s ≤ a) (hsY : s ≤ b)
    {g : ℕ → X ⊗[ℂ] Y ⊗[ℂ] Z} {T : X ⊗[ℂ] Y ⊗[ℂ] Z} (hlim : WeakTendsto g T)
    {Uk : ℕ → Matrix.unitaryGroup (Fin a) ℂ} {U₀ : Matrix.unitaryGroup (Fin a) ℂ}
    {Vk : ℕ → Matrix.unitaryGroup (Fin b) ℂ} {V₀ : Matrix.unitaryGroup (Fin b) ℂ}
    (hU : Tendsto Uk atTop (𝓝 U₀)) (hV : Tendsto Vk atTop (𝓝 V₀)) :
    Tendsto (fun k ↦ lickteigEvalMat bX bY bZ hsX hsY (g k) (Uk k) (Vk k)) atTop
      (𝓝 (lickteigEvalMat bX bY bZ hsX hsY T U₀ V₀)) := by
  refine tendsto_pi_nhds.mpr fun r_idx ↦ tendsto_pi_nhds.mpr fun col ↦ ?_
  have hU_lim : Tendsto (fun k ↦ star (Uk k : Matrix (Fin a) (Fin a) ℂ)) atTop
      (𝓝 (star (U₀ : Matrix (Fin a) (Fin a) ℂ))) :=
    (continuous_subtype_val.star.tendsto U₀).comp hU
  have hV_lim : Tendsto (fun k ↦ star (Vk k : Matrix (Fin b) (Fin b) ℂ)) atTop
      (𝓝 (star (V₀ : Matrix (Fin b) (Fin b) ℂ))) :=
    (continuous_subtype_val.star.tendsto V₀).comp hV
  have hentry_lim : ∀ (kx : Fin a) (ky : Fin b),
      Tendsto (fun k ↦ bZ.equivFun (tensorToBilin (g k)
        (dualRow bX (Uk k) kx) (dualRow bY (Vk k) ky)) r_idx) atTop
        (𝓝 (bZ.equivFun (tensorToBilin T (dualRow bX U₀ kx) (dualRow bY V₀ ky)) r_idx)) := by
    intro kx ky
    have hdecomp : ∀ (S : X ⊗[ℂ] Y ⊗[ℂ] Z) (U : Matrix.unitaryGroup (Fin a) ℂ)
        (V : Matrix.unitaryGroup (Fin b) ℂ),
        bZ.equivFun (tensorToBilin S (dualRow bX U kx) (dualRow bY V ky)) r_idx =
          ∑ i : Fin a, ∑ j : Fin b,
            (star (U : Matrix (Fin a) (Fin a) ℂ) kx i) *
            (star (V : Matrix (Fin b) (Fin b) ℂ) ky j) *
            bZ.equivFun (tensorToBilin S (bX.dualBasis i) (bY.dualBasis j)) r_idx := by
      intro S U V
      have hX_eq : dualRow bX U kx =
          ∑ i : Fin a, star (U : Matrix (Fin a) (Fin a) ℂ) kx i • bX.dualBasis i := by
        apply bX.ext; intro i'
        simp only [dualRow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dotDual,
          LinearMap.coe_mk, AddHom.coe_mk, dotProduct, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, Module.Basis.equivFun_apply, Module.Basis.repr_self,
          Module.Basis.dualBasis_apply_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hY_eq : dualRow bY V ky =
          ∑ j : Fin b, star (V : Matrix (Fin b) (Fin b) ℂ) ky j • bY.dualBasis j := by
        apply bY.ext; intro j'
        simp only [dualRow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dotDual,
          LinearMap.coe_mk, AddHom.coe_mk, dotProduct, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, Module.Basis.equivFun_apply, Module.Basis.repr_self,
          Module.Basis.dualBasis_apply_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hX_eq, hY_eq]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hdecomp]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    have h1 : Tendsto (fun k ↦ star (Uk k : Matrix (Fin a) (Fin a) ℂ) kx i) atTop
        (𝓝 (star (U₀ : Matrix (Fin a) (Fin a) ℂ) kx i)) :=
      ((continuous_id.matrix_elem kx i).tendsto _).comp hU_lim
    have h2 : Tendsto (fun k ↦ star (Vk k : Matrix (Fin b) (Fin b) ℂ) ky j) atTop
        (𝓝 (star (V₀ : Matrix (Fin b) (Fin b) ℂ) ky j)) :=
      ((continuous_id.matrix_elem ky j).tendsto _).comp hV_lim
    let ψ : Module.Dual ℂ (X ⊗[ℂ] Y ⊗[ℂ] Z) :=
      { toFun := fun S ↦ bZ.equivFun (tensorToBilin S (bX.dualBasis i) (bY.dualBasis j)) r_idx
        map_add' := fun S₁ S₂ ↦ by simp [map_add]
        map_smul' := fun z S ↦ by simp [map_smul] }
    exact (h1.mul h2).mul (hlim ψ)
  rcases col with ⟨i, j⟩ | ⟨i, j⟩
  · exact hentry_lim ⟨s + i.val, by omega⟩ j
  · exact hentry_lim i ⟨s + j.val, by omega⟩

private noncomputable def matHomeo {d : ℕ} : Matrix (Fin d) (Fin d) ℂ ≃ₜ (Fin d × Fin d → ℂ) where
  toFun M q := M q.1 q.2
  invFun g i j := g (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun q ↦ continuous_id.matrix_elem q.1 q.2
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (i, j)

private theorem unitaryGroup_firstCountable (d : ℕ) :
    FirstCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
  ((matHomeo (d := d)).isInducing.comp Topology.IsInducing.subtypeVal).firstCountableTopology

private theorem isSeqCompact_prod_of_firstCountable {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    [FirstCountableTopology X] [FirstCountableTopology Y] :
    IsSeqCompact (Set.univ : Set (X × Y)) :=
  IsCompact.isSeqCompact isCompact_univ

private theorem isSeqCompact_prod3_of_firstCountable {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    [FirstCountableTopology X] [FirstCountableTopology Y] [FirstCountableTopology Z] :
    IsSeqCompact (Set.univ : Set (X × Y × Z)) :=
  IsCompact.isSeqCompact isCompact_univ

/-- **Section 5, eq. (5.1) (Lickteig's closed condition)**: if $T \in A \otimes B \otimes C$ has
border rank at most $r + s$ (with $s \le \min(\dim A, \dim B)$), then there exist
$s$-dimensional subspaces $A' \subseteq A$, $B' \subseteq B$ such that, viewing
$T : A^* \otimes B^* \to C$,
$$
  \dim\!\left(T\!\left((A')^\perp \otimes B^* + A^* \otimes (B')^\perp\right)\right) \le r.
$$ -/
theorem lickteig_eq_5_1 {r s : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (hT : HasBorderRankLe (r + s) T)
    (hsA : s ≤ Module.finrank ℂ A) (hsB : s ≤ Module.finrank ℂ B) :
    ∃ (A' : Submodule ℂ A) (B' : Submodule ℂ B),
      Module.finrank ℂ A' = s ∧ Module.finrank ℂ B' = s ∧
      Module.finrank ℂ
        (Submodule.map (TensorProduct.lift (tensorToBilin T))
          (LinearMap.range ((A'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ B)) ⊔
           LinearMap.range ((B'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ A)))) ≤ r := by
  classical
  let bA := Module.finBasis ℂ A
  let bB := Module.finBasis ℂ B
  let bC := Module.finBasis ℂ C
  set a := Module.finrank ℂ A
  set b := Module.finrank ℂ B
  have hrank_step : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C, HasTensorRankLe (r + s) S →
      ∃ (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ),
        (lickteigEvalMat bA bB bC hsA hsB S U V).rank ≤ r := by
    rintro S ⟨aa, bb, cc, rfl⟩
    obtain ⟨U, hU⟩ := exists_unitarySub_ge bA hsA _ (finrank_span_range_le _)
    obtain ⟨V, hV⟩ := exists_unitarySub_ge bB hsB _ (finrank_span_range_le _)
    exact ⟨U, V, rank_lickteigEvalMat_le_of_sum bA bB bC hsA hsB aa bb cc hU hV⟩
  obtain ⟨f, hf, hlim⟩ := hT
  choose U V hUV using fun k ↦ hrank_step (f k) (hf k)
  let p : ℕ → Matrix.unitaryGroup (Fin a) ℂ × Matrix.unitaryGroup (Fin b) ℂ :=
    fun k ↦ (U k, V k)
  have hseq_compact : IsSeqCompact (Set.univ : Set
      (Matrix.unitaryGroup (Fin a) ℂ × Matrix.unitaryGroup (Fin b) ℂ)) :=
    @isSeqCompact_prod_of_firstCountable _ _ _ _ _ _
      (unitaryGroup_firstCountable a) (unitaryGroup_firstCountable b)
  obtain ⟨⟨U₀, V₀⟩, _, φ, hφ_mono, hφ_lim⟩ := hseq_compact fun k ↦ Set.mem_univ (p k)
  have hmat_lim := tendsto_lickteigEvalMat bA bB bC hsA hsB
    (fun ψ ↦ (hlim ψ).comp hφ_mono.tendsto_atTop)
    ((continuous_fst.tendsto (U₀, V₀)).comp hφ_lim)
    ((continuous_snd.tendsto (U₀, V₀)).comp hφ_lim)
  have hclosed : IsClosed {M : Matrix (Fin (Module.finrank ℂ C))
      ((Fin (a - s) × Fin b) ⊕ (Fin a × Fin (b - s))) ℂ | M.rank ≤ r} :=
    Matrix.isClosed_setOfPred_rank_le r
  have hrank_T : (lickteigEvalMat bA bB bC hsA hsB T U₀ V₀).rank ≤ r :=
    hclosed.mem_of_tendsto hmat_lim (Eventually.of_forall fun k ↦ hUV (φ k))
  refine ⟨unitarySub bA hsA U₀, unitarySub bB hsB V₀,
    unitarySub_finrank bA hsA U₀, unitarySub_finrank bB hsB V₀, ?_⟩
  rwa [← rank_lickteigEvalMat bA bB bC hsA hsB T U₀ V₀]

/-- **Section 5, eq. (5.1) (three-factor symmetric form)**: if $T \in A \otimes B \otimes C$ has
border rank at most $r + s$ with $s \le \min(\dim A, \dim B, \dim C)$, then there exist
$s$-dimensional subspaces $A' \subseteq A$, $B' \subseteq B$, $C' \subseteq C$ such that all
three cyclic Lickteig images have dimension at most $r$. -/
theorem lickteig_eq_5_1_symmetric {r s : ℕ} {T : A ⊗[ℂ] B ⊗[ℂ] C}
    (hT : HasBorderRankLe (r + s) T)
    (hsA : s ≤ Module.finrank ℂ A) (hsB : s ≤ Module.finrank ℂ B)
    (hsC : s ≤ Module.finrank ℂ C) :
    ∃ (A' : Submodule ℂ A) (B' : Submodule ℂ B) (C' : Submodule ℂ C),
      Module.finrank ℂ A' = s ∧ Module.finrank ℂ B' = s ∧ Module.finrank ℂ C' = s ∧
      Module.finrank ℂ
        (Submodule.map (TensorProduct.lift (tensorToBilin T))
          (LinearMap.range ((A'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ B)) ⊔
           LinearMap.range ((B'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ A)))) ≤ r ∧
      Module.finrank ℂ
        (Submodule.map (TensorProduct.lift (tensorToBilin (swapBC T)))
          (LinearMap.range ((A'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ C)) ⊔
           LinearMap.range ((C'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ A)))) ≤ r ∧
      Module.finrank ℂ
        (Submodule.map (TensorProduct.lift (tensorToBilin (rotBCA T)))
          (LinearMap.range ((B'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ C)) ⊔
           LinearMap.range ((C'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ B)))) ≤ r := by
  classical
  let bA := Module.finBasis ℂ A
  let bB := Module.finBasis ℂ B
  let bC := Module.finBasis ℂ C
  set a := Module.finrank ℂ A
  set b := Module.finrank ℂ B
  set c := Module.finrank ℂ C
  have hrank_step : ∀ S : A ⊗[ℂ] B ⊗[ℂ] C, HasTensorRankLe (r + s) S →
      ∃ (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ)
        (W : Matrix.unitaryGroup (Fin c) ℂ),
        (lickteigEvalMat bA bB bC hsA hsB S U V).rank ≤ r ∧
        (lickteigEvalMat bA bC bB hsA hsC (swapBC S) U W).rank ≤ r ∧
        (lickteigEvalMat bB bC bA hsB hsC (rotBCA S) V W).rank ≤ r := by
    rintro S ⟨aa, bb, cc, rfl⟩
    obtain ⟨U, hU⟩ := exists_unitarySub_ge bA hsA _ (finrank_span_range_le _)
    obtain ⟨V, hV⟩ := exists_unitarySub_ge bB hsB _ (finrank_span_range_le _)
    obtain ⟨W, hW⟩ := exists_unitarySub_ge bC hsC _ (finrank_span_range_le _)
    refine ⟨U, V, W, rank_lickteigEvalMat_le_of_sum bA bB bC hsA hsB aa bb cc hU hV, ?_, ?_⟩
    · have hswap : swapBC (∑ i, pureTensor (aa i) (bb i) (cc i)) =
          ∑ i, pureTensor (aa i) (cc i) (bb i) := by
        simp [map_sum]
      rw [hswap]
      exact rank_lickteigEvalMat_le_of_sum bA bC bB hsA hsC aa cc bb hU hW
    · have hrot : rotBCA (∑ i, pureTensor (aa i) (bb i) (cc i)) =
          ∑ i, pureTensor (bb i) (cc i) (aa i) := by
        simp [map_sum]
      rw [hrot]
      exact rank_lickteigEvalMat_le_of_sum bB bC bA hsB hsC bb cc aa hV hW
  obtain ⟨f, hf, hlim⟩ := hT
  have hex : ∀ k : ℕ, ∃ p : Matrix.unitaryGroup (Fin a) ℂ × Matrix.unitaryGroup (Fin b) ℂ ×
      Matrix.unitaryGroup (Fin c) ℂ,
      (lickteigEvalMat bA bB bC hsA hsB (f k) p.1 p.2.1).rank ≤ r ∧
      (lickteigEvalMat bA bC bB hsA hsC (swapBC (f k)) p.1 p.2.2).rank ≤ r ∧
      (lickteigEvalMat bB bC bA hsB hsC (rotBCA (f k)) p.2.1 p.2.2).rank ≤ r := fun k ↦ by
    obtain ⟨U, V, W, h1, h2, h3⟩ := hrank_step (f k) (hf k)
    exact ⟨(U, V, W), h1, h2, h3⟩
  choose p hp using hex
  have hseq_compact : IsSeqCompact (Set.univ : Set
      (Matrix.unitaryGroup (Fin a) ℂ × Matrix.unitaryGroup (Fin b) ℂ ×
        Matrix.unitaryGroup (Fin c) ℂ)) :=
    @isSeqCompact_prod3_of_firstCountable _ _ _ _ _ _ _ _ _
      (unitaryGroup_firstCountable a) (unitaryGroup_firstCountable b)
      (unitaryGroup_firstCountable c)
  obtain ⟨⟨U₀, V₀, W₀⟩, _, φ, hφ_mono, hφ_lim⟩ := hseq_compact fun k ↦ Set.mem_univ (p k)
  have hU_lim : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 U₀) :=
    (continuous_fst.tendsto (U₀, V₀, W₀)).comp hφ_lim
  have hV_lim : Tendsto (fun k ↦ (p (φ k)).2.1) atTop (𝓝 V₀) :=
    ((continuous_fst.comp continuous_snd).tendsto (U₀, V₀, W₀)).comp hφ_lim
  have hW_lim : Tendsto (fun k ↦ (p (φ k)).2.2) atTop (𝓝 W₀) :=
    ((continuous_snd.comp continuous_snd).tendsto (U₀, V₀, W₀)).comp hφ_lim
  have hlim_φ : WeakTendsto (fun k ↦ f (φ k)) T := fun ψ ↦ (hlim ψ).comp hφ_mono.tendsto_atTop
  have hmat1 := tendsto_lickteigEvalMat bA bB bC hsA hsB hlim_φ hU_lim hV_lim
  have hmat2 := tendsto_lickteigEvalMat bA bC bB hsA hsC
    (hlim_φ.map swapBC.toLinearMap) hU_lim hW_lim
  have hmat3 := tendsto_lickteigEvalMat bB bC bA hsB hsC
    (hlim_φ.map rotBCA.toLinearMap) hV_lim hW_lim
  have hrank1 : (lickteigEvalMat bA bB bC hsA hsB T U₀ V₀).rank ≤ r :=
    (Matrix.isClosed_setOfPred_rank_le r).mem_of_tendsto hmat1
      (Eventually.of_forall fun k ↦ (hp (φ k)).1)
  have hrank2 : (lickteigEvalMat bA bC bB hsA hsC (swapBC T) U₀ W₀).rank ≤ r :=
    (Matrix.isClosed_setOfPred_rank_le r).mem_of_tendsto hmat2
      (Eventually.of_forall fun k ↦ (hp (φ k)).2.1)
  have hrank3 : (lickteigEvalMat bB bC bA hsB hsC (rotBCA T) V₀ W₀).rank ≤ r :=
    (Matrix.isClosed_setOfPred_rank_le r).mem_of_tendsto hmat3
      (Eventually.of_forall fun k ↦ (hp (φ k)).2.2)
  refine ⟨unitarySub bA hsA U₀, unitarySub bB hsB V₀, unitarySub bC hsC W₀,
    unitarySub_finrank bA hsA U₀, unitarySub_finrank bB hsB V₀, unitarySub_finrank bC hsC W₀,
    ?_, ?_, ?_⟩
  · rwa [← rank_lickteigEvalMat bA bB bC hsA hsB T U₀ V₀]
  · rwa [← rank_lickteigEvalMat bA bC bB hsA hsC (swapBC T) U₀ W₀]
  · rwa [← rank_lickteigEvalMat bB bC bA hsB hsC (rotBCA T) V₀ W₀]

end LickteigEq51

section NonVacuityWitnesses

/-- Intended-domain joint non-vacuity witness for **Theorem 1.1** (`theorem_1_1`) on genuine
rectangular matrix multiplication `(m = 4, n = 3, l = 2)`: all hypotheses hold simultaneously
and yield the nontrivial lower bound `9 ≤ borderRank (matrixMulTensor 4 3 2)`. -/
theorem nonvacuity_theorem_1_1 :
    1 ≤ (4 : ℕ) ∧ (3 : ℕ) ≤ 4 ∧ 1 ≤ (2 : ℕ) ∧
      (9 : ℝ) ≤ (borderRank (matrixMulTensor 4 3 2) : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h := theorem_1_1 (m := 4) (n := 3) (l := 2) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((3 * 2 * (3 + 4 - 1) : ℕ) : ℝ) / (4 : ℝ) = 9 := by norm_num
  linarith

/-- Intended-domain joint non-vacuity witness for **Theorem 2.1** (`theorem_2_1`) and
`finrank_range_koszulFlattening_pureTensor_eq` on a genuine nonzero pure tensor in
`(Fin 4 → ℂ) ⊗ (Fin 3 → ℂ) ⊗ (Fin 3 → ℂ)` at `p = 1`: all hypotheses hold simultaneously and
`finrank (range (koszulFlattening 1 T)) = 3 = Nat.choose (4 - 1) 1`. -/
theorem nonvacuity_theorem_2_1 :
    let T : (Fin 4 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) :=
      pureTensor (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)
    1 < Module.finrank ℂ (Fin 4 → ℂ) ∧
      Module.finrank ℂ (LinearMap.range (koszulFlattening 1 T)) = 3 ∧
      borderRank T = 1 := by
  dsimp only
  let v4 : Fin 4 → ℂ := Pi.single 0 1
  let v3 : Fin 3 → ℂ := Pi.single 0 1
  have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := Module.finrank_fin_fun ℂ
  have ha : v4 ≠ 0 := by intro h; simpa [v4] using congrFun h 0
  have hb : v3 ≠ 0 := by intro h; simpa [v3] using congrFun h 0
  have hrank :
      Module.finrank ℂ (LinearMap.range (koszulFlattening 1 (pureTensor v4 v3 v3))) = 3 := by
    rw [finrank_range_koszulFlattening_pureTensor_eq 1 ha hb hb, h4]
    norm_num
  have hbr_le : borderRank (pureTensor v4 v3 v3) ≤ 1 :=
    (borderRank_le_tensorRank _).trans (tensorRank_pureTensor_le_one _ _ _)
  have hbr_ge : 1 ≤ borderRank (pureTensor v4 v3 v3) := by
    have h := theorem_2_1_mul 1 (pureTensor v4 v3 v3)
    rw [hrank, h4] at h
    norm_num at h
    omega
  exact ⟨by omega, hrank, le_antisymm hbr_le hbr_ge⟩

/-- Intended-domain joint non-vacuity witness for **Section 5**
(`hasBorderRankLe_memSubspaceVariety`, `lickteig_eq_5_1`, and `lickteig_eq_5_1_symmetric`) on a
rank-2 tensor in `(Fin 3 → ℂ) ⊗ (Fin 3 → ℂ) ⊗ (Fin 3 → ℂ)` with `r = 1, s = 1`. -/
theorem nonvacuity_section_5 :
    let T : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) :=
      pureTensor (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ)
        (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) +
      pureTensor (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ) (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ)
        (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ)
    HasBorderRankLe 2 T ∧ MemSubspaceVariety 2 T ∧
      (∃ (A' B' : Submodule ℂ (Fin 3 → ℂ)),
        Module.finrank ℂ A' = 1 ∧ Module.finrank ℂ B' = 1 ∧
        Module.finrank ℂ
          (Submodule.map (TensorProduct.lift (tensorToBilin T))
            (LinearMap.range ((A'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ (Fin 3 → ℂ))) ⊔
             LinearMap.range ((B'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ (Fin 3 → ℂ)))))
          ≤ 1) ∧
      (∃ (A' B' C' : Submodule ℂ (Fin 3 → ℂ)),
        Module.finrank ℂ A' = 1 ∧ Module.finrank ℂ B' = 1 ∧ Module.finrank ℂ C' = 1 ∧
        Module.finrank ℂ
          (Submodule.map (TensorProduct.lift (tensorToBilin T))
            (LinearMap.range ((A'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ (Fin 3 → ℂ))) ⊔
             LinearMap.range ((B'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ (Fin 3 → ℂ)))))
          ≤ 1 ∧
        Module.finrank ℂ
          (Submodule.map (TensorProduct.lift (tensorToBilin (swapBC T)))
            (LinearMap.range ((A'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ (Fin 3 → ℂ))) ⊔
             LinearMap.range ((C'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ (Fin 3 → ℂ)))))
          ≤ 1 ∧
        Module.finrank ℂ
          (Submodule.map (TensorProduct.lift (tensorToBilin (rotBCA T)))
            (LinearMap.range ((B'.dualAnnihilator).subtype.rTensor (Module.Dual ℂ (Fin 3 → ℂ))) ⊔
             LinearMap.range ((C'.dualAnnihilator).subtype.lTensor (Module.Dual ℂ (Fin 3 → ℂ)))))
          ≤ 1) := by
  dsimp only
  set T : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) :=
    pureTensor (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ)
      (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) +
    pureTensor (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ) (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ)
      (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ)
  have hbr : HasBorderRankLe 2 T :=
    ((hasTensorRankLe_pureTensor _ _ _).add (hasTensorRankLe_pureTensor _ _ _)).toHasBorderRankLe
  have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
  exact ⟨hbr, hasBorderRankLe_memSubspaceVariety hbr (by omega) (by omega) (by omega),
    lickteig_eq_5_1 (r := 1) (s := 1) hbr (by omega) (by omega),
    lickteig_eq_5_1_symmetric (r := 1) (s := 1) hbr (by omega) (by omega) (by omega)⟩

end NonVacuityWitnesses

end Papers.toc_v011a011
