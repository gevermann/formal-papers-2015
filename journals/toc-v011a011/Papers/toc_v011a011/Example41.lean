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

public import Papers.toc_v011a011.Example41Decomp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Combinatorics.Young.Kostka
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic

/-!
# Example 4.1: Exact kernel of $(M_{\langle 3, 3, l \rangle})_A^{\wedge 4}$

This module formalizes Example 4.1 of J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the
Border Rank of Matrix Multiplication* (Theory of Computing, 2015,
`doi:10.4086/toc.2015.v011a011`), proving that for $m = n = 3$ and $p = 4$, the single Lemma 4.2
summand $L^* \otimes S_{2,1,1} M \otimes S_{4,1} U$ of dimension $72 l$ is the entire kernel of
$(M_{\langle 3, 3, l \rangle})_A^{\wedge 4}$.

## Main results

* `Papers.toc_v011a011.example_4_1_finrank_ker_psi4_eq_72` and
  `Papers.toc_v011a011.example_4_1_finrank_ker_eq_72_mul_l`: exact kernel dimension $72$ for
  $\psi_4$ and $72 l$ for $(M_{\langle 3, 3, l \rangle})_A^{\wedge 4}$.
* `Papers.toc_v011a011.nonvacuity_lemma_4_2`: intended-domain joint non-vacuity witness for
  Lemma 4.2 and Example 4.1.
-/

public section

open scoped TensorProduct BigOperators DirectSum
open TauCeti

namespace Papers.toc_v011a011

section Example41

/-- Bi-weight of a basis vector `(S, u)` of `domRep 3 3 4` (`S : Finset (Fin 3 × Fin 3)` of size 4,
`u : Fin 3`). -/
def ex41RowWt (S : Finset (Fin 3 × Fin 3)) : Fin 3 → ℕ :=
  fun i ↦ (S.filter fun q ↦ q.1 = i).card

/-- Column bi-weight of `(S, u)` in `domRep 3 3 4`. -/
def ex41ColWt (S : Finset (Fin 3 × Fin 3)) (u : Fin 3) : Fin 3 → ℕ :=
  fun j ↦ (S.filter fun q ↦ q.2 = j).card + if u = j then 1 else 0

/-- If every basis vector `b idx` lies in bi-weight `(wt1 idx, wt2 idx)`, then the `(a, c)`
bi-weight space is the span of the basis vectors whose bi-weight matches `(a, c)`. -/
private theorem biWeightSpace_eq_span_of_basis {m n : ℕ} {ι V : Type*} [Finite ι]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) V)
    (b : Module.Basis ι ℂ V) (wt1 : ι → Fin m → ℤ) (wt2 : ι → Fin n → ℤ)
    (hwt : ∀ idx, b idx ∈ biWeightSpace ρ (wt1 idx) (wt2 idx))
    (a : Fin m → ℤ) (c : Fin n → ℤ) :
    biWeightSpace ρ a c = Submodule.span ℂ (b '' {idx | wt1 idx = a ∧ wt2 idx = c}) := by
  classical
  have := Fintype.ofFinite ι
  apply le_antisymm
  · intro w hw
    rw [← b.sum_repr w]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    by_cases hne : b.repr w idx = 0
    · rw [hne, zero_smul]; exact Submodule.zero_mem _
    · have hmatch : wt1 idx = a ∧ wt2 idx = c := by
        let coord : V →ₗ[ℂ] ℂ := (Finsupp.lapply idx).comp b.repr.toLinearMap
        have hcb : ∀ idx', coord (b idx') = if idx' = idx then 1 else 0 := fun idx' ↦ by
          simp [coord, Module.Basis.repr_self, Finsupp.single_apply]
        have h1 : ∀ s : Fin m → ℂˣ,
            ((weightChar ℂ (wt1 idx) s : ℂˣ) : ℂ) * b.repr w idx =
            ((weightChar ℂ a s : ℂˣ) : ℂ) * b.repr w idx := by
          intro s
          have hcoord := congrArg coord (((mem_biWeightSpace_iff _ _ _ _).mp hw).1 s)
          rw [coord.map_smul, smul_eq_mul] at hcoord
          change _ = _ * coord w
          rw [← hcoord]
          conv_rhs => rw [← b.sum_repr w]
          rw [map_sum, map_sum]
          have hact : ∀ idx' : ι,
              coord (ρ (diagGL s, 1) (b.repr w idx' • b idx')) =
                b.repr w idx' * ((weightChar ℂ (wt1 idx') s : ℂˣ) : ℂ) *
                  (if idx' = idx then 1 else 0) := fun idx' ↦ by
            rw [(ρ (diagGL s, 1)).map_smul, coord.map_smul,
              ((mem_biWeightSpace_iff _ _ _ _).mp (hwt idx')).1 s, coord.map_smul, hcb]
            simp only [smul_eq_mul]
            ring
          simp_rw [hact]
          rw [Finset.sum_eq_single idx]
          · simp; ring
          · intro idx' _ hne'; simp [hne']
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have h2 : ∀ t : Fin n → ℂˣ,
            ((weightChar ℂ (wt2 idx) t : ℂˣ) : ℂ) * b.repr w idx =
            ((weightChar ℂ c t : ℂˣ) : ℂ) * b.repr w idx := by
          intro t
          have hcoord := congrArg coord (((mem_biWeightSpace_iff _ _ _ _).mp hw).2 t)
          rw [coord.map_smul, smul_eq_mul] at hcoord
          change _ = _ * coord w
          rw [← hcoord]
          conv_rhs => rw [← b.sum_repr w]
          rw [map_sum, map_sum]
          have hact : ∀ idx' : ι,
              coord (ρ (1, diagGL t) (b.repr w idx' • b idx')) =
                b.repr w idx' * ((weightChar ℂ (wt2 idx') t : ℂˣ) : ℂ) *
                  (if idx' = idx then 1 else 0) := fun idx' ↦ by
            rw [(ρ (1, diagGL t)).map_smul, coord.map_smul,
              ((mem_biWeightSpace_iff _ _ _ _).mp (hwt idx')).2 t, coord.map_smul, hcb]
            simp only [smul_eq_mul]
            ring
          simp_rw [hact]
          rw [Finset.sum_eq_single idx]
          · simp; ring
          · intro idx' _ hne'; simp [hne']
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hchar1 : weightChar ℂ (wt1 idx) = weightChar ℂ a :=
          MonoidHom.ext fun s ↦ Units.ext (mul_right_cancel₀ hne (h1 s))
        have hchar2 : weightChar ℂ (wt2 idx) = weightChar ℂ c :=
          MonoidHom.ext fun t ↦ Units.ext (mul_right_cancel₀ hne (h2 t))
        exact ⟨weightChar_injective_of_algebraRat ℂ hchar1,
          weightChar_injective_of_algebraRat ℂ hchar2⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, hmatch, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨idx, ⟨ha, hc⟩, rfl⟩
    rw [← ha, ← hc]
    exact hwt idx

/-- Injectivity of the canonical direct-sum inclusion built from injective component maps on a
subset of summands. -/
private theorem directSum_toModule_lof_comp_injective {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module ℂ (W i)]
    (f : ∀ i : S, V i.1 →ₗ[ℂ] W i.1) (hf : ∀ i : S, Function.Injective (f i)) :
    Function.Injective
      (DirectSum.toModule ℂ S (⨁ i : ι, W i) fun i ↦
        (DirectSum.lof ℂ ι W i.1).comp (f i)) := by
  intro x y hxy
  ext k
  have h1 : (DirectSum.component ℂ ι W k.1)
      ((DirectSum.toModule ℂ S (⨁ i : ι, W i) fun i ↦
        (DirectSum.lof ℂ ι W i.1).comp (f i)) x) =
      (DirectSum.component ℂ ι W k.1)
      ((DirectSum.toModule ℂ S (⨁ i : ι, W i) fun i ↦
        (DirectSum.lof ℂ ι W i.1).comp (f i)) y) :=
    congrArg (DirectSum.component ℂ ι W k.1) hxy
  have hcomp : (DirectSum.component ℂ ι W k.1).comp
      (DirectSum.toModule ℂ S (⨁ i : ι, W i) fun i ↦
        (DirectSum.lof ℂ ι W i.1).comp (f i)) =
      (f k).comp (DirectSum.component ℂ S (fun i : S ↦ V i.1) k) :=
    DirectSum.linearMap_ext ℂ fun k' ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
      by_cases h : k' = k
      · subst h; rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
      · have hne : k'.1 ≠ k.1 := fun h' ↦ h (Subtype.ext h')
        rw [DirectSum.component.of, DirectSum.component.of]
        simp only [hne, h, ↓reduceDIte, LinearMap.map_zero]
  have hx := LinearMap.congr_fun hcomp x
  have hy := LinearMap.congr_fun hcomp y
  simp only [LinearMap.comp_apply] at hx hy
  rw [hx, hy] at h1
  exact hf k h1

/-- Tensor product of two injective `ℂ`-linear maps is injective. -/
private theorem tensorProduct_map_injective {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (f : V₁ →ₗ[ℂ] W₁) (g : V₂ →ₗ[ℂ] W₂)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨fL, hfL⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨gL, hgL⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  refine Function.LeftInverse.injective (g := TensorProduct.map fL gL) fun z ↦ ?_
  change (TensorProduct.map fL gL ∘ₗ TensorProduct.map f g) z = z
  rw [← TensorProduct.map_comp, hfL, hgL, TensorProduct.map_id, LinearMap.id_apply]

/-- Fast row-by-row count of pairs `(S, u)` with `S ⊆ Fin 3 × Fin 3`, row weight `a`, and column
weight `b`. -/
private def ex41RowCount (a b : Fin 3 → ℕ) : ℕ :=
  ∑ R0 ∈ Finset.powersetCard (a 0) (Finset.univ : Finset (Fin 3)),
  ∑ R1 ∈ Finset.powersetCard (a 1) (Finset.univ : Finset (Fin 3)),
  ∑ R2 ∈ Finset.powersetCard (a 2) (Finset.univ : Finset (Fin 3)),
  ∑ u : Fin 3,
    if (fun j : Fin 3 ↦ (if j ∈ R0 then 1 else 0) + (if j ∈ R1 then 1 else 0) +
        (if j ∈ R2 then 1 else 0) + (if u = j then 1 else 0)) = b
    then 1 else 0

/-- Cardinality of the matching pairs `(S, u)` with row weight `a` (`a 0 + a 1 + a 2 = 4`) and
column weight `b` equals `ex41RowCount a b`. -/
private theorem card_ex41_eq_rowCount (a b : Fin 3 → ℕ) (ha : a 0 + a 1 + a 2 = 4) :
    Nat.card {idx : Set.powersetCard (Fin 3 × Fin 3) 4 × Fin 3 |
      ex41RowWt idx.1.1 = a ∧ ex41ColWt idx.1.1 idx.2 = b} = ex41RowCount a b := by
  let toRows (S : Finset (Fin 3 × Fin 3)) (i : Fin 3) : Finset (Fin 3) :=
    (S.filter fun q ↦ q.1 = i).image Prod.snd
  let ofRows (R0 R1 R2 : Finset (Fin 3)) : Finset (Fin 3 × Fin 3) :=
    R0.image (0, ·) ∪ R1.image (1, ·) ∪ R2.image (2, ·)
  have hmem_toRows : ∀ S i j, j ∈ toRows S i ↔ (i, j) ∈ S := fun S i j ↦ by
    simp only [toRows, Finset.mem_image, Finset.mem_filter, Prod.exists]
    exact ⟨by rintro ⟨i', j', ⟨hS, rfl⟩, rfl⟩; exact hS, fun hS ↦ ⟨i, j, ⟨hS, rfl⟩, rfl⟩⟩
  have hcard_toRows : ∀ S i, (toRows S i).card = ex41RowWt S i := fun S i ↦ by
    dsimp only [toRows]
    rw [Finset.card_image_of_injOn, ex41RowWt]
    intro p hp q hq hpq
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
  have hmem_ofRows : ∀ R0 R1 R2 i j,
      (i, j) ∈ ofRows R0 R1 R2 ↔ (i = 0 ∧ j ∈ R0) ∨ (i = 1 ∧ j ∈ R1) ∨ (i = 2 ∧ j ∈ R2) :=
    fun R0 R1 R2 i j ↦ by
      simp only [ofRows, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ((⟨j', hj', rfl, rfl⟩ | ⟨j', hj', rfl, rfl⟩) | ⟨j', hj', rfl, rfl⟩)
        · exact Or.inl ⟨rfl, hj'⟩
        · exact Or.inr (Or.inl ⟨rfl, hj'⟩)
        · exact Or.inr (Or.inr ⟨rfl, hj'⟩)
      · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩)
        · exact Or.inl (Or.inl ⟨j, hj, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨j, hj, rfl, rfl⟩)
        · exact Or.inr ⟨j, hj, rfl, rfl⟩
  have hof_to : ∀ S, ofRows (toRows S 0) (toRows S 1) (toRows S 2) = S := fun S ↦ by
    ext ⟨i, j⟩
    rw [hmem_ofRows, hmem_toRows, hmem_toRows, hmem_toRows]
    fin_cases i <;> simp
  have hto_of0 : ∀ R0 R1 R2, toRows (ofRows R0 R1 R2) 0 = R0 := fun R0 R1 R2 ↦ by
    ext j; rw [hmem_toRows, hmem_ofRows]; simp
  have hto_of1 : ∀ R0 R1 R2, toRows (ofRows R0 R1 R2) 1 = R1 := fun R0 R1 R2 ↦ by
    ext j; rw [hmem_toRows, hmem_ofRows]; simp
  have hto_of2 : ∀ R0 R1 R2, toRows (ofRows R0 R1 R2) 2 = R2 := fun R0 R1 R2 ↦ by
    ext j; rw [hmem_toRows, hmem_ofRows]; simp
  have hcard_ofRows : ∀ R0 R1 R2, (ofRows R0 R1 R2).card = R0.card + R1.card + R2.card :=
    fun R0 R1 R2 ↦ by
      have hd01 : Disjoint (R0.image ((0 : Fin 3), ·)) (R1.image ((1 : Fin 3), ·)) :=
        Finset.disjoint_left.mpr fun p h0 h1 ↦ by
          rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
          exact absurd (congrArg Prod.fst h) (by simp)
      have hd012 : Disjoint (R0.image ((0 : Fin 3), ·) ∪ R1.image ((1 : Fin 3), ·))
          (R2.image ((2 : Fin 3), ·)) :=
        Finset.disjoint_left.mpr fun p h01 h2 ↦ by
          rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
          rcases Finset.mem_union.mp h01 with h0 | h1
          · rcases Finset.mem_image.mp h0 with ⟨_, _, h⟩
            exact absurd (congrArg Prod.fst h) (by simp)
          · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
            exact absurd (congrArg Prod.fst h) (by simp)
      dsimp only [ofRows]
      rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  have hcolWt_eq : ∀ S u j, ex41ColWt S u j =
      (if j ∈ toRows S 0 then 1 else 0) + (if j ∈ toRows S 1 then 1 else 0) +
      (if j ∈ toRows S 2 then 1 else 0) + (if u = j then 1 else 0) := fun S u j ↦ by
    rw [ex41ColWt]
    congr 1
    have hbij : (S.filter fun q ↦ q.2 = j).card =
        (Finset.univ.filter fun i : Fin 3 ↦ (i, j) ∈ S).card := by
      refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
        (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, by rw [← hq.2]; exact hq.1⟩
      · rw [Finset.mem_filter] at hq₁ hq₂
        exact Prod.ext h (hq₁.2.trans hq₂.2.symm)
      · rw [Finset.mem_filter] at hi
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨hi.2, rfl⟩, rfl⟩
    rw [hbij, Finset.card_filter, Fin.sum_univ_three]
    simp only [hmem_toRows]
  let G :=
    (Finset.powersetCard (a 0) (Finset.univ : Finset (Fin 3)) ×ˢ
      (Finset.powersetCard (a 1) (Finset.univ : Finset (Fin 3)) ×ˢ
        (Finset.powersetCard (a 2) (Finset.univ : Finset (Fin 3)) ×ˢ
          (Finset.univ : Finset (Fin 3))))).filter
      fun p ↦ (fun j : Fin 3 ↦ (if j ∈ p.1 then 1 else 0) + (if j ∈ p.2.1 then 1 else 0) +
        (if j ∈ p.2.2.1 then 1 else 0) + (if p.2.2.2 = j then 1 else 0)) = b
  have hmemG : ∀ R0 R1 R2 u, (R0, R1, R2, u) ∈ G ↔
      R0.card = a 0 ∧ R1.card = a 1 ∧ R2.card = a 2 ∧
        (fun j : Fin 3 ↦ (if j ∈ R0 then 1 else 0) + (if j ∈ R1 then 1 else 0) +
          (if j ∈ R2 then 1 else 0) + (if u = j then 1 else 0)) = b := fun R0 R1 R2 u ↦ by
    simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, Finset.mem_univ, true_and, and_true, and_assoc]
  let eqv : {idx : Set.powersetCard (Fin 3 × Fin 3) 4 × Fin 3 |
      ex41RowWt idx.1.1 = a ∧ ex41ColWt idx.1.1 idx.2 = b} ≃ G :=
    { toFun := fun x ↦
        ⟨(toRows x.1.1.1 0, toRows x.1.1.1 1, toRows x.1.1.1 2, x.1.2),
          (hmemG _ _ _ _).mpr
            ⟨by rw [hcard_toRows, x.2.1], by rw [hcard_toRows, x.2.1],
             by rw [hcard_toRows, x.2.1], by
               funext j; rw [← hcolWt_eq, x.2.2]⟩⟩
      invFun := fun y ↦
        let hy := (hmemG y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2).mp y.2
        ⟨(⟨ofRows y.1.1 y.1.2.1 y.1.2.2.1, by
            change (ofRows y.1.1 y.1.2.1 y.1.2.2.1).card = 4
            rw [hcard_ofRows, hy.1, hy.2.1, hy.2.2.1, ha]⟩, y.1.2.2.2),
          ⟨by funext i; rw [← hcard_toRows]; fin_cases i
              · simpa [hto_of0] using hy.1
              · simpa [hto_of1] using hy.2.1
              · simpa [hto_of2] using hy.2.2.1,
           by funext j; rw [hcolWt_eq, hto_of0, hto_of1, hto_of2]; exact congrFun hy.2.2.2 j⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext (Subtype.ext (hof_to x.1.1.1)) rfl)
      right_inv := fun y ↦ Subtype.ext (Prod.ext (hto_of0 _ _ _)
        (Prod.ext (hto_of1 _ _ _) (Prod.ext (hto_of2 _ _ _) rfl))) }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [G, ex41RowCount, Finset.card_filter, Finset.sum_product]

/-- Dimension of the bi-weight space `biWeightSpace (domRep 3 3 4) a b` equals `ex41RowCount a b`
whenever `a 0 + a 1 + a 2 = 4`. -/
private theorem finrank_biWeightSpace_domRep334 (a b : Fin 3 → ℕ) (ha : a 0 + a 1 + a 2 = 4) :
    Module.finrank ℂ (biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) =
      ex41RowCount a b := by
  classical
  let _ : LinearOrder (Fin 3 × Fin 3) :=
    LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  let bM := Pi.basisFun ℂ (Fin 3)
  let bU := Pi.basisFun ℂ (Fin 3)
  let bMU := bM.tensorProduct bU
  let bDom := (bMU.exteriorPower 4).tensorProduct bU
  have hwt_basis : ∀ idx : Set.powersetCard (Fin 3 × Fin 3) 4 × Fin 3,
      bDom idx ∈ biWeightSpace (domRep 3 3 4)
        (fun i ↦ (ex41RowWt idx.1.1 i : ℤ)) (fun j ↦ (ex41ColWt idx.1.1 idx.2 j : ℤ)) := by
    rintro ⟨S, u⟩
    rw [mem_biWeightSpace_iff]
    constructor
    · intro s
      simp only [bDom, Module.Basis.tensorProduct_apply, domRep_apply_tmul, map_one,
        one_apply_eq_self]
      have hf : ∀ q : Fin 3 × Fin 3,
          extTprod (stdRep ℂ 3) (stdRep ℂ 3) (diagGL s, 1) (bMU q) = (s q.1 : ℂ) • bMU q := by
        rintro ⟨i, j⟩
        simp only [bMU, bM, bU, Module.Basis.tensorProduct_apply, extTprod_apply_tmul, map_one,
          one_apply_eq_self, stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul']
      rw [bMU.map_exteriorPower_of_apply _ (fun q ↦ (s q.1 : ℂ)) hf 4 S,
        ← TensorProduct.smul_tmul']
      congr 1
      rw [weightChar_apply, torusCharacter_def]
      have hfib : (∏ q ∈ S.1, (s q.1 : ℂ)) =
          ∏ i : Fin 3, ∏ q ∈ S.1.filter (fun q ↦ q.1 = i), (s q.1 : ℂ) :=
        (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      rw [hfib]
      simp only [zpow_natCast]
      rw [← Units.coeHom_apply, map_prod]
      simp only [map_pow, Units.coeHom_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      trans ∏ _q ∈ S.1.filter (fun q ↦ q.1 = i), (s i : ℂ)
      · refine Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
      · simp [ex41RowWt]
    · intro t
      simp only [bDom, Module.Basis.tensorProduct_apply, domRep_apply_tmul]
      have hf : ∀ q : Fin 3 × Fin 3,
          extTprod (stdRep ℂ 3) (stdRep ℂ 3) (1, diagGL t) (bMU q) = (t q.2 : ℂ) • bMU q := by
        rintro ⟨i, j⟩
        simp only [bMU, bM, bU, Module.Basis.tensorProduct_apply, extTprod_apply_tmul, map_one,
          one_apply_eq_self, stdRep_diagGL_apply_basisFun, TensorProduct.tmul_smul]
      rw [bMU.map_exteriorPower_of_apply _ (fun q ↦ (t q.2 : ℂ)) hf 4 S,
        stdRep_diagGL_apply_basisFun, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_smul]
      congr 1
      rw [weightChar_apply, torusCharacter_def]
      have hfib : (∏ q ∈ S.1, (t q.2 : ℂ)) =
          ∏ j : Fin 3, ∏ q ∈ S.1.filter (fun q ↦ q.2 = j), (t q.2 : ℂ) :=
        (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      have hu_prod : (t u : ℂ) = ∏ j : Fin 3, (t j : ℂ) ^ (if u = j then 1 else 0) := by
        rw [Finset.prod_eq_single u _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
      rw [hfib, hu_prod, ← Finset.prod_mul_distrib]
      simp only [zpow_natCast]
      rw [← Units.coeHom_apply, map_prod]
      simp only [map_pow, Units.coeHom_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hinner : (∏ q ∈ S.1.filter (fun q ↦ q.2 = j), (t q.2 : ℂ)) =
          (t j : ℂ) ^ (S.1.filter (fun q ↦ q.2 = j)).card := by
        trans ∏ _q ∈ S.1.filter (fun q ↦ q.2 = j), (t j : ℂ)
        · refine Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
        · simp
      rw [hinner, ← pow_add, ex41ColWt]
  let matching : Set (Set.powersetCard (Fin 3 × Fin 3) 4 × Fin 3) :=
    {idx | ex41RowWt idx.1.1 = a ∧ ex41ColWt idx.1.1 idx.2 = b}
  have hmatch_eq : {idx : Set.powersetCard (Fin 3 × Fin 3) 4 × Fin 3 |
      (fun i ↦ (ex41RowWt idx.1.1 i : ℤ)) = (fun i ↦ (a i : ℤ)) ∧
      (fun j ↦ (ex41ColWt idx.1.1 idx.2 j : ℤ)) = (fun j ↦ (b j : ℤ))} = matching := by
    ext idx
    simp only [Set.mem_ofPred_eq, matching]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨funext fun i ↦ Int.ofNat.inj (congrFun h1 i),
        funext fun j ↦ Int.ofNat.inj (congrFun h2 j)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
  have hspan : biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ)) =
      Submodule.span ℂ (bDom '' matching) := by
    rw [← hmatch_eq]
    exact biWeightSpace_eq_span_of_basis (domRep 3 3 4) bDom
      (fun idx i ↦ (ex41RowWt idx.1.1 i : ℤ))
      (fun idx j ↦ (ex41ColWt idx.1.1 idx.2 j : ℤ)) hwt_basis _ _
  rw [hspan]
  have hli : LinearIndependent ℂ (fun x : matching ↦ bDom x.1) :=
    bDom.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg_eq : bDom '' matching = Set.range (fun x : matching ↦ bDom x.1) := by ext x; simp
  rw [himg_eq, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card]
  exact card_ex41_eq_rowCount a b ha

/-- Lower-triangular rank lower bound on a bi-weight space of `psiRepMap 3 3 4`:
given `k` domain vectors `(cols m).1, (cols m).2` in bi-weight `(a, b)` and `k` codomain test
functionals `(rows m).1, (rows m).2` whose pairing matrix is lower-triangular with permutation-
matrix diagonal entries, the image of `biWeightSpace (domRep 3 3 4) a b` under `psiRepMap 3 3 4`
has dimension at least `k`. -/
private theorem finrank_psiRepMap_biWeightSpace_ge {k : ℕ} (a b : Fin 3 → ℕ)
    (cols : Fin k → (Fin 4 → Fin 3 × Fin 3) × Fin 3)
    (rows : Fin k → Fin 3 × (Fin 5 → Fin 3 × Fin 3))
    (hcols_wt : ∀ m : Fin k,
      Function.Injective (cols m).1 ∧
      ex41RowWt (Finset.univ.image (cols m).1) = a ∧
      ex41ColWt (Finset.univ.image (cols m).1) (cols m).2 = b)
    (hrows_inj : ∀ m : Fin k, Function.Injective (rows m).2)
    (hdiag : ∀ m : Fin k,
      Finset.univ.image (Fin.snoc (cols m).1 ((rows m).1, (cols m).2)) =
        Finset.univ.image (rows m).2)
    (hupper : ∀ m j : Fin k, m < j →
      Finset.univ.image (Fin.snoc (cols j).1 ((rows m).1, (cols j).2)) ≠
        Finset.univ.image (rows m).2) :
    k ≤ Module.finrank ℂ
      ((biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))).map
        (psiRepMap 3 3 4)) := by
  classical
  let bM := Pi.basisFun ℂ (Fin 3)
  let bU := Pi.basisFun ℂ (Fin 3)
  let bMU := bM.tensorProduct bU
  let v : Fin k → ⋀[ℂ]^4 ((Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) ⊗[ℂ] (Fin 3 → ℂ) :=
    fun m ↦ exteriorPower.ιMulti ℂ 4 (fun t ↦ bMU ((cols m).1 t)) ⊗ₜ[ℂ] bU (cols m).2
  let f : Fin k → Module.Dual ℂ
      (Module.Dual ℂ (Fin 3 → ℂ) ⊗[ℂ] ⋀[ℂ]^5 ((Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ))) :=
    fun m ↦ TensorProduct.dualDistrib ℂ _ _
      (LinearMap.applyₗ (R := ℂ) (bM (rows m).1) ⊗ₜ[ℂ]
        exteriorPower.pairingDual ℂ _ 5
          (exteriorPower.ιMulti ℂ 5 (fun t ↦ bMU.dualBasis ((rows m).2 t))))
  have hv_mem : ∀ m : Fin k,
      v m ∈ biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ)) := by
    intro m
    obtain ⟨hinj, hrow, hcol⟩ := hcols_wt m
    rw [mem_biWeightSpace_iff]
    constructor
    · intro s
      simp only [v, domRep_apply_tmul, map_one, one_apply_eq_self, exteriorPower.map_apply_ιMulti]
      have hf : ∀ q : Fin 3 × Fin 3,
          extTprod (stdRep ℂ 3) (stdRep ℂ 3) (diagGL s, 1) (bMU q) = (s q.1 : ℂ) • bMU q := by
        rintro ⟨i, j⟩
        simp only [bMU, bM, bU, Module.Basis.tensorProduct_apply, extTprod_apply_tmul, map_one,
          one_apply_eq_self, stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul']
      have hcomp : (extTprod (stdRep ℂ 3) (stdRep ℂ 3) (diagGL s, 1)) ∘
          (fun t ↦ bMU ((cols m).1 t)) = fun t ↦ (s ((cols m).1 t).1 : ℂ) • bMU ((cols m).1 t) :=
        funext fun t ↦ hf ((cols m).1 t)
      rw [hcomp, AlternatingMap.map_smul_univ, ← TensorProduct.smul_tmul']
      congr 1
      rw [weightChar_apply, torusCharacter_def,
        ← Finset.prod_image (f := fun q : Fin 3 × Fin 3 ↦ (s q.1 : ℂ))
          (fun _ _ _ _ h ↦ hinj h), ← hrow]
      have hfib : (∏ q ∈ Finset.univ.image (cols m).1, (s q.1 : ℂ)) =
          ∏ i : Fin 3, ∏ q ∈ (Finset.univ.image (cols m).1).filter (fun q ↦ q.1 = i), (s q.1 : ℂ) :=
        (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      rw [hfib]
      simp only [zpow_natCast]
      rw [← Units.coeHom_apply, map_prod]
      simp only [map_pow, Units.coeHom_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      trans ∏ _q ∈ (Finset.univ.image (cols m).1).filter (fun q ↦ q.1 = i), (s i : ℂ)
      · refine Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
      · simp [ex41RowWt]
    · intro t
      simp only [v, domRep_apply_tmul, exteriorPower.map_apply_ιMulti]
      have hf : ∀ q : Fin 3 × Fin 3,
          extTprod (stdRep ℂ 3) (stdRep ℂ 3) (1, diagGL t) (bMU q) = (t q.2 : ℂ) • bMU q := by
        rintro ⟨i, j⟩
        simp only [bMU, bM, bU, Module.Basis.tensorProduct_apply, extTprod_apply_tmul, map_one,
          one_apply_eq_self, stdRep_diagGL_apply_basisFun, TensorProduct.tmul_smul]
      have hcomp : (extTprod (stdRep ℂ 3) (stdRep ℂ 3) (1, diagGL t)) ∘
          (fun r ↦ bMU ((cols m).1 r)) = fun r ↦ (t ((cols m).1 r).2 : ℂ) • bMU ((cols m).1 r) :=
        funext fun r ↦ hf ((cols m).1 r)
      rw [hcomp, AlternatingMap.map_smul_univ, show stdRep ℂ 3 (diagGL t) (bU (cols m).2) =
          (t (cols m).2 : ℂ) • bU (cols m).2 from stdRep_diagGL_apply_basisFun t (cols m).2,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
      congr 1
      rw [weightChar_apply, torusCharacter_def,
        ← Finset.prod_image (f := fun q : Fin 3 × Fin 3 ↦ (t q.2 : ℂ))
          (fun _ _ _ _ h ↦ hinj h), ← hcol]
      have hfib : (∏ q ∈ Finset.univ.image (cols m).1, (t q.2 : ℂ)) =
          ∏ j : Fin 3, ∏ q ∈ (Finset.univ.image (cols m).1).filter (fun q ↦ q.2 = j), (t q.2 : ℂ) :=
        (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      have hu_prod : (t (cols m).2 : ℂ) =
          ∏ j : Fin 3, (t j : ℂ) ^ (if (cols m).2 = j then 1 else 0) := by
        rw [Finset.prod_eq_single (cols m).2 _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
      rw [hfib, hu_prod, ← Finset.prod_mul_distrib]
      simp only [zpow_natCast]
      rw [← Units.coeHom_apply, map_prod]
      simp only [map_pow, Units.coeHom_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hinner : (∏ q ∈ (Finset.univ.image (cols m).1).filter (fun q ↦ q.2 = j), (t q.2 : ℂ)) =
          (t j : ℂ) ^ ((Finset.univ.image (cols m).1).filter (fun q ↦ q.2 = j)).card := by
        trans ∏ _q ∈ (Finset.univ.image (cols m).1).filter (fun q ↦ q.2 = j), (t j : ℂ)
        · refine Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
        · simp
      rw [hinner, ← pow_add, ex41ColWt]
  let snocCol (m j : Fin k) : Fin 5 → Fin 3 × Fin 3 :=
    Fin.snoc (α := fun _ : Fin 5 ↦ Fin 3 × Fin 3) (cols j).1 ((rows m).1, (cols j).2)
  have hpair_eq : ∀ m j : Fin k,
      f m (psiRepMap 3 3 4 (v j)) =
        (Matrix.of fun r_idx c_idx : Fin 5 ↦
          if (rows m).2 r_idx = snocCol m j c_idx then (1 : ℂ) else 0).det := by
    intro m j
    simp only [f, v, bM, psiRepMap_tmul, map_sum, TensorProduct.dualDistrib_apply,
      LinearMap.applyₗ_apply_apply, Module.Basis.dualBasis_apply_self, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (rows m).1 _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · simp only [ite_true, wedgeRight_ιMulti]
      have hsnoc : Fin.snoc (α := fun _ : Fin 5 ↦ (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ))
          (fun t : Fin 4 ↦ bMU ((cols j).1 t))
          (Pi.basisFun ℂ (Fin 3) (rows m).1 ⊗ₜ[ℂ] bU (cols j).2) =
          fun c_idx : Fin 5 ↦ bMU (snocCol m j c_idx) := by
        funext c_idx
        refine Fin.lastCases ?_ (fun t ↦ ?_) c_idx <;> simp [bMU, bM, bU, snocCol, Fin.snoc]
      rw [hsnoc, exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
      congr 1
      ext r_idx c_idx
      simp [Finsupp.single_apply, eq_comm]
    · intro i _ hi; simp [Ne.symm hi]
  have hupper_zero : ∀ m j : Fin k, m < j → f m (psiRepMap 3 3 4 (v j)) = 0 := by
    intro m j hmj
    rw [hpair_eq]
    have hneq : Finset.univ.image (snocCol m j) ≠ Finset.univ.image (rows m).2 := hupper m j hmj
    have hcard_r : (Finset.univ.image (rows m).2).card = 5 := by
      rw [Finset.card_image_of_injective _ (hrows_inj m), Finset.card_fin]
    have hcard_s : (Finset.univ.image (snocCol m j)).card ≤ 5 :=
      Finset.card_image_le.trans (by simp)
    have hnot_sub : ¬ Finset.univ.image (rows m).2 ⊆ Finset.univ.image (snocCol m j) :=
      fun hsub ↦ hneq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨q, hqr, hqs⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨r_idx, _, rfl⟩ := Finset.mem_image.mp hqr
    refine Matrix.det_eq_zero_of_row_eq_zero r_idx fun c_idx ↦ ?_
    have hne : (rows m).2 r_idx ≠ snocCol m j c_idx := fun h ↦
      hqs (Finset.mem_image.mpr ⟨c_idx, Finset.mem_univ _, h.symm⟩)
    simp [hne]
  have hdiag_ne : ∀ m : Fin k, f m (psiRepMap 3 3 4 (v m)) ≠ 0 := by
    intro m
    rw [hpair_eq]
    have himg : Finset.univ.image (snocCol m m) = Finset.univ.image (rows m).2 := hdiag m
    have hcard_r : (Finset.univ.image (rows m).2).card = 5 := by
      rw [Finset.card_image_of_injective _ (hrows_inj m), Finset.card_fin]
    have hs_inj : Function.Injective (snocCol m m) := by
      intro a b hab
      exact Finset.card_image_iff.mp (by rw [himg, hcard_r, Finset.card_fin])
        (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hex : ∀ r_idx : Fin 5, ∃ c_idx : Fin 5, snocCol m m c_idx = (rows m).2 r_idx := by
      intro r_idx
      have hmem : (rows m).2 r_idx ∈ Finset.univ.image (snocCol m m) := by
        rw [himg]; exact Finset.mem_image.mpr ⟨r_idx, Finset.mem_univ _, rfl⟩
      obtain ⟨c_idx, _, hc⟩ := Finset.mem_image.mp hmem
      exact ⟨c_idx, hc⟩
    choose σfun hσfun using hex
    have hσ_inj : Function.Injective σfun := fun a₁ a₂ h ↦
      hrows_inj m (by rw [← hσfun a₁, ← hσfun a₂, h])
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective σfun
      (Finite.injective_iff_bijective.mp hσ_inj)
    have hmat : (Matrix.of fun r_idx c_idx : Fin 5 ↦
        if (rows m).2 r_idx = snocCol m m c_idx then (1 : ℂ) else 0) =
        Matrix.submatrix (1 : Matrix (Fin 5) (Fin 5) ℂ) σ id := by
      ext r_idx c_idx
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [← hσfun r_idx]
      have hiff : snocCol m m (σfun r_idx) = snocCol m m c_idx ↔ σfun r_idx = c_idx :=
        hs_inj.eq_iff
      simp only [hiff]
      rfl
    rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
    exact Int.cast_ne_zero.mpr (Units.ne_zero _)
  have hli : LinearIndependent ℂ (fun m : Fin k ↦ psiRepMap 3 3 4 (v m)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hind : ∀ n : ℕ, ∀ m : Fin k, m.val < n → c m = 0 := by
      intro n
      induction n with
      | zero => intro m hm; omega
      | succ n ih =>
        intro m hm
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | heq
        · exact ih m hlt
        · have h0 := congrArg (f m) hc
          rw [map_sum, map_zero] at h0
          have hrest : ∀ j : Fin k, j ≠ m → c j * f m (psiRepMap 3 3 4 (v j)) = 0 := by
            intro j hjm
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjm) with hlt | hgt
            · rw [ih j (by omega), zero_mul]
            · rw [hupper_zero m j hgt, mul_zero]
          simp only [map_smul, smul_eq_mul] at h0
          rw [Finset.sum_eq_single m (fun j _ hjm ↦ hrest j hjm)
            (fun h ↦ (h (Finset.mem_univ _)).elim)] at h0
          exact (mul_eq_zero.mp h0).resolve_right (hdiag_ne m)
    intro m
    exact hind k m m.isLt
  have hle_span : Submodule.span ℂ (Set.range fun m : Fin k ↦ psiRepMap 3 3 4 (v m)) ≤
      (biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))).map
        (psiRepMap 3 3 4) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact ⟨v m, hv_mem m, rfl⟩
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fun m : Fin k ↦ psiRepMap 3 3 4 (v m))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℂ
          ((biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))).map
            (psiRepMap 3 3 4)) := Submodule.finrank_mono hle_span

/-- Bi-weight space lower bound for the kernel of `psiRepMap 3 3 4` from any subset `S` of
`ex41Summand` summands whose images under `e.symm` lie in `ker (psiRepMap 3 3 4)`. -/
private theorem ex41_ker_biWeightSpace_ge
    (e : (domRep 3 3 4).Equiv (Representation.directSum ex41Summand))
    (S : Finset (Fin 7))
    (hS : ∀ k ∈ S, ∀ v, psiRepMap 3 3 4 (e.symm (DirectSum.lof ℂ (Fin 7) _ k v)) = 0)
    (a b : Fin 3 → ℕ) :
    (∑ k ∈ S,
      Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k).1) (fun i ↦ (a i : ℤ))) *
      Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k).2) (fun j ↦ (b j : ℤ)))) ≤
    Module.finrank ℂ
      ↥(LinearMap.ker (psiRepMap 3 3 4) ⊓
        biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) := by
  classical
  let injMap : (⨁ k : S,
      (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k.1).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k.1).1) (fun i ↦ (a i : ℤ))) ⊗[ℂ]
      (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k.1).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k.1).2) (fun j ↦ (b j : ℤ)))) →ₗ[ℂ]
      (⨁ k : Fin 7,
        (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule) :=
    DirectSum.toModule ℂ _ _ fun k ↦
      (DirectSum.lof ℂ (Fin 7) _ k.1).comp
        (TensorProduct.map (Submodule.subtype _) (Submodule.subtype _))
  have hinjMap_inj : Function.Injective injMap :=
    directSum_toModule_lof_comp_injective
      (V := fun k ↦
        (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).1) (fun i ↦ (a i : ℤ))) ⊗[ℂ]
        (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).2) (fun j ↦ (b j : ℤ))))
      (W := fun k ↦
        (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule)
      (fun _ ↦ TensorProduct.map (Submodule.subtype _) (Submodule.subtype _))
      (fun _ ↦ tensorProduct_map_injective _ _ Subtype.val_injective Subtype.val_injective)
  let φ := (psiRepMap 3 3 4).comp e.symm.toLinearEquiv.toLinearMap
  have hrange_ker : ∀ x, φ (injMap x) = 0 := by
    intro x
    refine DirectSum.induction_on x (by rw [map_zero, map_zero]) (fun k v ↦ ?_)
      (fun u₁ u₂ hu₁ hu₂ ↦ by rw [map_add, map_add, hu₁, hu₂, add_zero])
    rw [← DirectSum.lof_eq_of ℂ]
    simp only [injMap, DirectSum.toModule_lof, LinearMap.comp_apply]
    exact hS k.1 k.2 _
  have hrange_bw : ∀ x, injMap x ∈
      biWeightSpace (Representation.directSum ex41Summand)
        (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ)) := by
    intro x
    refine DirectSum.induction_on x (by rw [LinearMap.map_zero]; exact Submodule.zero_mem _)
      (fun k v ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ by
        rw [LinearMap.map_add]; exact Submodule.add_mem _ hu₁ hu₂)
    rw [← DirectSum.lof_eq_of ℂ]
    simp only [injMap, DirectSum.toModule_lof, LinearMap.comp_apply]
    refine TensorProduct.inductionOn v (fun v₁ v₂ ↦ ?_)
      (fun w₁ w₂ hw₁ hw₂ ↦ by
        rw [LinearMap.map_add, LinearMap.map_add]; exact Submodule.add_mem _ hw₁ hw₂)
    rw [TensorProduct.map_tmul, Submodule.coe_subtype, Submodule.coe_subtype, mem_biWeightSpace_iff]
    constructor
    · intro s
      rw [Representation.directSum_apply, DirectSum.lmap_lof, ← LinearMap.map_smul]
      congr 1
      rw [ex41Summand_apply_tmul]
      simp only [map_one, one_apply_eq_self, apply_of_mem_weightSpace v₁.2 s,
        TensorProduct.smul_tmul']
    · intro t
      rw [Representation.directSum_apply, DirectSum.lmap_lof, ← LinearMap.map_smul]
      congr 1
      rw [ex41Summand_apply_tmul]
      simp only [map_one, one_apply_eq_self, apply_of_mem_weightSpace v₂.2 t,
        TensorProduct.tmul_smul]
  let eF := DirectSum.linearEquivFunOnFintype ℂ S
    (fun k : S ↦
      (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k.1).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k.1).1) (fun i ↦ (a i : ℤ))) ⊗[ℂ]
      (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k.1).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k.1).2) (fun j ↦ (b j : ℤ))))
  let injPi := e.symm.toLinearEquiv.toLinearMap.comp (injMap.comp eF.symm.toLinearMap)
  have hinjPi_inj : Function.Injective injPi :=
    e.symm.injective.comp (hinjMap_inj.comp eF.symm.injective)
  have hrange_pi_le : LinearMap.range injPi ≤
      LinearMap.ker (psiRepMap 3 3 4) ⊓
        biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ)) := by
    rintro _ ⟨f, rfl⟩
    refine ⟨hrange_ker (eF.symm f), ?_⟩
    exact map_biWeightSpace_le e.symm.toIntertwiningMap
      (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ)) ⟨injMap (eF.symm f), hrange_bw (eF.symm f), rfl⟩
  have hfin := (LinearMap.finrank_range_of_inj hinjPi_inj).symm.trans_le
    (Submodule.finrank_mono hrange_pi_le)
  have hpi_fin : Module.finrank ℂ (∀ k : S,
      (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k.1).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k.1).1) (fun i ↦ (a i : ℤ))) ⊗[ℂ]
      (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k.1).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k.1).2) (fun j ↦ (b j : ℤ)))) =
      ∑ k ∈ S,
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).2) (fun j ↦ (b j : ℤ))) := by
    rw [Module.finrank_pi_fintype,
      Finset.sum_coe_sort S (fun k ↦ Module.finrank ℂ
        ((weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).1) (fun i ↦ (a i : ℤ))) ⊗[ℂ]
        (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).2) (fun j ↦ (b j : ℤ)))))]
    refine Finset.sum_congr rfl fun k _ ↦ Module.finrank_tensorProduct
  rwa [hpi_fin] at hfin

/-- Rank-nullity bound on a subspace `W`: if `r ≤ finrank (W.map f)`, then
`finrank (ker f ⊓ W) + r ≤ finrank W`. -/
private theorem finrank_ker_inf_add_le_of_le_finrank_map {V U : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U]
    (f : V →ₗ[ℂ] U) (W : Submodule ℂ V) {r : ℕ}
    (hr : r ≤ Module.finrank ℂ (W.map f)) :
    Module.finrank ℂ ↥(LinearMap.ker f ⊓ W) + r ≤ Module.finrank ℂ W := by
  let fW := f.domRestrict W
  have hrn := LinearMap.finrank_range_add_finrank_ker fW
  have hran : LinearMap.range fW = W.map f := by ext y; simp [fW]
  have hker : (LinearMap.ker fW).map W.subtype = LinearMap.ker f ⊓ W := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, fW, LinearMap.domRestrict_apply]
    exact ⟨by rintro ⟨⟨y, hyW⟩, hy0, rfl⟩; exact ⟨hy0, hyW⟩,
      fun ⟨hx0, hxW⟩ ↦ ⟨⟨x, hxW⟩, hx0, rfl⟩⟩
  rw [hran, (Submodule.equivMapOfInjective W.subtype Subtype.val_injective _).finrank_eq,
    hker] at hrn
  omega

/-- Highest-weight space of a nonzero Weyl module has positive dimension. -/
private theorem finrank_weightSpace_weightOfShape_pos {n : ℕ} {μ : YoungDiagram}
    (h : μ.colLen 0 ≤ n) :
    0 < Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ n μ).toSubmodule)
      (weylRepOfShape ℂ n μ) (weightOfShape n μ).1) :=
  Nat.pos_of_ne_zero fun h0 ↦
    weightSpace_weylRepOfShape_weightOfShape_ne_bot h (Submodule.finrank_eq_zero.mp h0)

/-- Construct a `BoundedSSYT 3 yd41` with entries `0` on `(0,0),(0,1),(0,2)`, `a` on `(0,3)`, and
`b` on `(1,0)`. -/
private def mkYd41SSYT (a b : ℕ) (hb : 0 < b) (ha3 : a < 3) (hb3 : b < 3) :
    BoundedSSYT 3 yd41 :=
  ⟨{ entry := fun i j ↦ if i = 0 ∧ j = 3 then a else if i = 1 ∧ j = 0 then b else 0
     row_weak' := fun {i j₁ j₂} hj hmem ↦ by
       rcases (mem_yd41_iff i j₂).mp hmem with ⟨rfl, hj2⟩ | ⟨rfl, rfl⟩
       · simp only [true_and, Nat.zero_ne_one, false_and, ↓reduceIte]
         split_ifs <;> omega
       · simp only [Nat.one_ne_zero, false_and, ↓reduceIte]
         omega
     col_strict' := fun {i₁ i₂ j} hi hmem ↦ by
       rcases (mem_yd41_iff i₂ j).mp hmem with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
       · omega
       · have hi1 : i₁ = 0 := by omega
         subst hi1; simp [hb]
     zeros' := fun {i j} hnot ↦ by
       split_ifs with h1 h2
       · exfalso; apply hnot; rcases h1 with ⟨rfl, rfl⟩; exact (mem_yd41_iff 0 3).mpr (by omega)
       · exfalso; apply hnot; rcases h2 with ⟨rfl, rfl⟩; exact (mem_yd41_iff 1 0).mpr (by omega)
       · rfl },
    fun i j _ ↦ by
      change (if i = 0 ∧ j = 3 then a else if i = 1 ∧ j = 0 then b else 0) < 3
      split_ifs <;> omega⟩

/-- The `(3, 2, 0)` weight space of `weylRepOfShape ℂ 3 yd41` has dimension at least `1`. -/
private theorem ex41_yd41_320_pos :
    1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 yd41).toSubmodule)
      (weylRepOfShape ℂ 3 yd41) (fun j ↦ ((![3, 2, 0] : Fin 3 → ℕ) j : ℤ))) := by
  classical
  let T0 : BoundedSSYT 3 yd41 := mkYd41SSYT 1 1 (by omega) (by omega) (by omega)
  have hT0_wt : ⇑(BoundedSSYT.weight T0) = ![3, 2, 0] := by
    funext j
    rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, yd41_cells]
    fin_cases j <;> decide
  rw [finrank_weightSpace_weylRepOfShape 3 yd41 ![3, 2, 0] (by rw [yd41_card]; decide)]
  exact Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨⟨T0, hT0_wt⟩⟩, inferInstance⟩)

/-- The `(3, 1, 1)` weight space of `weylRepOfShape ℂ 3 yd41` has dimension at least `2`. -/
private theorem ex41_yd41_311_ge_two :
    2 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 yd41).toSubmodule)
      (weylRepOfShape ℂ 3 yd41) (fun j ↦ ((![3, 1, 1] : Fin 3 → ℕ) j : ℤ))) := by
  classical
  let T1 : BoundedSSYT 3 yd41 := mkYd41SSYT 1 2 (by omega) (by omega) (by omega)
  let T2 : BoundedSSYT 3 yd41 := mkYd41SSYT 2 1 (by omega) (by omega) (by omega)
  have hT1_wt : ⇑(BoundedSSYT.weight T1) = ![3, 1, 1] := by
    funext j
    rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, yd41_cells]
    fin_cases j <;> decide
  have hT2_wt : ⇑(BoundedSSYT.weight T2) = ![3, 1, 1] := by
    funext j
    rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, yd41_cells]
    fin_cases j <;> decide
  have hT12_ne :
      (⟨T1, hT1_wt⟩ : {T : BoundedSSYT 3 yd41 // ⇑(BoundedSSYT.weight T) = ![3, 1, 1]}) ≠
      ⟨T2, hT2_wt⟩ := by
    intro h
    have h03 : T1.1.entry 0 3 = T2.1.entry 0 3 :=
      congrArg (fun x : {T : BoundedSSYT 3 yd41 // _} ↦ x.1.1.entry 0 3) h
    change (1 : ℕ) = 2 at h03
    omega
  rw [finrank_weightSpace_weylRepOfShape 3 yd41 ![3, 1, 1] (by rw [yd41_card]; decide),
    Nat.card_eq_fintype_card]
  have hcard : ({⟨T1, hT1_wt⟩, ⟨T2, hT2_wt⟩} :
      Finset {T : BoundedSSYT 3 yd41 // ⇑(BoundedSSYT.weight T) = ![3, 1, 1]}).card ≤
      Fintype.card {T : BoundedSSYT 3 yd41 // ⇑(BoundedSSYT.weight T) = ![3, 1, 1]} :=
    Finset.card_le_univ _
  rwa [Finset.card_pair hT12_ne] at hcard

private theorem ex41_dim_310_311 :
    Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
      (fun i ↦ ((![3, 1, 0] : Fin 3 → ℕ) i : ℤ))
      (fun j ↦ ((![3, 1, 1] : Fin 3 → ℕ) j : ℤ))) = 1 := by
  rw [finrank_biWeightSpace_domRep334 _ _ (by decide)]; decide

private theorem ex41_dim_310_221 :
    Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
      (fun i ↦ ((![3, 1, 0] : Fin 3 → ℕ) i : ℤ))
      (fun j ↦ ((![2, 2, 1] : Fin 3 → ℕ) j : ℤ))) = 2 := by
  rw [finrank_biWeightSpace_domRep334 _ _ (by decide)]; decide

private theorem ex41_dim_220_320 :
    Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
      (fun i ↦ ((![2, 2, 0] : Fin 3 → ℕ) i : ℤ))
      (fun j ↦ ((![3, 2, 0] : Fin 3 → ℕ) j : ℤ))) = 1 := by
  rw [finrank_biWeightSpace_domRep334 _ _ (by decide)]; decide

private theorem ex41_dim_220_221 :
    Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
      (fun i ↦ ((![2, 2, 0] : Fin 3 → ℕ) i : ℤ))
      (fun j ↦ ((![2, 2, 1] : Fin 3 → ℕ) j : ℤ))) = 5 := by
  rw [finrank_biWeightSpace_domRep334 _ _ (by decide)]; decide

private theorem ex41_dim_211_320 :
    Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
      (fun i ↦ ((![2, 1, 1] : Fin 3 → ℕ) i : ℤ))
      (fun j ↦ ((![3, 2, 0] : Fin 3 → ℕ) j : ℤ))) = 3 := by
  rw [finrank_biWeightSpace_domRep334 _ _ (by decide)]; decide

private theorem ex41_dim_211_311 :
    Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
      (fun i ↦ ((![2, 1, 1] : Fin 3 → ℕ) i : ℤ))
      (fun j ↦ ((![3, 1, 1] : Fin 3 → ℕ) j : ℤ))) = 7 := by
  rw [finrank_biWeightSpace_domRep334 _ _ (by decide)]; decide

private theorem ex41_rank_220_221 :
    5 ≤ Module.finrank ℂ
      ((biWeightSpace (domRep 3 3 4)
        (fun i ↦ ((![2, 2, 0] : Fin 3 → ℕ) i : ℤ))
        (fun j ↦ ((![2, 2, 1] : Fin 3 → ℕ) j : ℤ))).map (psiRepMap 3 3 4)) :=
  finrank_psiRepMap_biWeightSpace_ge (k := 5) ![2, 2, 0] ![2, 2, 1]
    ![(![(0, 0), (0, 1), (1, 0), (1, 1)], 2),
      (![(0, 0), (0, 1), (1, 0), (1, 2)], 1),
      (![(0, 0), (0, 2), (1, 0), (1, 1)], 1),
      (![(0, 0), (0, 1), (1, 1), (1, 2)], 0),
      (![(0, 1), (0, 2), (1, 0), (1, 1)], 0)]
    ![(2, ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]),
      (2, ![(0, 0), (0, 1), (1, 0), (1, 2), (2, 1)]),
      (2, ![(0, 0), (0, 2), (1, 0), (1, 1), (2, 1)]),
      (1, ![(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]),
      (0, ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)])]
    (by decide) (by decide) (by decide) (by decide)

private theorem ex41_rank_211_311 :
    5 ≤ Module.finrank ℂ
      ((biWeightSpace (domRep 3 3 4)
        (fun i ↦ ((![2, 1, 1] : Fin 3 → ℕ) i : ℤ))
        (fun j ↦ ((![3, 1, 1] : Fin 3 → ℕ) j : ℤ))).map (psiRepMap 3 3 4)) :=
  finrank_psiRepMap_biWeightSpace_ge (k := 5) ![2, 1, 1] ![3, 1, 1]
    ![(![(0, 0), (0, 2), (1, 0), (2, 0)], 1),
      (![(0, 0), (0, 1), (1, 0), (2, 0)], 2),
      (![(0, 0), (0, 1), (1, 0), (2, 2)], 0),
      (![(0, 0), (0, 1), (1, 2), (2, 0)], 0),
      (![(0, 0), (0, 2), (1, 0), (2, 1)], 0)]
    ![(1, ![(0, 0), (0, 2), (1, 0), (1, 1), (2, 0)]),
      (0, ![(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]),
      (2, ![(0, 0), (0, 1), (1, 0), (2, 0), (2, 2)]),
      (1, ![(0, 0), (0, 1), (1, 0), (1, 2), (2, 0)]),
      (2, ![(0, 0), (0, 2), (1, 0), (2, 0), (2, 1)])]
    (by decide) (by decide) (by decide) (by decide)

/-- **Example 4.1 (exact kernel dimension of $\psi_4$ for $m = n = 3$)**:
$\dim \ker \psi_4 = 72$. -/
theorem example_4_1_finrank_ker_psi4_eq_72 :
    Module.finrank ℂ (LinearMap.ker (psiRepMap 3 3 4)) = 72 := by
  classical
  obtain ⟨e⟩ := example_4_1_dom_decomp
  have hR_birat : IsBiRationalRep (Representation.directSum ex41Summand) :=
    IsBiRationalRep.directSum fun k ↦
      IsBiRationalRep.extTprod_isBiRational
        (isPolynomialRep_weylRepOfShape 3 _).isRationalRep
        (isPolynomialRep_weylRepOfShape 3 _).isRationalRep
  let ψ' : Representation.IntertwiningMap (Representation.directSum ex41Summand) (codRep 3 3 4) :=
    ((psiRepMap 3 3 4).comp e.symm.toLinearEquiv.toLinearMap).intertwiningMap_of_isIntertwiningMap
      _ _ fun g v ↦ by
        simp only [LinearMap.comp_apply]
        have h1 := LinearMap.congr_fun (e.symm.isIntertwining' g) v
        change e.symm.toLinearEquiv.toLinearMap (Representation.directSum ex41Summand g v) =
          domRep 3 3 4 g (e.symm.toLinearEquiv.toLinearMap v) at h1
        rw [h1]
        exact (psiRepMap_isIntertwining 3 3 4).isIntertwining g _
  let K : Subrepresentation (Representation.directSum ex41Summand) :=
    { toSubmodule := LinearMap.ker ψ'.toLinearMap
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [LinearMap.mem_ker] at hv ⊢
        change ψ' (Representation.directSum ex41Summand g v) = 0
        have h := LinearMap.congr_fun (ψ'.isIntertwining' g) v
        change ψ' (Representation.directSum ex41Summand g v) = codRep 3 3 4 g (ψ' v) at h
        rw [h, show ψ' v = 0 from hv, map_zero] }
  set S : Finset (Fin 7) :=
    Finset.univ.filter fun k ↦ ∀ v, DirectSum.lof ℂ (Fin 7) _ k v ∈ K.toSubmodule
  have hK_eq : K.toSubmodule = ⨆ k ∈ S, LinearMap.range (DirectSum.lof ℂ (Fin 7) _ k) := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using
      subrep_eq_iSup_of_pairwise_not_equiv ex41Summand_isIrreducible
        (fun _ _ h ↦ ex41Summand_not_equiv h) hR_birat.isSemisimpleRepresentation K
  have h0S : (0 : Fin 7) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v ↦ ?_⟩
    let φ0 : Representation.IntertwiningMap (ex41Summand 0) (codRep 3 3 4) :=
      (ψ'.toLinearMap.comp (DirectSum.lof ℂ (Fin 7) _ 0)).intertwiningMap_of_isIntertwiningMap
        (ex41Summand 0) (codRep 3 3 4) fun g w ↦ by
          simp only [LinearMap.comp_apply]
          have hlof : Representation.directSum ex41Summand g (DirectSum.lof ℂ (Fin 7) _ 0 w) =
              DirectSum.lof ℂ (Fin 7) _ 0 (ex41Summand 0 g w) := by
            rw [Representation.directSum_apply, DirectSum.lmap_lof]
          rw [← hlof]
          exact LinearMap.congr_fun (ψ'.isIntertwining' g) _
    have hrow : 3 < (ex41Shape 0).2.rowLen 0 := by rw [ex41Shape_zero_snd_rowLen_zero]; omega
    have h0 : φ0 = 0 := intertwining_codRep_eq_zero_of_lt_rowLen hrow φ0
    exact congrArg (fun f ↦ f v) h0
  have hker_bw_ge : ∀ (a b : Fin 3 → ℕ),
      (∑ k ∈ S,
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule)
          (weylRepOfShape ℂ 3 (ex41Shape k).2) (fun j ↦ (b j : ℤ)))) ≤
      Module.finrank ℂ
        ↥(LinearMap.ker (psiRepMap 3 3 4) ⊓
          biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) :=
    ex41_ker_biWeightSpace_ge e S fun k hk v ↦ (Finset.mem_filter.mp hk).2 v
  have hker_bw_le : ∀ (a b : Fin 3 → ℕ) (r : ℕ),
      r ≤ Module.finrank ℂ
        ((biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))).map
          (psiRepMap 3 3 4)) →
      Module.finrank ℂ
        ↥(LinearMap.ker (psiRepMap 3 3 4) ⊓
          biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) + r ≤
        Module.finrank ℂ
          (biWeightSpace (domRep 3 3 4) (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) :=
    fun _ _ _ hr ↦ finrank_ker_inf_add_le_of_le_finrank_map (psiRepMap 3 3 4) _ hr
  have hhw_pos : ∀ (k : Fin 7),
      1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k).1) (weightOfShape 3 (ex41Shape k).1).1) *
      Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape k).2) (weightOfShape 3 (ex41Shape k).2).1) := fun k ↦
    Nat.mul_pos (finrank_weightSpace_weightOfShape_pos (ex41Shape_colLen_le k).1)
      (finrank_weightSpace_weightOfShape_pos (ex41Shape_colLen_le k).2)
  -- Rule out `k = 5` at `(3,1,0) × (3,1,1)` (`dim = 1`, `rank ≥ 1`).
  have h5_not : (5 : Fin 7) ∉ S := by
    intro h5S
    let a : Fin 3 → ℕ := ![3, 1, 0]
    let b : Fin 3 → ℕ := ![3, 1, 1]
    have hrank := finrank_psiRepMap_biWeightSpace_ge (k := 1) a b
      ![(![(0, 0), (0, 1), (0, 2), (1, 0)], 0)]
      ![(2, ![(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)])]
      (by decide) (by decide) (by decide) (by decide)
    have hdim : Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
        (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) = 1 := ex41_dim_310_311
    have hle := hker_bw_le a b 1 hrank
    have hge := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h5S).trans (hker_bw_ge a b)
    have hpos :
        1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 5).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 5).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 5).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 5).2) (fun j ↦ (b j : ℤ))) := by
      have hw1 : (weightOfShape 3 (ex41Shape 5).1).1 = fun i ↦ (a i : ℤ) := by
        rw [weightOfShape_ex41Shape_fst]; ext i; fin_cases i <;> rfl
      have hw2 : (weightOfShape 3 (ex41Shape 5).2).1 = fun j ↦ (b j : ℤ) := by
        rw [weightOfShape_ex41Shape_snd]; ext j; fin_cases j <;> rfl
      rw [← hw1, ← hw2]; exact hhw_pos 5
    omega
  -- Rule out `k = 6` at `(3,1,0) × (2,2,1)` (`dim = 2`, `rank ≥ 2`).
  have h6_not : (6 : Fin 7) ∉ S := by
    intro h6S
    let a : Fin 3 → ℕ := ![3, 1, 0]
    let b : Fin 3 → ℕ := ![2, 2, 1]
    have hrank := finrank_psiRepMap_biWeightSpace_ge (k := 2) a b
      ![(![(0, 0), (0, 1), (0, 2), (1, 0)], 1), (![(0, 0), (0, 1), (0, 2), (1, 1)], 0)]
      ![(2, ![(0, 0), (0, 1), (0, 2), (1, 0), (2, 1)]),
        (1, ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)])]
      (by decide) (by decide) (by decide) (by decide)
    have hdim : Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
        (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) = 2 := ex41_dim_310_221
    have hle := hker_bw_le a b 2 hrank
    have hge := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h6S).trans (hker_bw_ge a b)
    have hpos :
        1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 6).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 6).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 6).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 6).2) (fun j ↦ (b j : ℤ))) := by
      have hw1 : (weightOfShape 3 (ex41Shape 6).1).1 = fun i ↦ (a i : ℤ) := by
        rw [weightOfShape_ex41Shape_fst]; ext i; fin_cases i <;> rfl
      have hw2 : (weightOfShape 3 (ex41Shape 6).2).1 = fun j ↦ (b j : ℤ) := by
        rw [weightOfShape_ex41Shape_snd]; ext j; fin_cases j <;> rfl
      rw [← hw1, ← hw2]; exact hhw_pos 6
    omega
  -- Rule out `k = 3` at `(2,2,0) × (3,2,0)` (`dim = 1`, `rank ≥ 1`).
  have h3_not : (3 : Fin 7) ∉ S := by
    intro h3S
    let a : Fin 3 → ℕ := ![2, 2, 0]
    let b : Fin 3 → ℕ := ![3, 2, 0]
    have hrank := finrank_psiRepMap_biWeightSpace_ge (k := 1) a b
      ![(![(0, 0), (0, 1), (1, 0), (1, 1)], 0)]
      ![(2, ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)])]
      (by decide) (by decide) (by decide) (by decide)
    have hdim : Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
        (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) = 1 := ex41_dim_220_320
    have hle := hker_bw_le a b 1 hrank
    have hge := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h3S).trans (hker_bw_ge a b)
    have hpos :
        1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 3).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 3).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 3).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 3).2) (fun j ↦ (b j : ℤ))) := by
      have hw1 : (weightOfShape 3 (ex41Shape 3).1).1 = fun i ↦ (a i : ℤ) := by
        rw [weightOfShape_ex41Shape_fst]; ext i; fin_cases i <;> rfl
      have hw2 : (weightOfShape 3 (ex41Shape 3).2).1 = fun j ↦ (b j : ℤ) := by
        rw [weightOfShape_ex41Shape_snd]; ext j; fin_cases j <;> rfl
      rw [← hw1, ← hw2]; exact hhw_pos 3
    omega
  -- Rule out `k = 4` at `(2,2,0) × (2,2,1)` (`dim = 5`, `rank ≥ 5`).
  have h4_not : (4 : Fin 7) ∉ S := by
    intro h4S
    let a : Fin 3 → ℕ := ![2, 2, 0]
    let b : Fin 3 → ℕ := ![2, 2, 1]
    have hdim : Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
        (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) = 5 := ex41_dim_220_221
    have hle := hker_bw_le a b 5 ex41_rank_220_221
    have hge := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h4S).trans (hker_bw_ge a b)
    have hpos :
        1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 4).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 4).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 4).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 4).2) (fun j ↦ (b j : ℤ))) := by
      have hw1 : (weightOfShape 3 (ex41Shape 4).1).1 = fun i ↦ (a i : ℤ) := by
        rw [weightOfShape_ex41Shape_fst]; ext i; fin_cases i <;> rfl
      have hw2 : (weightOfShape 3 (ex41Shape 4).2).1 = fun j ↦ (b j : ℤ) := by
        rw [weightOfShape_ex41Shape_snd]; ext j; fin_cases j <;> rfl
      rw [← hw1, ← hw2]; exact hhw_pos 4
    omega
  -- Rule out `k = 1` at `(2,1,1) × (3,2,0)` (`dim = 3`, `rank ≥ 2`, `V₀` contributes `≥ 1`).
  have h1_not : (1 : Fin 7) ∉ S := by
    intro h1S
    let a : Fin 3 → ℕ := ![2, 1, 1]
    let b : Fin 3 → ℕ := ![3, 2, 0]
    have hrank := finrank_psiRepMap_biWeightSpace_ge (k := 2) a b
      ![(![(0, 0), (0, 1), (1, 0), (2, 0)], 1), (![(0, 0), (0, 1), (1, 0), (2, 1)], 0)]
      ![(1, ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)]),
        (2, ![(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)])]
      (by decide) (by decide) (by decide) (by decide)
    have hdim : Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
        (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) = 3 := ex41_dim_211_320
    have hle := hker_bw_le a b 2 hrank
    have hV0_u : 1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 yd41).toSubmodule)
        (weylRepOfShape ℂ 3 yd41) (fun j ↦ (b j : ℤ))) := ex41_yd41_320_pos
    have hV0_m : 1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 yd211).toSubmodule)
        (weylRepOfShape ℂ 3 yd211) (fun i ↦ (a i : ℤ))) := by
      rw [← weightOfShape_yd211]
      exact finrank_weightSpace_weightOfShape_pos (by rw [yd211_colLen_zero])
    have hV1 :
        1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 1).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 1).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 1).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 1).2) (fun j ↦ (b j : ℤ))) := by
      have hw1 : (weightOfShape 3 (ex41Shape 1).1).1 = fun i ↦ (a i : ℤ) := by
        rw [weightOfShape_ex41Shape_fst]; ext i; fin_cases i <;> rfl
      have hw2 : (weightOfShape 3 (ex41Shape 1).2).1 = fun j ↦ (b j : ℤ) := by
        rw [weightOfShape_ex41Shape_snd]; ext j; fin_cases j <;> rfl
      rw [← hw1, ← hw2]; exact hhw_pos 1
    have hsub : ({0, 1} : Finset (Fin 7)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_ge := (Finset.sum_le_sum_of_subset hsub).trans (hker_bw_ge a b)
    rw [Finset.sum_pair (by decide)] at hsum_ge
    have hV0 :
        1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 0).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 0).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 0).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 0).2) (fun j ↦ (b j : ℤ))) :=
      Nat.mul_pos hV0_m hV0_u
    omega
  -- Rule out `k = 2` at `(2,1,1) × (3,1,1)` (`dim = 7`, `rank ≥ 5`, `V₀` contributes `≥ 2`).
  have h2_not : (2 : Fin 7) ∉ S := by
    intro h2S
    let a : Fin 3 → ℕ := ![2, 1, 1]
    let b : Fin 3 → ℕ := ![3, 1, 1]
    have hdim : Module.finrank ℂ (biWeightSpace (domRep 3 3 4)
        (fun i ↦ (a i : ℤ)) (fun j ↦ (b j : ℤ))) = 7 := ex41_dim_211_311
    have hle := hker_bw_le a b 5 ex41_rank_211_311
    have hV0_u : 2 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 yd41).toSubmodule)
        (weylRepOfShape ℂ 3 yd41) (fun j ↦ (b j : ℤ))) := ex41_yd41_311_ge_two
    have hV0_m : 1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 yd211).toSubmodule)
        (weylRepOfShape ℂ 3 yd211) (fun i ↦ (a i : ℤ))) := by
      rw [← weightOfShape_yd211]
      exact finrank_weightSpace_weightOfShape_pos (by rw [yd211_colLen_zero])
    have hV2 :
        1 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 2).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 2).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 2).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 2).2) (fun j ↦ (b j : ℤ))) := by
      have hw1 : (weightOfShape 3 (ex41Shape 2).1).1 = fun i ↦ (a i : ℤ) := by
        rw [weightOfShape_ex41Shape_fst]; ext i; fin_cases i <;> rfl
      have hw2 : (weightOfShape 3 (ex41Shape 2).2).1 = fun j ↦ (b j : ℤ) := by
        rw [weightOfShape_ex41Shape_snd]; ext j; fin_cases j <;> rfl
      rw [← hw1, ← hw2]; exact hhw_pos 2
    have hsub : ({0, 2} : Finset (Fin 7)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_ge := (Finset.sum_le_sum_of_subset hsub).trans (hker_bw_ge a b)
    rw [Finset.sum_pair (by decide)] at hsum_ge
    have hV0 :
        2 ≤ Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 0).1).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 0).1) (fun i ↦ (a i : ℤ))) *
        Module.finrank ℂ (weightSpace (W := (weylModuleOfShape ℂ 3 (ex41Shape 0).2).toSubmodule)
        (weylRepOfShape ℂ 3 (ex41Shape 0).2) (fun j ↦ (b j : ℤ))) :=
      Nat.mul_le_mul hV0_m hV0_u
    omega
  -- Therefore `S = {0}`!
  have hS_eq : S = {0} := by
    ext k
    simp only [Finset.mem_singleton]
    constructor
    · intro hk
      fin_cases k
      · rfl
      · exact absurd hk h1_not
      · exact absurd hk h2_not
      · exact absurd hk h3_not
      · exact absurd hk h4_not
      · exact absurd hk h5_not
      · exact absurd hk h6_not
    · rintro rfl; exact h0S
  -- Compute `finrank (ker (psiRepMap 3 3 4)) = finrank (V₀) = 3 * 24 = 72`.
  have hK_range : K.toSubmodule =
      LinearMap.range (DirectSum.lof ℂ (Fin 7)
        (fun k ↦ (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule ⊗[ℂ]
          (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule) 0) := by
    rw [hK_eq, hS_eq]
    simp only [Finset.mem_singleton, iSup_iSup_eq_left]
  have hker_eq_range : LinearMap.ker (psiRepMap 3 3 4) =
      LinearMap.range (e.symm.toLinearEquiv.toLinearMap.comp
        (DirectSum.lof ℂ (Fin 7)
          (fun k ↦ (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule ⊗[ℂ]
            (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule) 0)) := by
    ext y
    constructor
    · intro hy
      have heK : e y ∈ K.toSubmodule := by
        change psiRepMap 3 3 4 (e.symm (e y)) = 0
        rw [e.symm_apply_apply]; exact hy
      rw [hK_range] at heK
      rcases heK with ⟨v, hv⟩
      exact ⟨v, by change e.symm (DirectSum.lof ℂ (Fin 7) _ 0 v) = y; rw [hv, e.symm_apply_apply]⟩
    · rintro ⟨v, rfl⟩
      have hvK : DirectSum.lof ℂ (Fin 7) _ 0 v ∈ K.toSubmodule := by
        rw [hK_range]; exact ⟨v, rfl⟩
      exact hvK
  have hlof_inj : Function.Injective
      (DirectSum.lof ℂ (Fin 7)
        (fun k ↦ (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule ⊗[ℂ]
          (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule) 0) := fun x y h ↦ by
    have h0 := congrArg (fun z ↦ z 0) h
    simpa [DirectSum.lof_eq_of] using h0
  have hcomp_inj : Function.Injective
      (e.symm.toLinearEquiv.toLinearMap.comp
        (DirectSum.lof ℂ (Fin 7)
          (fun k ↦ (weylModuleOfShape ℂ 3 (ex41Shape k).1).toSubmodule ⊗[ℂ]
            (weylModuleOfShape ℂ 3 (ex41Shape k).2).toSubmodule) 0)) := fun _ _ h ↦
    hlof_inj (e.symm.toLinearEquiv.injective h)
  rw [hker_eq_range, LinearMap.finrank_range_of_inj hcomp_inj, Module.finrank_tensorProduct]
  have hdims := finrank_weyl_ex41
  change Module.finrank ℂ (weylModuleOfShape ℂ 3 yd211).toSubmodule *
      Module.finrank ℂ (weylModuleOfShape ℂ 3 yd41).toSubmodule = 72
  rw [hdims.1, hdims.2.2.2.1]

/-- **Example 4.1** (Landsberg–Ottaviani, `toc-v011a011`, §4.1):
for $m = n = 3$, $p = 4$, and any $l \in \mathbb{N}$, the kernel of
$(M_{\langle 3, 3, l \rangle})_A^{\wedge 4}$ has exact dimension $72 l$, equal to the dimension of
the single Lemma 4.2 summand $L^* \otimes S_{2,1,1} M \otimes S_{4,1} U$. -/
theorem example_4_1_finrank_ker_eq_72_mul_l (l : ℕ) :
    Module.finrank ℂ (LinearMap.ker (koszulFlattening 4 (matrixMulTensor 3 3 l))) = 72 * l := by
  rw [finrank_ker_koszulFlattening_eq_mul_psiRepMap, example_4_1_finrank_ker_psi4_eq_72, mul_comm]

/-- Intended-domain joint non-vacuity witness for **Lemma 4.2** and **Example 4.1** at
`(m = 3, n = 3, l = 2, p = 4)`: `kernelPartitions 3 3 4` is nonempty (contains `(3, 1)`), and
the kernel of `(M_{\langle 3, 3, 2 \rangle})_A^{\wedge 4}` has exact dimension `144`. -/
theorem nonvacuity_lemma_4_2 :
    (kernelPartitions 3 3 4).Nonempty ∧
      Module.finrank ℂ (LinearMap.ker (koszulFlattening 4 (matrixMulTensor 3 3 2))) = 144 := by
  refine ⟨⟨yd31.toPartition yd31_card, ?_⟩,
    by simpa using example_4_1_finrank_ker_eq_72_mul_l 2⟩
  rw [mem_kernelPartitions_iff, YoungDiagram.ofPartition_toPartition]
  exact ⟨by rw [yd31_rowLen_zero], by rw [yd31_colLen_zero]; omega⟩

end Example41

end Papers.toc_v011a011
