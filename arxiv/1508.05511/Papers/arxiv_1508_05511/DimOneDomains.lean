module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, Dorin Popescu, "A method to
   compute the General Neron Desingularization in the frame of one dimensional local domains",
   arXiv:1508.05511, https://arxiv.org/abs/1508.05511. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.KrullDimension.LocalRing
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# One-Dimensional Noetherian Local Domains and Artinian Flat Tensor Decompositions

This module proves the ring-theoretic foundations for Section 1 and Section 3 of
`arXiv:1508.05511` (`v1`):

* Every flat local homomorphism `A → A'` of 1-dimensional local domains over `ℚ` with
  `(maximalIdeal A).map (algebraMap A A') = maximalIdeal A'` is a regular ring morphism
  (`TauCeti.Excellence.RegularAlgebraMap A A'`).
* Any nonzero quotient `A / (d)` (`0 ≠ d ∈ maximalIdeal A`) of a 1-dimensional Noetherian local
  domain is an Artinian local ring with nilpotent maximal ideal.
* For a field extension `L / k` and local ring `Ā` with nilpotent maximal ideal and residue field
  `k`, `L ⊗[k] Ā` is local with nilpotent maximal ideal and residue field `L`.
* If `Ā → Ā'` is a flat local map of local rings with nilpotent maximal ideal in `Ā`,
  `(maximalIdeal Ā).map = maximalIdeal Ā'`, and coefficient fields `k ⊂ Ā`, `k' ⊂ Ā'` mapping
  onto their residue fields, then the canonical map `k' ⊗[k] Ā →+* Ā'` is a ring isomorphism
  (`tensorResidueRingEquiv`).

## Main declarations

* `Papers.arxiv_1508_05511.geometricallyRegular_of_charZero_field_isRegularRing`
* `Papers.arxiv_1508_05511.regularAlgebraMap_of_dim_one_local_domain`
* `Papers.arxiv_1508_05511.artinian_quotient_of_dim_one_local_domain`
* `Papers.arxiv_1508_05511.isLocalRing_field_tensor_nilpotent`
* `Papers.arxiv_1508_05511.tensorResidueRingEquiv`

## Source correspondence

* Section 1 (`main.tex:248`): `regularAlgebraMap_of_dim_one_local_domain`.
* Section 3 (`main.tex:377-382`): `artinian_quotient_of_dim_one_local_domain`,
  `isLocalRing_field_tensor_nilpotent`, `tensorResidueRingEquiv`.

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_1508_05511

open IsLocalRing TensorProduct

section RegularMorphisms

/-- Over a characteristic-zero field `k`, every regular Noetherian `k`-algebra `B` is
geometrically regular. -/
theorem geometricallyRegular_of_charZero_field_isRegularRing {k : Type u} {B : Type v}
    [Field k] [CharZero k] [CommRing B] [Algebra k B] [IsRegularRing B] :
    TauCeti.Excellence.GeometricallyRegular k B where
  isNoetherianRing := inferInstance
  isRegularRing_tensorProduct L _ _ _ _ := by
    have : Algebra.IsAlgebraic k L := .of_finite k L
    have : Algebra.IsSeparable k L := inferInstance
    let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L)
      (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k L)
    exact .of_ringEquiv ((Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k B)).symm.toRingEquiv

/-- Any flat local homomorphism of 1-dimensional local domains over `ℚ` whose maximal ideal
extends to the maximal ideal of the target is a regular ring morphism
(`TauCeti.Excellence.RegularAlgebraMap`, `main.tex:248`). -/
theorem regularAlgebraMap_of_dim_one_local_domain
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℚ A] (hdimA : ringKrullDim A = 1)
    [CommRing A'] [IsDomain A'] [IsLocalRing A']
    [Algebra A A'] [Module.Flat A A'] (hdimA' : ringKrullDim A' = 1)
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A') :
    TauCeti.Excellence.RegularAlgebraMap A A' where
  flat := inferInstance
  geometricallyRegular_fiber p hp := by
    have : IsLocalHom (algebraMap A A') :=
      ((IsLocalRing.local_hom_tfae (algebraMap A A')).out 3 1).mp (le_of_eq hm)
    have : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hp_cases : p = ⊥ ∨ p = maximalIdeal A := by
      have hk : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by rw [hdimA]; rfl)
      rcases Ring.krullDimLE_one_iff.mp hk p hp with hmin | hmax
      · exact Or.inl (by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using hmin)
      · exact Or.inr (IsLocalRing.eq_maximalIdeal hmax)
    let fQ : ℚ →+* p.ResidueField := (algebraMap (A ⧸ p) p.ResidueField).comp
      ((Ideal.Quotient.mk p).comp (algebraMap ℚ A))
    let _ : CharZero p.ResidueField := (RingHom.charZero_iff fQ.injective).mp inferInstance
    rcases hp_cases with rfl | rfl
    · let M := (⊥ : Ideal A).primeCompl
      let Sp := Localization (Algebra.algebraMapSubmonoid A' M)
      let _ : Algebra A' ((⊥ : Ideal A).Fiber A') := Algebra.TensorProduct.rightAlgebra
      let e_fib : (⊥ : Ideal A).Fiber A' ≃ₐ[A']
          Sp ⧸ ((⊥ : Ideal A).map (algebraMap A A')).map (algebraMap A' Sp) :=
        Ideal.Fiber.algEquivAux₁ (⊥ : Ideal A)
      have heq_bot : ((⊥ : Ideal A).map (algebraMap A A')).map (algebraMap A' Sp) = ⊥ := by
        simp [Ideal.map_bot]
      let e_ring : (⊥ : Ideal A).Fiber A' ≃+* Sp :=
        e_fib.toRingEquiv.trans ((Ideal.quotEquivOfEq heq_bot).trans (RingEquiv.quotientBot Sp))
      have hdom_sp : IsDomain Sp := by
        have hinj : Algebra.algebraMapSubmonoid A' M ≤ nonZeroDivisors A' := by
          rintro _ ⟨a, ha, rfl⟩
          refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ha ?_
          exact (FaithfulSMul.algebraMap_injective A A') (by simpa using h0)
        exact IsLocalization.isDomain_of_le_nonZeroDivisors _ hinj
      have hmA_ne : maximalIdeal A ≠ ⊥ := by
        rw [Ne, ← isField_iff_maximalIdeal_eq]
        exact (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hdimA).1
      obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmA_ne
      have hxm' : algebraMap A A' x ∈ maximalIdeal A' := hm ▸ Ideal.mem_map_of_mem _ hxm
      have hQ_bot : ∀ Q : Ideal Sp, Q.IsPrime → Q = ⊥ := by
        intro Q hQ
        obtain ⟨hq_prime, hdisj⟩ :=
          (IsLocalization.isPrime_iff_isPrime_disjoint (Algebra.algebraMapSubmonoid A' M) Sp Q).mp
            hQ
        have hq_ne_max : Q.under A' ≠ maximalIdeal A' := by
          intro heq
          have hmem : algebraMap A A' x ∈ Q.under A' := heq ▸ hxm'
          exact Set.disjoint_left.mp hdisj ⟨x, hx0, rfl⟩ hmem
        have hk' : Ring.KrullDimLE 1 A' := Ring.krullDimLE_iff.mpr (by rw [hdimA']; rfl)
        have hq_bot : Q.under A' = ⊥ := by
          rcases Ring.krullDimLE_one_iff.mp hk' (Q.under A') hq_prime with hmin | hmax
          · simpa [IsDomain.minimalPrimes_eq_singleton_bot] using hmin
          · exact absurd (IsLocalRing.eq_maximalIdeal hmax) hq_ne_max
        rw [← IsLocalization.map_under (Algebra.algebraMapSubmonoid A' M) Sp Q, hq_bot,
          Ideal.map_bot]
      have _ : Ring.KrullDimLE 0 Sp := by
        rw [Ring.krullDimLE_zero_iff]
        intro Q hQ
        obtain ⟨M_max, hM_max, _⟩ := Ideal.exists_le_maximal Q hQ.ne_top
        rwa [hQ_bot Q hQ, ← hQ_bot M_max hM_max.isPrime]
      have hsp_field : IsField Sp := Ring.KrullDimLE.isField_of_isDomain
      let _ : Field Sp := hsp_field.toField
      have : IsRegularRing ((⊥ : Ideal A).Fiber A') := .of_ringEquiv e_ring.symm
      exact geometricallyRegular_of_charZero_field_isRegularRing
    · have hbij : Function.Bijective (algebraMap (A ⧸ maximalIdeal A)
          (maximalIdeal A).ResidueField) :=
        (maximalIdeal A).bijective_algebraMap_quotient_residueField
      let _ : Algebra A (A ⧸ maximalIdeal A) := Ideal.Quotient.algebra A
      let e₁ : (A ⧸ maximalIdeal A) ≃ₐ[A] (maximalIdeal A).ResidueField :=
        AlgEquiv.ofBijective
          (IsScalarTower.toAlgHom A (A ⧸ maximalIdeal A) (maximalIdeal A).ResidueField) hbij
      let e₂ : (maximalIdeal A).Fiber A' ≃+* (A ⧸ maximalIdeal A) ⊗[A] A' :=
        (Algebra.TensorProduct.congr e₁.symm AlgEquiv.refl).toRingEquiv
      let e₃ : (A ⧸ maximalIdeal A) ⊗[A] A' ≃+* A' ⧸ (maximalIdeal A).map (algebraMap A A') :=
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' (maximalIdeal A)).symm.toRingEquiv
      let e₄ : A' ⧸ (maximalIdeal A).map (algebraMap A A') ≃+* A' ⧸ maximalIdeal A' :=
        Ideal.quotEquivOfEq hm
      let e₅ : (A' ⧸ maximalIdeal A') ≃+* (maximalIdeal A').ResidueField :=
        RingEquiv.ofBijective (algebraMap (A' ⧸ maximalIdeal A') (maximalIdeal A').ResidueField)
          (maximalIdeal A').bijective_algebraMap_quotient_residueField
      let e_tot : (maximalIdeal A).Fiber A' ≃+* (maximalIdeal A').ResidueField :=
        ((e₂.trans e₃).trans e₄).trans e₅
      have : IsRegularRing ((maximalIdeal A).Fiber A') := .of_ringEquiv e_tot.symm
      exact geometricallyRegular_of_charZero_field_isRegularRing

end RegularMorphisms

section ArtinianQuotientAndTensor

/-- For a nonzero element `d` in the maximal ideal of a 1-dimensional Noetherian local domain `A`,
the quotient `A ⧸ Ideal.span {d}` is an Artinian local ring with nilpotent maximal ideal. -/
theorem artinian_quotient_of_dim_one_local_domain
    {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (hdimA : ringKrullDim A = 1) {d : A} (hd0 : d ≠ 0) (hdm : d ∈ maximalIdeal A) :
    ∃ _ : IsLocalRing (A ⧸ Ideal.span {d}),
      IsArtinianRing (A ⧸ Ideal.span {d}) ∧
        ∃ N : ℕ, (maximalIdeal (A ⧸ Ideal.span {d})) ^ N = ⊥ := by
  have hne_top : Ideal.span {d} ≠ ⊤ := by
    intro htop
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (eq_top_iff.mpr (htop ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hdm))
  have _ : Nontrivial (A ⧸ Ideal.span {d}) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  let _ : IsLocalRing (A ⧸ Ideal.span {d}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hk0 : Ring.KrullDimLE 0 (A ⧸ Ideal.span {d}) := by
    rw [Ring.krullDimLE_zero_iff]
    intro q hq
    let Q := q.comap (Ideal.Quotient.mk (Ideal.span {d}))
    have hQ_prime : Q.IsPrime := hq.comap _
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbot
      have hd_mem : d ∈ Q := by
        change Ideal.Quotient.mk (Ideal.span {d}) d ∈ q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
        exact q.zero_mem
      rw [hbot] at hd_mem
      exact hd0 hd_mem
    have hk1 : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by rw [hdimA]; rfl)
    have hQ_max : Q.IsMaximal := by
      rcases Ring.krullDimLE_one_iff.mp hk1 Q hQ_prime with hmin | hmax
      · exact absurd (by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using hmin) hQ_ne_bot
      · exact hmax
    refine ⟨hq.ne_top, fun J hqJ ↦ ?_⟩
    by_contra hJ_top
    have hQ_le : Q ≤ J.comap (Ideal.Quotient.mk (Ideal.span {d})) := Ideal.comap_mono hqJ.le
    have hJ_comap_ne_top : J.comap (Ideal.Quotient.mk (Ideal.span {d})) ≠ ⊤ := by
      intro htop
      apply hJ_top
      rw [eq_top_iff, ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J, htop,
        Ideal.map_top]
    have heq := hQ_max.eq_of_le hJ_comap_ne_top hQ_le
    change Ideal.comap (Ideal.Quotient.mk (Ideal.span {d})) q =
      Ideal.comap (Ideal.Quotient.mk (Ideal.span {d})) J at heq
    have hmap_eq : q = J := by
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q,
        ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J, heq]
    exact hqJ.ne hmap_eq
  have hart : IsArtinianRing (A ⧸ Ideal.span {d}) := isArtinianRing_iff_krullDimLE_zero.mpr hk0
  have hnil : IsNilpotent (maximalIdeal (A ⧸ Ideal.span {d})) :=
    (isArtinianRing_iff_isNilpotent_maximalIdeal _).mp hart
  obtain ⟨N, hN⟩ := hnil
  exact ⟨inferInstance, hart, N, hN⟩

/-- For any field extension `L / k` and any local ring `Ā` over `k` with nilpotent maximal ideal
and residue field `k`, `L ⊗[k] Ā` is a local ring whose maximal ideal is nilpotent and equals
`(maximalIdeal Ā).map includeRight`, with quotient isomorphic to `L`. -/
theorem isLocalRing_field_tensor_nilpotent
    {k L Ā : Type*} [Field k] [Field L] [Algebra k L]
    [CommRing Ā] [IsLocalRing Ā] [Algebra k Ā]
    (hnil : IsNilpotent (maximalIdeal Ā))
    (hsurj : Function.Surjective (IsLocalRing.residue Ā |>.comp (algebraMap k Ā))) :
    let J : Ideal (L ⊗[k] Ā) := (maximalIdeal Ā).map Algebra.TensorProduct.includeRight
    ∃ _ : IsLocalRing (L ⊗[k] Ā), J.IsMaximal ∧ IsNilpotent J := by
  classical
  let J : Ideal (L ⊗[k] Ā) := (maximalIdeal Ā).map Algebra.TensorProduct.includeRight
  have hquot_field : IsField ((L ⊗[k] Ā) ⧸ J) := by
    let sec : k →ₐ[k] Ā ⧸ maximalIdeal Ā :=
      (Ideal.Quotient.mkₐ k (maximalIdeal Ā)).comp (Algebra.ofId k Ā)
    have hsec_bij : Function.Bijective sec := by
      refine ⟨sec.toRingHom.injective, fun x ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue Ā a)
      refine ⟨c, ?_⟩
      have hdiff : algebraMap k Ā c - a ∈ maximalIdeal Ā := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
        exact hc
      change Ideal.Quotient.mk (maximalIdeal Ā) (algebraMap k Ā c) =
        Ideal.Quotient.mk (maximalIdeal Ā) a
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hdiff
    let e_res : k ≃ₐ[k] Ā ⧸ maximalIdeal Ā := AlgEquiv.ofBijective sec hsec_bij
    let e_ten : ((L ⊗[k] Ā) ⧸ J) ≃ₐ[L] L ⊗[k] (Ā ⧸ maximalIdeal Ā) :=
      (Algebra.TensorProduct.tensorQuotientEquiv L Ā L (maximalIdeal Ā)).symm
    let e_L : L ⊗[k] (Ā ⧸ maximalIdeal Ā) ≃ₐ[L] L :=
      (Algebra.TensorProduct.congr AlgEquiv.refl e_res.symm).trans
        (Algebra.TensorProduct.rid k L L)
    let e_tot := e_ten.trans e_L
    refine ⟨⟨0, 1, fun h01 ↦ one_ne_zero (α := L) (by simpa using (congrArg e_tot h01).symm)⟩,
      mul_comm, ?_⟩
    intro x hx
    refine ⟨e_tot.symm (e_tot x)⁻¹, ?_⟩
    apply e_tot.injective
    have hx0 : e_tot x ≠ 0 := fun h0 ↦ hx (e_tot.injective (by simpa using h0))
    simp [mul_inv_cancel₀ hx0]
  have hJ_max : J.IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mpr hquot_field
  obtain ⟨N, hN⟩ := hnil
  have hJ_pow : J ^ N = ⊥ := by
    rw [← Ideal.map_pow, hN, Submodule.zero_eq_bot, Ideal.map_bot]
  have hJ_nil : IsNilpotent J := ⟨N, hJ_pow⟩
  have hJ_uniq : ∀ I : Ideal (L ⊗[k] Ā), I.IsMaximal → I = J := by
    intro I hI
    have hle : J ≤ I := by
      intro x hx
      have hxN : x ^ N ∈ (⊥ : Ideal (L ⊗[k] Ā)) := hJ_pow ▸ Ideal.pow_mem_pow hx N
      have hx0 : x ^ N = 0 := hxN
      exact hI.isPrime.mem_of_pow_mem N (hx0 ▸ I.zero_mem)
    exact (hJ_max.eq_of_le hI.ne_top hle).symm
  have _ : Nontrivial (L ⊗[k] Ā) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    exact hJ_max.ne_top ((Ideal.eq_top_iff_one _).mpr (h01 ▸ J.zero_mem))
  let _ : IsLocalRing (L ⊗[k] Ā) := IsLocalRing.of_unique_max_ideal ⟨J, hJ_max, hJ_uniq⟩
  exact ⟨inferInstance, hJ_max, hJ_nil⟩

/-- Section-induced projection `Ā →+* k` when `k ⊂ Ā` maps surjectively onto `ResidueField Ā`. -/
private noncomputable def residueRetract
    {k Ā : Type*} [Field k] [CommRing Ā] [IsLocalRing Ā] [Algebra k Ā]
    (hsurj : Function.Surjective ((IsLocalRing.residue Ā).comp (algebraMap k Ā))) :
    Ā →+* k :=
  let φ : k →+* ResidueField Ā := (IsLocalRing.residue Ā).comp (algebraMap k Ā)
  let e : k ≃+* ResidueField Ā := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  e.symm.toRingHom.comp (IsLocalRing.residue Ā)

private lemma residueRetract_algebraMap
    {k Ā : Type*} [Field k] [CommRing Ā] [IsLocalRing Ā] [Algebra k Ā]
    (hsurj : Function.Surjective ((IsLocalRing.residue Ā).comp (algebraMap k Ā))) (c : k) :
    residueRetract hsurj (algebraMap k Ā c) = c := by
  let φ : k →+* ResidueField Ā := (IsLocalRing.residue Ā).comp (algebraMap k Ā)
  change (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).symm (φ c) = c
  exact RingEquiv.symm_apply_apply _ c

private lemma residueRetract_eq_zero_iff
    {k Ā : Type*} [Field k] [CommRing Ā] [IsLocalRing Ā] [Algebra k Ā]
    (hsurj : Function.Surjective ((IsLocalRing.residue Ā).comp (algebraMap k Ā))) (a : Ā) :
    residueRetract hsurj a = 0 ↔ a ∈ maximalIdeal Ā := by
  simp [residueRetract, IsLocalRing.residue_eq_zero_iff]

private lemma exists_fin_tmul_sum {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (u : A ⊗[k] B) :
    ∃ (M : ℕ) (c : Fin M → A) (a : Fin M → B), u = ∑ s : Fin M, c s ⊗ₜ[k] a s := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  | add _ _ hu₁ hu₂ =>
    obtain ⟨M₁, c₁, a₁, h₁⟩ := hu₁
    obtain ⟨M₂, c₂, a₂, h₂⟩ := hu₂
    refine ⟨M₁ + M₂, Fin.append c₁ c₂, Fin.append a₁ a₂, ?_⟩
    rw [h₁, h₂, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Flat tensor decomposition for Artinian local quotients (`main.tex:382`):
if `Ā → Ā'` is a flat local homomorphism of local rings with nilpotent maximal ideal in `Ā`,
`(maximalIdeal Ā).map = maximalIdeal Ā'`, and coefficient fields `k ⊂ Ā`, `k' ⊂ Ā'` mapping
surjectively onto their residue fields cleanly commuting over `k → k'`, then `k' ⊗[k] Ā ≃+* Ā'`. -/
noncomputable def tensorResidueRingEquiv
    {k k' Ā Ā' : Type*} [Field k] [Field k'] [Algebra k k']
    [CommRing Ā] [IsLocalRing Ā] [Algebra k Ā]
    [CommRing Ā'] [IsLocalRing Ā'] [Algebra k' Ā'] [Algebra Ā Ā'] [Module.Flat Ā Ā']
    (hcomm : ∀ c : k, algebraMap Ā Ā' (algebraMap k Ā c) = algebraMap k' Ā' (algebraMap k k' c))
    (hm : (maximalIdeal Ā).map (algebraMap Ā Ā') = maximalIdeal Ā')
    (hnil : IsNilpotent (maximalIdeal Ā))
    (hsurj : Function.Surjective ((IsLocalRing.residue Ā).comp (algebraMap k Ā)))
    (hsurj' : Function.Surjective ((IsLocalRing.residue Ā').comp (algebraMap k' Ā'))) :
    k' ⊗[k] Ā ≃+* Ā' := by
  classical
  let _ : Algebra k Ā' := ((algebraMap Ā Ā').comp (algebraMap k Ā)).toAlgebra
  have _ : IsScalarTower k Ā Ā' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k k' Ā' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap Ā Ā' (algebraMap k Ā c) = algebraMap k' Ā' (algebraMap k k' c)
    exact hcomm c
  let Φ : k' ⊗[k] Ā →ₐ[k] Ā' :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k k' Ā') (IsScalarTower.toAlgHom k Ā Ā')
      (fun _ _ ↦ mul_comm _ _)
  have hΦ_tmul : ∀ (c : k') (a : Ā), Φ (c ⊗ₜ[k] a) = algebraMap k' Ā' c * algebraMap Ā Ā' a :=
    fun _ _ ↦ rfl
  let π : Ā →+* k := residueRetract hsurj
  let π' : Ā' →+* k' := residueRetract hsurj'
  have hπ_alg : ∀ c : k, π (algebraMap k Ā c) = c := residueRetract_algebraMap hsurj
  have hπ'_alg : ∀ c : k', π' (algebraMap k' Ā' c) = c := residueRetract_algebraMap hsurj'
  have hπ_comp : ∀ a : Ā, π' (algebraMap Ā Ā' a) = algebraMap k k' (π a) := by
    intro a
    have hdiff : a - algebraMap k Ā (π a) ∈ maximalIdeal Ā := by
      rw [← residueRetract_eq_zero_iff hsurj, map_sub]
      change π a - π (algebraMap k Ā (π a)) = 0
      rw [hπ_alg, sub_self]
    have hdiff' : algebraMap Ā Ā' a - algebraMap k' Ā' (algebraMap k k' (π a)) ∈
        maximalIdeal Ā' := by
      rw [← hcomm, ← map_sub, ← hm]
      exact Ideal.mem_map_of_mem _ hdiff
    have h0 := (residueRetract_eq_zero_iff hsurj' _).mpr hdiff'
    change π' (algebraMap Ā Ā' a - algebraMap k' Ā' (algebraMap k k' (π a))) = 0 at h0
    rw [map_sub, hπ'_alg, sub_eq_zero] at h0
    exact h0
  have hΦ_surj : Function.Surjective Φ := by
    let S_rng : Submodule k Ā' := Φ.range.toSubmodule
    have hpow_step : ∀ i : ℕ, ∀ x : Ā', x ∈ S_rng ⊔
        ((maximalIdeal Ā' ^ i : Ideal Ā').restrictScalars k) := by
      intro i
      induction i with
      | zero =>
        intro x
        rw [pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_sup_right trivial
      | succ i ih =>
        intro x
        obtain ⟨u, hu, y, hy, hxy⟩ := Submodule.mem_sup.mp (ih x)
        have hym : y ∈ (maximalIdeal Ā ^ i).map (algebraMap Ā Ā') := by
          rwa [Ideal.map_pow, hm]
        have hy_decomp : y ∈ S_rng ⊔
            ((maximalIdeal Ā' ^ (i + 1) : Ideal Ā').restrictScalars k) := by
          rw [Ideal.map] at hym
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hym
          · rintro _ ⟨a, _, rfl⟩
            exact Submodule.mem_sup_left ⟨1 ⊗ₜ[k] a, by simp [hΦ_tmul]⟩
          · exact Submodule.zero_mem _
          · intro x₁ x₂ _ _ hx₁ hx₂
            exact Submodule.add_mem _ hx₁ hx₂
          · intro r z hz_mem hz
            obtain ⟨u₁, hu₁, z₁, hz₁, hz_eq⟩ := Submodule.mem_sup.mp hz
            have hz_pow : z ∈ maximalIdeal Ā' ^ i := by
              rw [← hm, ← Ideal.map_pow, Ideal.map]
              exact hz_mem
            let c := π' r
            let μ := r - algebraMap k' Ā' c
            have hμ_max : μ ∈ maximalIdeal Ā' := by
              rw [← residueRetract_eq_zero_iff hsurj', map_sub]
              change π' r - π' (algebraMap k' Ā' c) = 0
              rw [hπ'_alg, sub_self]
            have hr_eq : r = algebraMap k' Ā' c + μ := (add_sub_cancel _ _).symm
            have hsmul : r • z = algebraMap k' Ā' c * z + μ * z := by
              rw [smul_eq_mul, hr_eq, add_mul]
            have hpart1 : algebraMap k' Ā' c * z ∈
                S_rng ⊔ ((maximalIdeal Ā' ^ (i + 1) : Ideal Ā').restrictScalars k) := by
              rcases hu₁ with ⟨w, rfl⟩
              have hc_mem : algebraMap k' Ā' c ∈ Φ.range := ⟨c ⊗ₜ[k] 1, by simp [hΦ_tmul]⟩
              have h1 : algebraMap k' Ā' c * Φ w ∈ S_rng := Φ.range.mul_mem hc_mem ⟨w, rfl⟩
              have h2 : algebraMap k' Ā' c * z₁ ∈ maximalIdeal Ā' ^ (i + 1) :=
                (maximalIdeal Ā' ^ (i + 1)).mul_mem_left _ hz₁
              have heq : algebraMap k' Ā' c * z =
                  algebraMap k' Ā' c * Φ w + algebraMap k' Ā' c * z₁ := by
                change algebraMap k' Ā' c * z =
                  algebraMap k' Ā' c * Φ.toRingHom w + algebraMap k' Ā' c * z₁
                rw [← hz_eq, mul_add]
              rw [heq]
              exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
            have hpart2 : μ * z ∈ maximalIdeal Ā' ^ (i + 1) := by
              rw [pow_succ']
              exact Ideal.mul_mem_mul hμ_max hz_pow
            rw [hsmul]
            exact Submodule.add_mem _ hpart1 (Submodule.mem_sup_right hpart2)
        rw [← hxy]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hu) hy_decomp
    obtain ⟨N, hN⟩ := hnil
    intro x
    have hx := hpow_step N x
    have hpow_bot : maximalIdeal Ā' ^ N = ⊥ := by
      rw [← hm, ← Ideal.map_pow, hN, Submodule.zero_eq_bot, Ideal.map_bot]
    rw [hpow_bot] at hx
    simpa [S_rng] using hx
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu0
    obtain ⟨M, c, a, hu_eq⟩ := exists_fin_tmul_sum u
    let V : Submodule k k' := Submodule.span k (Set.range c)
    have _ : FiniteDimensional k V := Module.Finite.span_of_finite k (Set.finite_range c)
    let b := Module.finBasis k V
    let m := Module.finrank k V
    let b_vec : Fin m → k' := fun j ↦ (b j).1
    have hb_li : LinearIndependent k b_vec :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    let a' : Fin m → Ā := fun j ↦
      ∑ s : Fin M, algebraMap k Ā (b.coord j ⟨c s, Submodule.subset_span ⟨s, rfl⟩⟩) * a s
    have hu_red : u = ∑ j : Fin m, b_vec j ⊗ₜ[k] a' j := by
      rw [hu_eq]
      have hc_exp : ∀ s : Fin M,
          c s = ∑ j : Fin m, b.coord j ⟨c s, Submodule.subset_span ⟨s, rfl⟩⟩ • b_vec j := by
        intro s
        have hrepr := congrArg Subtype.val
          (b.sum_repr ⟨c s, Submodule.subset_span ⟨s, rfl⟩⟩).symm
        rw [Submodule.coe_sum] at hrepr
        simpa only [SetLike.val_smul, b.coord_apply, b_vec] using hrepr
      trans ∑ s : Fin M, ∑ j : Fin m,
          (b.coord j ⟨c s, Submodule.subset_span ⟨s, rfl⟩⟩ • b_vec j) ⊗ₜ[k] a s
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        conv_lhs => lhs; rw [hc_exp s]
        rw [TensorProduct.sum_tmul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [a', TensorProduct.tmul_sum, TensorProduct.smul_tmul, Algebra.smul_def]
    have hsum_zero : ∑ j : Fin m, a' j • algebraMap k' Ā' (b_vec j) = 0 := by
      have hΦ_eq : Φ u = ∑ j : Fin m, a' j • algebraMap k' Ā' (b_vec j) := by
        rw [hu_red, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hΦ_tmul, Algebra.smul_def, mul_comm]
      exact hΦ_eq.symm.trans hu0
    obtain ⟨l, R, z, hz_eq, hR_eq⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hsum_zero
    let Rbar : Matrix (Fin m) (Fin l) k := Matrix.of fun j i ↦ π (R j i)
    have hb_pi : ∀ j : Fin m, b_vec j = ∑ i : Fin l, Rbar j i • π' (z i) := by
      intro j
      have h0 := congrArg π' (hz_eq j)
      rw [hπ'_alg, map_sum] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, hπ_comp, ← Algebra.smul_def]
      rfl
    have hli_rows : LinearIndependent k Rbar.transpose.col := by
      rw [Fintype.linearIndependent_iff]
      intro μ hμ
      have hμ_i : ∀ i : Fin l, ∑ j : Fin m, μ j * Rbar j i = 0 := by
        intro i
        have hi := congr_fun hμ i
        simpa [Matrix.col, smul_eq_mul] using hi
      have hμ_b : ∑ j : Fin m, μ j • b_vec j = 0 := by
        calc
          ∑ j : Fin m, μ j • b_vec j
              = ∑ j : Fin m, μ j • ∑ i : Fin l, Rbar j i • π' (z i) := by
                refine Finset.sum_congr rfl fun j _ ↦ by rw [hb_pi j]
          _ = ∑ i : Fin l, (∑ j : Fin m, μ j * Rbar j i) • π' (z i) := by
                simp_rw [Finset.smul_sum, smul_smul]
                rw [Finset.sum_comm]
                simp_rw [← Finset.sum_smul]
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hμ_i i, zero_smul]
      exact (Fintype.linearIndependent_iff.mp hb_li) μ hμ_b
    have hrank : Rbar.rank = m := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli_rows,
        Fintype.card_fin]
    have hspan : Submodule.span k (Set.range Rbar.col) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_pi, Fintype.card_fin]
    have hY : ∀ j' : Fin m, ∃ y : Fin l → k,
        ∑ i : Fin l, y i • Rbar.col i = (1 : Matrix (Fin m) (Fin m) k).col j' := by
      intro j'
      have hmem : (1 : Matrix (Fin m) (Fin m) k).col j' ∈ Submodule.span k (Set.range Rbar.col) :=
        hspan ▸ Submodule.mem_top
      exact (Submodule.mem_span_range_iff_exists_fun k).mp hmem
    choose Y_cols hY_cols using hY
    let Y : Matrix (Fin l) (Fin m) k := Matrix.of fun i j' ↦ Y_cols j' i
    have hRY : Rbar * Y = 1 := by
      ext j j'
      have hj := congr_fun (hY_cols j') j
      simpa [Matrix.mul_apply, Matrix.col, smul_eq_mul, mul_comm, Y] using hj
    let Y_lift : Matrix (Fin l) (Fin m) Ā := Y.map (algebraMap k Ā)
    let M_mat : Matrix (Fin m) (Fin m) Ā := Matrix.of R * Y_lift
    have hM_pi : M_mat.map π = 1 := by
      rw [← hRY]
      ext j j'
      simp [M_mat, Y_lift, Matrix.mul_apply, map_sum, map_mul, hπ_alg, Rbar]
    have hdet_pi : π M_mat.det = 1 := by
      rw [RingHom.map_det π M_mat]
      change (M_mat.map π).det = 1
      rw [hM_pi, Matrix.det_one]
    have hdet_unit : IsUnit M_mat.det := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h0 := (residueRetract_eq_zero_iff hsurj M_mat.det).mpr hmem
      change π M_mat.det = 0 at h0
      rw [hdet_pi] at h0
      exact one_ne_zero h0
    have hprod_zero : ∀ j' : Fin m, ∑ j : Fin m, a' j * M_mat j j' = 0 := by
      intro j'
      calc
        ∑ j : Fin m, a' j * M_mat j j'
            = ∑ j : Fin m, a' j * ∑ i : Fin l, R j i * Y_lift i j' := by
              refine Finset.sum_congr rfl fun j _ ↦ by simp [M_mat, Matrix.mul_apply]
        _ = ∑ i : Fin l, (∑ j : Fin m, a' j * R j i) * Y_lift i j' := by
              simp_rw [Finset.mul_sum, ← mul_assoc]
              rw [Finset.sum_comm]
              simp_rw [← Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hR_eq i, zero_mul]
    have ha'_zero : ∀ j₀ : Fin m, a' j₀ = 0 := by
      intro j₀
      have h1 : M_mat.det * a' j₀ = 0 := by
        have hmul := Matrix.mul_adjugate M_mat
        calc
          M_mat.det * a' j₀
              = ∑ j : Fin m, a' j * (M_mat.det • (1 : Matrix (Fin m) (Fin m) Ā)) j j₀ := by
                simp [Matrix.one_apply, mul_comm]
          _ = ∑ j : Fin m, a' j * (M_mat * M_mat.adjugate) j j₀ := by rw [hmul]
          _ = ∑ j' : Fin m, (∑ j : Fin m, a' j * M_mat j j') * M_mat.adjugate j' j₀ := by
                simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                simp_rw [← Finset.sum_mul]
          _ = 0 := Finset.sum_eq_zero fun j' _ ↦ by rw [hprod_zero j', zero_mul]
      exact hdet_unit.mul_right_eq_zero.mp h1
    rw [hu_red]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [ha'_zero j, TensorProduct.tmul_zero]
  exact RingEquiv.ofBijective Φ.toRingHom ⟨hΦ_inj, hΦ_surj⟩

/-- Evaluation of `tensorResidueRingEquiv` on pure tensors `c ⊗ₜ[k] a`. -/
@[simp]
theorem tensorResidueRingEquiv_tmul
    {k k' Ā Ā' : Type*} [Field k] [Field k'] [Algebra k k']
    [CommRing Ā] [IsLocalRing Ā] [Algebra k Ā]
    [CommRing Ā'] [IsLocalRing Ā'] [Algebra k' Ā'] [Algebra Ā Ā'] [Module.Flat Ā Ā']
    (hcomm : ∀ c : k, algebraMap Ā Ā' (algebraMap k Ā c) = algebraMap k' Ā' (algebraMap k k' c))
    (hm : (maximalIdeal Ā).map (algebraMap Ā Ā') = maximalIdeal Ā')
    (hnil : IsNilpotent (maximalIdeal Ā))
    (hsurj : Function.Surjective ((IsLocalRing.residue Ā).comp (algebraMap k Ā)))
    (hsurj' : Function.Surjective ((IsLocalRing.residue Ā').comp (algebraMap k' Ā')))
    (c : k') (a : Ā) :
    tensorResidueRingEquiv hcomm hm hnil hsurj hsurj' (c ⊗ₜ[k] a) =
      algebraMap k' Ā' c * algebraMap Ā Ā' a := by
  unfold tensorResidueRingEquiv
  rfl

end ArtinianQuotientAndTensor

end Papers.arxiv_1508_05511
