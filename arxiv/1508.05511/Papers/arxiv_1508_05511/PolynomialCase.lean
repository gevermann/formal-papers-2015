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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.Tactic.LinearCombination

/-!
# Section 1 Polynomial-Morphism Factorization (`arXiv:1508.05511` `v1`)

This module formalizes the characteristic-zero polynomial-morphism factorization remark in
Section 1 (`main.tex:263-264`) of `arXiv:1508.05511` (`v1`):

* `Papers.arxiv_1508_05511.exists_ne_zero_isStandardSmooth_localizationAway`: over a
  characteristic-zero field `k`, every finite-type domain `R` admits `f ≠ 0` with `R_f` standard
  smooth over `k`.
* `Papers.arxiv_1508_05511.isStandardSmooth_baseChange_localizationAway`: base change along
  `k → A` preserves standard smoothness of `R_f`.
* `Papers.arxiv_1508_05511.polynomial_morphism_smooth_factorization`: when `A = k[x] / F`
  over a characteristic-zero field `k`, `φK : K →ₐ[k] A'` is injective on `K[x] / (F)`, and
  `v : A[Y] / I →ₐ[A] A'` is defined by polynomials `y ∈ K[x]^n`, letting `L = k(coeffs y)`, the
  ring `R = L[x] / (F)` is essentially smooth over `A`, injects into `A'` with `Im v ⊆ Im φR`,
  and is a localization of a standard smooth `A`-algebra `B'` through which `v` factors.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial TensorProduct

section PolynomialVCase

universe u v w

/-- Over a char-0 field `k`, a finite-type domain `R` has `f ≠ 0` with `Localization.Away f`
standard smooth over `k` (`main.tex:263`). -/
theorem exists_ne_zero_isStandardSmooth_localizationAway {k R : Type*} [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] :
    ∃ f : R, f ≠ 0 ∧ Algebra.IsStandardSmooth k (Localization.Away f) := by
  have _ : Algebra.FinitePresentation k R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hbot : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
    ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have _ : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
    change IsLocalization (nonZeroDivisors R) _; rw [← hbot]; infer_instance
  let _ : Field (Localization.AtPrime (⊥ : Ideal R)) := IsFractionRing.toField R
  have _ : Algebra.EssFiniteType R (Localization.AtPrime (⊥ : Ideal R)) :=
    .of_isLocalization _ (⊥ : Ideal R).primeCompl
  have _ : Algebra.EssFiniteType k (Localization.AtPrime (⊥ : Ideal R)) := .comp _ R _
  have _ : Algebra.IsSmoothAt k (⊥ : Ideal R) := Algebra.FormallySmooth.of_perfectField
  exact Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k (⊥ : Ideal R)

/-- Base change along `k → A` preserves standard smoothness of `Localization.Away f`. -/
theorem isStandardSmooth_baseChange_localizationAway {k R A : Type*} [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] [CommRing A] [Algebra k A] :
    ∃ f : R, f ≠ 0 ∧ Algebra.IsStandardSmooth A (A ⊗[k] Localization.Away f) := by
  obtain ⟨f, hf, _⟩ := exists_ne_zero_isStandardSmooth_localizationAway (k := k) (R := R)
  exact ⟨f, hf, Algebra.IsStandardSmooth.baseChange A⟩

private lemma mvPoly_map_mem_map_ideal_iff {L K : Type*} [Field L] [Field K] [Algebra L K]
    {t : ℕ} (F : Ideal (MvPolynomial (Fin t) L)) (p : MvPolynomial (Fin t) L)
    (hp : MvPolynomial.map (algebraMap L K) p ∈
      F.map (MvPolynomial.map (algebraMap L K))) :
    p ∈ F := by
  classical
  let f : L →ₗ[L] K := Algebra.linearMap L K
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let equivRange : L ≃ₗ[L] LinearMap.range f :=
    LinearEquiv.ofInjective f (RingHom.injective (algebraMap L K))
  let proj : K →ₗ[L] L :=
    equivRange.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range f) Q hQ)
  have hproj (c : L) : proj (algebraMap L K c) = c := by
    change equivRange.symm (Submodule.projectionOnto (LinearMap.range f) Q hQ (f c)) = c
    rw [Submodule.projectionOnto_apply_of_mem_left hQ (LinearMap.mem_range_self f c)]
    exact equivRange.symm_apply_apply c
  let π : MvPolynomial (Fin t) K →ₗ[L] MvPolynomial (Fin t) L :=
    (AddMonoidAlgebra.coeffLinearEquiv L).symm.toLinearMap ∘ₗ
      Finsupp.mapRange.linearMap proj ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv L).toLinearMap
  have hπ_coeff (q : MvPolynomial (Fin t) K) (d : Fin t →₀ ℕ) :
      (π q).coeff d = proj (q.coeff d) := rfl
  have hπ_map (q : MvPolynomial (Fin t) L) : π (MvPolynomial.map (algebraMap L K) q) = q := by
    ext d; rw [hπ_coeff, coeff_map, hproj]
  have hπ_mul_C (r : MvPolynomial (Fin t) K) (c : L) :
      π (r * C (algebraMap L K c)) = π r * C c := by
    ext d
    rw [hπ_coeff, mul_comm r, coeff_C_mul,
      show algebraMap L K c * r.coeff d = c • r.coeff d by rw [Algebra.smul_def, mul_comm],
      proj.map_smul, mul_comm (π r), coeff_C_mul, ← hπ_coeff, smul_eq_mul]
  have hπ_mul_X (r : MvPolynomial (Fin t) K) (j : Fin t) :
      π (r * X j) = π r * X j := by
    ext d
    rw [hπ_coeff, coeff_mul_X', coeff_mul_X', hπ_coeff]
    split_ifs <;> simp
  have hπ_mul_map (r : MvPolynomial (Fin t) K) (g : MvPolynomial (Fin t) L) :
      π (r * MvPolynomial.map (algebraMap L K) g) = π r * g := by
    induction g using MvPolynomial.induction_on generalizing r with
    | C c => simpa using hπ_mul_C r c
    | add g₁ g₂ ih₁ ih₂ => simp only [map_add, mul_add, ih₁, ih₂]
    | mul_X g₁ j ih =>
      rw [RingHom.map_mul, map_X, ← mul_assoc, hπ_mul_X, ih, mul_assoc]
  have hmem_all : ∀ x ∈ F.map (MvPolynomial.map (algebraMap L K)),
      ∀ r : MvPolynomial (Fin t) K, π (r * x) ∈ F := by
    intro x hx
    rw [Ideal.map] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, hg, rfl⟩ r
      change π (r * MvPolynomial.map (algebraMap L K) g) ∈ F
      rw [hπ_mul_map]
      exact F.mul_mem_left (π r) hg
    · intro r; simp [F.zero_mem]
    · intro x y _ _ hx' hy' r
      rw [mul_add, map_add]
      exact F.add_mem (hx' r) (hy' r)
    · intro c x _ hx' r
      change π (r * (c * x)) ∈ F
      rw [← mul_assoc]
      exact hx' (r * c)
  simpa [hπ_map] using hmem_all _ hp 1

private lemma tensor_map_right_injective {k A B C : Type*} [Field k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    (ι : B →ₐ[k] C) (hι : Function.Injective ι) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k A) ι) := by
  classical
  let f : B →ₗ[k] C := ι.toLinearMap
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let equivRange : B ≃ₗ[k] LinearMap.range f := LinearEquiv.ofInjective f hι
  let proj : C →ₗ[k] B :=
    equivRange.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range f) Q hQ)
  have hret : proj.comp f = LinearMap.id := by
    ext b
    change equivRange.symm (Submodule.projectionOnto (LinearMap.range f) Q hQ (f b)) = b
    rw [Submodule.projectionOnto_apply_of_mem_left hQ (LinearMap.mem_range_self f b)]
    exact equivRange.symm_apply_apply b
  let lmap := Algebra.TensorProduct.map (AlgHom.id k A) ι
  have hleft :
      (TensorProduct.map (LinearMap.id : A →ₗ[k] A) proj).comp lmap.toLinearMap =
        LinearMap.id := by
    apply TensorProduct.ext'
    intro a b
    have hb : proj (ι b) = b := LinearMap.congr_fun hret b
    change a ⊗ₜ[k] proj (ι b) = a ⊗ₜ[k] b
    rw [hb]
  exact Function.HasLeftInverse.injective ⟨_, fun x ↦ LinearMap.congr_fun hleft x⟩

private lemma adjoin_isFractionRing_intermediateField {k K : Type*} [Field k] [Field K]
    [Algebra k K] (s : Set K) :
    let S := Algebra.adjoin k s
    let L := IntermediateField.adjoin k s
    let ι : S →ₐ[k] L := Subalgebra.inclusion (Algebra.adjoin_le fun _ hx ↦
      IntermediateField.subset_adjoin k s hx)
    let _ : Algebra S L := ι.toAlgebra
    IsScalarTower k S L ∧ IsFractionRing S L := by
  intro S L ι _
  have hst : IsScalarTower k S L := .of_algebraMap_eq fun c ↦ Subtype.ext rfl
  refine ⟨hst, Iff.mpr (_root_.isLocalization_iff _ _) ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    refine IsUnit.mk0 (algebraMap S L y) fun h0 ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp hy) ?_
    exact Subtype.ext (show (y : K) = 0 from congrArg Subtype.val h0)
  · let F₀ : IntermediateField k K :=
      { carrier := {z : K | ∃ a b : S, b ≠ 0 ∧ (b : K) * z = a}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨ax, bx, hbx, hx⟩ ⟨ay, by_, hby, hy⟩
          refine ⟨ax * by_ + ay * bx, bx * by_, mul_ne_zero hbx hby, ?_⟩
          push_cast; linear_combination (by_ : K) * hx + (bx : K) * hy
        mul_mem' := by
          rintro x y ⟨ax, bx, hbx, hx⟩ ⟨ay, by_, hby, hy⟩
          refine ⟨ax * ay, bx * by_, mul_ne_zero hbx hby, ?_⟩
          push_cast; linear_combination (ay : K) * hx + (bx : K) * (x * hy)
        inv_mem' := by
          rintro x ⟨a, b, hb, hx⟩
          by_cases ha : a = 0
          · refine ⟨0, 1, one_ne_zero, ?_⟩
            have hbx0 : (b : K) ≠ 0 := by exact_mod_cast hb
            rw [ha, Subalgebra.coe_zero, mul_eq_zero] at hx
            simp [hx.resolve_left hbx0]
          · refine ⟨b, a, ha, ?_⟩
            have hx0 : x ≠ 0 := fun hx0 ↦ by
              rw [hx0, mul_zero] at hx; exact ha (Subtype.ext (by simpa using hx.symm))
            calc (a : K) * x⁻¹ = (b : K) * x * x⁻¹ := by rw [hx]
              _ = (b : K) * (x * x⁻¹) := mul_assoc _ _ _
              _ = (b : K) := by rw [mul_inv_cancel₀ hx0, mul_one]
        algebraMap_mem' := fun c ↦ ⟨algebraMap k S c, 1, one_ne_zero, by simp⟩ }
    have hLF₀ : L ≤ F₀ := IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      ⟨⟨x, Algebra.subset_adjoin hx⟩, 1, one_ne_zero, by simp⟩
    intro z
    obtain ⟨a, b, hb, hbz⟩ := hLF₀ z.2
    refine ⟨⟨a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩⟩, ?_⟩
    have hz' : (z : K) * (b : K) = (a : K) := by linear_combination hbz
    exact Subtype.ext hz'
  · intro x y hxy
    refine ⟨1, ?_⟩
    have hxyK : (x : K) = (y : K) := congrArg (Subtype.val : L → K) hxy
    exact Subtype.ext (by simpa using hxyK)

private lemma polyQuotientTensorEquiv {k L : Type*} [Field k] [Field L]
    [Algebra k L] {t : ℕ} (F : Ideal (MvPolynomial (Fin t) k)) :
    let A := MvPolynomial (Fin t) k ⧸ F
    let F_L := F.map (MvPolynomial.map (algebraMap k L))
    let R := MvPolynomial (Fin t) L ⧸ F_L
    let _ : Algebra A R := RingHom.toAlgebra <|
      Ideal.Quotient.lift F ((Ideal.Quotient.mk F_L).comp (MvPolynomial.map (algebraMap k L)))
        fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
    ∃ e : (A ⊗[k] L) ≃ₐ[A] R,
      ∀ (a : A) (l : L), e (a ⊗ₜ[k] l) = algebraMap A R a * Ideal.Quotient.mk F_L (C l) := by
  intro A F_L R _
  let _ : IsScalarTower k A R := .of_algebraMap_eq fun c ↦ by
    change Ideal.Quotient.mk F_L (C (algebraMap k L c)) =
      Ideal.Quotient.mk F_L (MvPolynomial.map (algebraMap k L) (C c))
    rw [map_C]
  let φ_LR : L →ₐ[k] R :=
    { toFun := fun l ↦ Ideal.Quotient.mk F_L (C l)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [map_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [map_add]
      commutes' := fun _ ↦ rfl }
  let e_fwd : A ⊗[k] L →ₐ[A] R :=
    Algebra.TensorProduct.lift (Algebra.ofId A R) (φ_LR.restrictScalars k) fun _ _ ↦ mul_comm _ _
  let bwd_ring0 : MvPolynomial (Fin t) L →+* A ⊗[k] L :=
    eval₂Hom (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := L)).toRingHom
      fun j ↦ Ideal.Quotient.mk F (X j) ⊗ₜ[k] 1
  have hbwd_C (l : L) : bwd_ring0 (C l) = (1 : A) ⊗ₜ[k] l := by
    dsimp only [bwd_ring0]; rw [eval₂Hom_C]
    change Algebra.TensorProduct.includeRight (R := k) (A := A) (B := L) l = (1 : A) ⊗ₜ[k] l
    simp only [Algebra.TensorProduct.includeRight_apply]
  have hbwd_lift : ∀ q : MvPolynomial (Fin t) k,
      bwd_ring0 (MvPolynomial.map (algebraMap k L) q) = Ideal.Quotient.mk F q ⊗ₜ[k] 1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [map_C, hbwd_C]
      change (1 : A) ⊗ₜ[k] (algebraMap k L c) = (algebraMap k A c) ⊗ₜ[k] (1 : L)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add p q hp hq =>
      rw [RingHom.map_add, bwd_ring0.map_add, hp, hq, map_add, TensorProduct.add_tmul]
    | mul_X p j hp =>
      rw [RingHom.map_mul, map_X, bwd_ring0.map_mul, hp]
      change _ * bwd_ring0 (X j) = _
      rw [eval₂Hom_X', Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]
  have hbwd_ker : ∀ p ∈ F_L, bwd_ring0 p = 0 := by
    have hle : F_L ≤ RingHom.ker bwd_ring0 := by
      rw [Ideal.map_le_iff_le_comap]; intro p hp
      change bwd_ring0 (MvPolynomial.map (algebraMap k L) p) = 0
      rw [hbwd_lift, Ideal.Quotient.eq_zero_iff_mem.mpr hp, TensorProduct.zero_tmul]
    exact fun _ hp ↦ hle hp
  let bwd_ring : R →+* A ⊗[k] L := Ideal.Quotient.lift F_L bwd_ring0 hbwd_ker
  let e_bwd : R →ₐ[A] A ⊗[k] L :=
    { bwd_ring with
      commutes' := fun a ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.lift F_L bwd_ring0 hbwd_ker
            (Ideal.Quotient.mk F_L (MvPolynomial.map (algebraMap k L) q)) =
          Ideal.Quotient.mk F q ⊗ₜ[k] 1
        rw [Ideal.Quotient.lift_mk]; exact hbwd_lift q }
  have he_fb : e_fwd.comp e_bwd = AlgHom.id A R := by
    apply AlgHom.toRingHom_injective; apply Ideal.Quotient.ringHom_ext
    refine MvPolynomial.ringHom_ext (fun l ↦ ?_) (fun j ↦ ?_)
    · change e_fwd (bwd_ring (Ideal.Quotient.mk F_L (C l))) = Ideal.Quotient.mk F_L (C l)
      dsimp only [bwd_ring]; rw [Ideal.Quotient.lift_mk, hbwd_C]
      change algebraMap A R 1 * φ_LR l = _; rw [map_one, one_mul]; rfl
    · change e_fwd (bwd_ring (Ideal.Quotient.mk F_L (X j))) = Ideal.Quotient.mk F_L (X j)
      dsimp only [bwd_ring]; rw [Ideal.Quotient.lift_mk]
      change e_fwd (bwd_ring0 (X j)) = _
      rw [eval₂Hom_X']
      change algebraMap A R (Ideal.Quotient.mk F (X j)) * φ_LR 1 = _
      rw [map_one, mul_one]
      change Ideal.Quotient.mk F_L (MvPolynomial.map (algebraMap k L) (X j)) = _
      simp [map_X]
  have he_bf : e_bwd.comp e_fwd = AlgHom.id A (A ⊗[k] L) := by
    apply AlgHom.restrictScalars_injective k; apply Algebra.TensorProduct.ext'
    intro a l
    simp only [AlgHom.coe_restrictScalars', AlgHom.comp_apply, AlgHom.coe_id, id_eq]
    have htmul : e_fwd (a ⊗ₜ[k] l) = algebraMap A R a * φ_LR l := rfl
    rw [htmul, map_mul, AlgHom.commutes]
    change (a ⊗ₜ[k] (1 : L)) * bwd_ring (Ideal.Quotient.mk F_L (C l)) = _
    dsimp only [bwd_ring]; rw [Ideal.Quotient.lift_mk, hbwd_C,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact ⟨AlgEquiv.ofAlgHom e_fwd e_bwd he_fb he_bf, fun _ _ ↦ rfl⟩

private lemma isLocalization_away_of_isFractionRing {k S L : Type*} [Field k] [CommRing S]
    [Field L] [Algebra k S] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
    [IsFractionRing S L] {f : S} (hf : f ≠ 0) :
    let hfa : IsUnit (algebraMap S L f) := IsUnit.mk0 _
      (fun h0 ↦ hf (IsFractionRing.injective S L (h0.trans (map_zero _).symm)))
    let _ : Algebra (Localization.Away f) L := (IsLocalization.Away.lift f hfa).toAlgebra
    IsScalarTower k (Localization.Away f) L ∧
      IsLocalization ((nonZeroDivisors S).map (algebraMap S (Localization.Away f))) L ∧
      Function.Injective (algebraMap (Localization.Away f) L) := by
  intro hfa _
  have halg_S : ∀ s : S, algebraMap (Localization.Away f) L (algebraMap S _ s) =
      algebraMap S L s := fun s ↦ by
    change IsLocalization.Away.lift f hfa (algebraMap S (Localization.Away f) s) = _
    rw [IsLocalization.Away.lift_eq]
  have hst_k : IsScalarTower k (Localization.Away f) L := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k S (Localization.Away f), halg_S,
      ← IsScalarTower.algebraMap_apply k S L]
  let M_S := (nonZeroDivisors S).map (algebraMap S (Localization.Away f))
  have hinj : Function.Injective (algebraMap (Localization.Away f) L) := by
    intro x y hxy
    obtain ⟨⟨a₁, k₁⟩, h₁⟩ := IsLocalization.surj (Submonoid.powers f) x
    obtain ⟨⟨a₂, k₂⟩, h₂⟩ := IsLocalization.surj (Submonoid.powers f) y
    have h_eq : algebraMap S L (a₁ * k₂.1) = algebraMap S L (a₂ * k₁.1) := by
      have h1' :
          algebraMap (Localization.Away f) L x * algebraMap S L k₁.1 = algebraMap S L a₁ := by
        rw [← halg_S a₁, ← halg_S k₁.1, ← map_mul, h₁]
      have h2' :
          algebraMap (Localization.Away f) L y * algebraMap S L k₂.1 = algebraMap S L a₂ := by
        rw [← halg_S a₂, ← halg_S k₂.1, ← map_mul, h₂]
      calc algebraMap S L (a₁ * k₂.1)
          = algebraMap (Localization.Away f) L x * algebraMap S L k₁.1 * algebraMap S L k₂.1 := by
            rw [map_mul, h1']
        _ = algebraMap (Localization.Away f) L y * algebraMap S L k₂.1 * algebraMap S L k₁.1 := by
            rw [hxy]; ring
        _ = algebraMap S L (a₂ * k₁.1) := by rw [map_mul, h2']
    have ha_eq := IsFractionRing.injective S L h_eq
    apply (IsLocalization.map_units (Localization.Away f) k₁).mul_right_cancel
    apply (IsLocalization.map_units (Localization.Away f) k₂).mul_right_cancel
    calc x * algebraMap S _ k₁.1 * algebraMap S _ k₂.1
        = algebraMap S _ a₁ * algebraMap S _ k₂.1 := by rw [h₁]
      _ = algebraMap S _ (a₁ * k₂.1) := (map_mul _ _ _).symm
      _ = algebraMap S _ (a₂ * k₁.1) := congrArg _ ha_eq
      _ = algebraMap S _ a₂ * algebraMap S _ k₁.1 := map_mul _ _ _
      _ = y * algebraMap S _ k₂.1 * algebraMap S _ k₁.1 := by rw [h₂]
      _ = y * algebraMap S _ k₁.1 * algebraMap S _ k₂.1 := by ring
  refine ⟨hst_k, Iff.mpr (_root_.isLocalization_iff _ _) ⟨?_, ?_, ?_⟩, hinj⟩
  · rintro ⟨_, s, hs, rfl⟩
    rw [halg_S s]; exact IsLocalization.map_units L ⟨s, hs⟩
  · intro l
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors S) l
    refine ⟨⟨algebraMap S (Localization.Away f) a,
      ⟨algebraMap S (Localization.Away f) b.1, b.1, b.2, rfl⟩⟩, ?_⟩
    simpa only [halg_S] using h
  · intro x y hxy; exact ⟨1, by simpa using hinj hxy⟩

private lemma isLocalization_of_ringEquiv_compat {B R P : Type*} [CommRing B] [CommRing R]
    [CommRing P] [Algebra B R] [Algebra B P] (M : Submonoid B) [IsLocalization M R]
    (e : R ≃+* P) (hcompat : ∀ b : B, e (algebraMap B R b) = algebraMap B P b) :
    IsLocalization M P :=
  Iff.mpr (_root_.isLocalization_iff _ _)
    ⟨fun m ↦ by simpa [hcompat] using (IsLocalization.map_units R m).map e.toRingHom,
     fun z ↦ by
       obtain ⟨⟨b, m⟩, h⟩ := IsLocalization.surj M (e.symm z)
       refine ⟨⟨b, m⟩, ?_⟩
       have h' := congrArg e h
       simpa [map_mul, hcompat] using h',
     fun {x y} hxy ↦ IsLocalization.exists_of_eq (S := R) (M := M)
       (e.injective (by simpa [hcompat] using hxy))⟩

private lemma polyQuotient_B'_factor_aux {k : Type u} {S : Type v} {L : Type w}
    [Field k] [CharZero k] [CommRing S] [IsDomain S] [Field L]
    [Algebra k S] [Algebra.FiniteType k S] [Algebra k L]
    [Algebra S L] [IsScalarTower k S L] [IsFractionRing S L]
    {t : ℕ} (F : Ideal (MvPolynomial (Fin t) k)) :
    let A := MvPolynomial (Fin t) k ⧸ F
    let F_L : Ideal (MvPolynomial (Fin t) L) := F.map (MvPolynomial.map (algebraMap k L))
    let R := MvPolynomial (Fin t) L ⧸ F_L
    let _ : Algebra A R := RingHom.toAlgebra <|
      Ideal.Quotient.lift F ((Ideal.Quotient.mk F_L).comp (MvPolynomial.map (algebraMap k L)))
        fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
    ∃ (B' : Type (max u v)) (_ : CommRing B') (_ : Algebra A B')
      (M_loc : Submonoid B') (_ : Algebra B' R) (_ : IsScalarTower A B' R)
      (h_BR : B' →ₐ[A] R) (lift_to_B' : MvPolynomial (Fin t) S →+* B'),
      Algebra.IsStandardSmooth A B' ∧ IsLocalization M_loc R ∧ Function.Injective h_BR ∧
        ∀ q : MvPolynomial (Fin t) S,
          h_BR (lift_to_B' q) = Ideal.Quotient.mk F_L (MvPolynomial.map (algebraMap S L) q) := by
  intro A F_L R _
  obtain ⟨e_alg, he_alg⟩ := polyQuotientTensorEquiv (L := L) F
  obtain ⟨f, hf, _⟩ := exists_ne_zero_isStandardSmooth_localizationAway (k := k) (R := S)
  let B' := A ⊗[k] Localization.Away f
  have hstd_B' : Algebra.IsStandardSmooth A B' := Algebra.IsStandardSmooth.baseChange A
  let hfa : IsUnit (algebraMap S L f) := IsUnit.mk0 _
    (fun h0 ↦ hf (IsFractionRing.injective S L (h0.trans (map_zero _).symm)))
  let _ : Algebra (Localization.Away f) L := (IsLocalization.Away.lift f hfa).toAlgebra
  obtain ⟨hst_k, _, hLoc_L_inj⟩ := isLocalization_away_of_isFractionRing (k := k) (L := L) hf
  have _ : IsScalarTower k (Localization.Away f) L := hst_k
  let M_S : Submonoid (Localization.Away f) :=
    (nonZeroDivisors S).map (algebraMap S (Localization.Away f))
  let h_ten_map : B' →ₐ[k] A ⊗[k] L :=
    Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k (Localization.Away f) L)
  let _ : Algebra B' (A ⊗[k] L) := h_ten_map.toRingHom.toAlgebra
  have _ : IsScalarTower A B' (A ⊗[k] L) := .of_algebraMap_eq fun a ↦ by
    change a ⊗ₜ[k] (1 : L) = h_ten_map (a ⊗ₜ 1)
    dsimp only [h_ten_map]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have _ : IsLocalization (M_S.map (Algebra.TensorProduct.includeRight (R := k) (A := A)))
      (A ⊗[k] L) :=
    IsLocalization.tensorProduct_tensorProduct_right k A M_S L
      (by
        ext x
        change h_ten_map (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] algebraMap (Localization.Away f) L x
        dsimp only [h_ten_map]
        rw [Algebra.TensorProduct.map_tmul, map_one]; rfl)
  let h_BR : B' →ₐ[A] R :=
    { toRingHom := e_alg.toRingHom.comp h_ten_map.toRingHom
      commutes' := fun a ↦ by
        change e_alg (h_ten_map (a ⊗ₜ[k] 1)) = algebraMap A R a
        dsimp only [h_ten_map]
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
        exact e_alg.commutes a }
  let _ : Algebra B' R := h_BR.toRingHom.toAlgebra
  have _ : IsScalarTower A B' R := .of_algebraMap_eq fun a ↦ (h_BR.commutes a).symm
  let M_loc : Submonoid B' := M_S.map (Algebra.TensorProduct.includeRight (R := k) (A := A))
  have hloc_R : IsLocalization M_loc R :=
    isLocalization_of_ringEquiv_compat M_loc e_alg.toRingEquiv fun b ↦ rfl
  have hh_BR_inj : Function.Injective h_BR :=
    e_alg.injective.comp (tensor_map_right_injective _ hLoc_L_inj)
  let lift_to_B' : MvPolynomial (Fin t) S →+* B' :=
    eval₂Hom ((Algebra.TensorProduct.includeRight (R := k) (A := A)
        (B := Localization.Away f)).toRingHom.comp (algebraMap S (Localization.Away f)))
      fun j ↦ (Ideal.Quotient.mk F (X j)) ⊗ₜ[k] 1
  have halg_SL (s : S) : algebraMap (Localization.Away f) L (algebraMap S _ s) =
      algebraMap S L s := by
    change IsLocalization.Away.lift f hfa (algebraMap S (Localization.Away f) s) = _
    rw [IsLocalization.Away.lift_eq]
  have hBR_C (s : S) :
      h_BR (lift_to_B' (C s)) = Ideal.Quotient.mk F_L (C (algebraMap S L s)) := by
    change e_alg (h_ten_map (lift_to_B' (C s))) = _
    dsimp only [lift_to_B', h_ten_map]; rw [eval₂Hom_C, RingHom.comp_apply]
    change e_alg (1 ⊗ₜ[k] algebraMap (Localization.Away f) L
        (algebraMap S (Localization.Away f) s)) = _
    rw [halg_SL, he_alg, map_one, one_mul]
  have hBR_X (j : Fin t) : h_BR (lift_to_B' (X j)) = Ideal.Quotient.mk F_L (X j) := by
    change e_alg (h_ten_map (lift_to_B' (X j))) = _
    dsimp only [lift_to_B', h_ten_map]
    rw [eval₂Hom_X', Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, he_alg, C_1, map_one,
      mul_one]
    change algebraMap A R (Ideal.Quotient.mk F (X j)) = _
    change Ideal.Quotient.mk F_L (MvPolynomial.map (algebraMap k L) (X j)) = _
    rw [map_X]
  have hBR_lift : ∀ q : MvPolynomial (Fin t) S,
      h_BR (lift_to_B' q) = Ideal.Quotient.mk F_L (MvPolynomial.map (algebraMap S L) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C s => rw [hBR_C, map_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, map_X, hp, hBR_X]
  exact ⟨B', inferInstance, inferInstance, M_loc, inferInstance, inferInstance, h_BR, lift_to_B',
    hstd_B', hloc_R, hh_BR_inj, hBR_lift⟩

/-- **Section 1 polynomial-morphism remark (`main.tex:263`)**: when `A = k[x] / F` over a
characteristic-zero field `k`, `k ⊂ K` is a field extension with `φK : K →ₐ[k] A'` injective on
`K[x] / (F)`, and `v : A[Y] / I →ₐ[A] A'` is defined by polynomials `y ∈ K[x]^n`, letting
`L = k(coeffs y)`, the ring `R = L[x] / (F)` is essentially smooth over `A`, embeds into `A'`
via `φR : R →ₐ[A] A'` with `Im v ⊆ Im φR`, and is a localization of a standard smooth `A`-algebra
`B'` through which `v` factors. -/
theorem polynomial_morphism_smooth_factorization
    {k : Type u} {K : Type v} [Field k] [CharZero k] [Field K] [Algebra k K]
    {t n : ℕ} (F : Ideal (MvPolynomial (Fin t) k))
    {A' : Type w} [CommRing A'] [Algebra k A']
    [Algebra (MvPolynomial (Fin t) k ⧸ F) A']
    [IsScalarTower k (MvPolynomial (Fin t) k ⧸ F) A']
    (φK : K →ₐ[k] A')
    (hK_inj : ∀ p : MvPolynomial (Fin t) K,
      MvPolynomial.eval
        (fun j ↦ algebraMap (MvPolynomial (Fin t) k ⧸ F) A' (Ideal.Quotient.mk F (X j)))
        (MvPolynomial.map φK.toRingHom p) = 0 →
      p ∈ F.map (MvPolynomial.map (algebraMap k K)))
    {I : Ideal (MvPolynomial (Fin n) (MvPolynomial (Fin t) k ⧸ F))}
    (v : (MvPolynomial (Fin n) (MvPolynomial (Fin t) k ⧸ F) ⧸ I) →ₐ[
      MvPolynomial (Fin t) k ⧸ F] A')
    (y : Fin n → MvPolynomial (Fin t) K)
    (hv : ∀ i : Fin n, v (Ideal.Quotient.mk I (X i)) = MvPolynomial.eval
      (fun j ↦ algebraMap (MvPolynomial (Fin t) k ⧸ F) A' (Ideal.Quotient.mk F (X j)))
      (MvPolynomial.map φK.toRingHom (y i))) :
    let A := MvPolynomial (Fin t) k ⧸ F
    let coeffs : Set K := ⋃ i : Fin n, (y i).coeff '' ((y i).support : Set (Fin t →₀ ℕ))
    let L := IntermediateField.adjoin k coeffs
    let F_L : Ideal (MvPolynomial (Fin t) L) := F.map (MvPolynomial.map (algebraMap k L))
    let R := MvPolynomial (Fin t) L ⧸ F_L
    let _ : Algebra A R := RingHom.toAlgebra <|
      Ideal.Quotient.lift F ((Ideal.Quotient.mk F_L).comp (MvPolynomial.map (algebraMap k L)))
        fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
    Algebra.FormallySmooth A R ∧ Algebra.EssFiniteType A R ∧
      ∃ (φR : R →ₐ[A] A') (B' : Type (max u v)) (_ : CommRing B') (_ : Algebra A B'),
        Function.Injective φR ∧ Algebra.IsStandardSmooth A B' ∧
          (∃ (M_loc : Submonoid B') (_ : Algebra B' R) (_ : IsScalarTower A B' R),
            IsLocalization M_loc R) ∧
          (∃ (g : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B') (h : B' →ₐ[A] A'), h.comp g = v) ∧
          ∀ b : MvPolynomial (Fin n) A ⧸ I, ∃ r : R, φR r = v b := by
  classical
  intro A coeffs L F_L R _
  let S : Subalgebra k K := Algebra.adjoin k coeffs
  have hcoeffs_fin : coeffs.Finite :=
    Set.finite_iUnion fun i ↦ (y i).support.finite_toSet.image _
  have _ : Algebra.FiniteType k S := Algebra.FiniteType.adjoin_of_finite (R := k) hcoeffs_fin
  let ι_SL : S →ₐ[k] L := Subalgebra.inclusion (Algebra.adjoin_le fun _ hx ↦
    IntermediateField.subset_adjoin k coeffs hx)
  let _ : Algebra S L := ι_SL.toAlgebra
  obtain ⟨hSL_st, hSL_frac⟩ := adjoin_isFractionRing_intermediateField (k := k) (K := K) coeffs
  have _ : IsScalarTower k S L := hSL_st
  have _ : IsFractionRing S L := hSL_frac
  have _ : Algebra.EssFiniteType S L :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors S)
  have _ : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k S L
  have _ : Algebra.FormallySmooth k L := Algebra.FormallySmooth.of_perfectField
  obtain ⟨e_alg, _⟩ := polyQuotientTensorEquiv (L := L) F
  have hfs_R : Algebra.FormallySmooth A R := Algebra.FormallySmooth.of_equiv e_alg
  have heft_R : Algebra.EssFiniteType A R :=
    (Algebra.EssFiniteType.iff_of_algEquiv e_alg).mp inferInstance
  refine ⟨hfs_R, heft_R, ?_⟩
  obtain ⟨B', _, _, M_loc, _, _, h_BR, lift_to_B', hstd_B', hloc_R, hh_BR_inj, hBR_lift⟩ :=
    polyQuotient_B'_factor_aux (k := k) (S := S) (L := L) F
  let φ_LA' : L →ₐ[k] A' := φK.comp L.val
  let x' : Fin t → A' := fun j ↦ algebraMap A A' (Ideal.Quotient.mk F (X j))
  let φR_poly : MvPolynomial (Fin t) L →+* A' := eval₂Hom φ_LA'.toRingHom x'
  have hφR_lift : ∀ q : MvPolynomial (Fin t) k,
      φR_poly (MvPolynomial.map (algebraMap k L) q) = algebraMap A A' (Ideal.Quotient.mk F q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [map_C, φR_poly, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [φ_LA'.commutes, IsScalarTower.algebraMap_apply k A A']; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, map_X, hp, φR_poly, eval₂Hom_X']; rfl
  have hφR_ker : ∀ p ∈ F_L, φR_poly p = 0 := by
    have hle : F_L ≤ RingHom.ker φR_poly := by
      rw [Ideal.map_le_iff_le_comap]; intro p hp
      change φR_poly (MvPolynomial.map (algebraMap k L) p) = 0
      rw [hφR_lift, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    exact fun _ hp ↦ hle hp
  let φR : R →ₐ[A] A' :=
    { Ideal.Quotient.lift F_L φR_poly hφR_ker with
      commutes' := fun a ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.lift F_L φR_poly hφR_ker
            (Ideal.Quotient.mk F_L (MvPolynomial.map (algebraMap k L) q)) = _
        rw [Ideal.Quotient.lift_mk, hφR_lift] }
  have hφR_inj : Function.Injective φR := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro r hr
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hev0 : MvPolynomial.eval x'
        (MvPolynomial.map φK.toRingHom (MvPolynomial.map (algebraMap L K) p)) = 0 := by
      have hmap_comp : MvPolynomial.map φK.toRingHom (MvPolynomial.map (algebraMap L K) p) =
          MvPolynomial.map φ_LA'.toRingHom p := by
        rw [MvPolynomial.map_map]; rfl
      rw [hmap_comp, ← MvPolynomial.eval₂_eq_eval_map]
      exact hr
    have hmem_K := hK_inj (MvPolynomial.map (algebraMap L K) p) hev0
    have hF_map : F.map (MvPolynomial.map (algebraMap k K)) =
        F_L.map (MvPolynomial.map (algebraMap L K)) := by
      dsimp only [F_L]; rw [Ideal.map_map]; congr 1; ext <;> rfl
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mvPoly_map_mem_map_ideal_iff F_L p (hF_map ▸ hmem_K))
  let h : B' →ₐ[A] A' := φR.comp h_BR
  have hh_inj : Function.Injective h := hφR_inj.comp hh_BR_inj
  let y_S : Fin n → MvPolynomial (Fin t) S := fun i ↦
    ∑ α ∈ (y i).support.attach, monomial α.1 ⟨(y i).coeff α.1, Algebra.subset_adjoin
      (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ (Finset.mem_coe.mpr α.2)⟩)⟩
  have hy_S_eval : ∀ i : Fin n,
      MvPolynomial.map φ_LA'.toRingHom (MvPolynomial.map (algebraMap S L) (y_S i)) =
        MvPolynomial.map φK.toRingHom (y i) := by
    intro i; rw [MvPolynomial.map_map]; dsimp only [y_S]; rw [map_sum]
    conv_rhs => rw [(y i).as_sum]; rw [map_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_monomial, map_monomial]; congr 1
  let y_B' : Fin n → B' := fun i ↦ lift_to_B' (y_S i)
  have h_yB' : ∀ i : Fin n, h (y_B' i) = v (Ideal.Quotient.mk I (X i)) := by
    intro i
    change φR (h_BR (lift_to_B' (y_S i))) = _
    rw [hBR_lift]
    change MvPolynomial.eval₂ φ_LA'.toRingHom x'
      (MvPolynomial.map (algebraMap S L) (y_S i)) = _
    rw [MvPolynomial.eval₂_eq_eval_map, hy_S_eval i, ← hv i]
  let g_poly : MvPolynomial (Fin n) A →ₐ[A] B' := aeval y_B'
  have hg_ker : I ≤ RingHom.ker g_poly.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker]; apply hh_inj
    have hcomp : h.comp g_poly = v.comp (Ideal.Quotient.mkₐ A I) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_; simp [g_poly, h_yB']
    change h (g_poly p) = h 0
    rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]
  let g : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B' := Ideal.Quotient.liftₐ I g_poly hg_ker
  have hhg : h.comp g = v := by
    apply Ideal.Quotient.algHom_ext A
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change h (g_poly (X i)) = _; simp [g_poly, h_yB']
  exact ⟨φR, B', inferInstance, inferInstance, hφR_inj, hstd_B',
    ⟨M_loc, inferInstance, inferInstance, hloc_R⟩, ⟨g, h, hhg⟩,
    fun b ↦ ⟨h_BR (g b), by change h (g b) = v b; rw [← AlgHom.comp_apply, hhg]⟩⟩

end PolynomialVCase

end Papers.arxiv_1508_05511
