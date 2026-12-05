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

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPopescu
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Papers.arxiv_1508_05511.Defs

import Papers.arxiv_1508_05511.DimOneDomains
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Papers.arxiv_1508_05511.JacobianTaylor
import Papers.arxiv_1508_05511.Reduction
import Papers.arxiv_1508_05511.SmoothExtension

/-!
# General Néron Desingularization and Standard Smoothness for 1-Dimensional Local Domains

This module formalizes Section 3 (Lemma 13, Remark 14, the residue-section-free
remark, and Theorem 3) together with the Introduction (Theorem 1) of
`arXiv:1508.05511` (`v1`).

## Main declarations

* `Papers.arxiv_1508_05511.lemma_D_smooth_factorization`,
  `Papers.arxiv_1508_05511.lemma_D_bar_factorization`: Section 3 Lemma 13 lifting a
  morphism modulo `d^3` to a standard smooth `A`-algebra `D`.
* `Papers.arxiv_1508_05511.adicCompletion_quotientEquiv`,
  `Papers.arxiv_1508_05511.remark_adicCompletion_D_eq_base`: Remark 14 taking `D = A`
  when `A'` is the `maximalIdeal A`-adic completion of `A`.
* `Papers.arxiv_1508_05511.remark_D_without_residue_section`,
  `Papers.arxiv_1508_05511.remark_D_without_any_residue_section`: Section 3 remark
  constructing a standard smooth `A`-algebra `D_Z` without assuming residue-field sections
  `k' ⊂ A'` or `k ⊂ A`.
* `Papers.arxiv_1508_05511.theorem_m_of_smooth_factor`,
  `Papers.arxiv_1508_05511.theorem_m_section3`, `Papers.arxiv_1508_05511.theorem_m`:
  Theorem 3 factoring any `A`-algebra map `A[Y]/I →ₐ[A] A'` through a Popescu standard
  smooth `A`-algebra `A[Y']/I'`.
* `Papers.arxiv_1508_05511.theorem_gnd`,
  `Papers.arxiv_1508_05511.theorem_gnd_of_dim_one_local_domain`: Introduction Theorem 1
  (General Néron Desingularization) and its specialization to Section 1.

## Source correspondence

* Introduction (`main.tex:235-236`): `theorem_gnd`, `theorem_gnd_of_dim_one_local_domain`.
* Section 3 (`main.tex:393-404`): `lemma_D_smooth_factorization`, `lemma_D_bar_factorization`,
  `adicCompletion_quotientEquiv`, `remark_adicCompletion_D_eq_base`,
  `remark_D_without_residue_section`, `remark_D_without_any_residue_section`.
* Section 1 & Section 3 (`main.tex:260-261`, `524-555`): `theorem_m_of_smooth_factor`,
  `theorem_m_section3`, `theorem_m`.

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_1508_05511

open MvPolynomial IsLocalRing TensorProduct

section PrivateHelpers

private lemma isStandardSmooth_away_span_minor {A : Type u} [CommRing A] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) A) (σ : Fin r ↪ Fin m) (t : MvPolynomial (Fin m) A) :
    let I : Ideal (MvPolynomial (Fin m) A) := Ideal.span (Set.range f)
    let M : MvPolynomial (Fin m) A := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i))
    Algebra.IsStandardSmooth A (Localization.Away (Ideal.Quotient.mk I (M * t))) := by
  classical
  intro I M
  let B := MvPolynomial (Fin m) A ⧸ I
  let D := Localization.Away (Ideal.Quotient.mk I (M * t))
  let f' : Fin (r + 1) → MvPolynomial (Fin (m + 1)) A :=
    Fin.snoc (fun i ↦ rename Fin.castSucc (f i))
      (X (Fin.last m) * rename Fin.castSucc (M * t) - 1)
  let I' : Ideal (MvPolynomial (Fin (m + 1)) A) := Ideal.span (Set.range f')
  let B' := MvPolynomial (Fin (m + 1)) A ⧸ I'
  let Φ₀ : MvPolynomial (Fin (m + 1)) A →ₐ[A] D :=
    aeval (Fin.snoc (fun j ↦ algebraMap B D (Ideal.Quotient.mk I (X j)))
      (IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t))))
  have hΦ₀_cast : ∀ p : MvPolynomial (Fin m) A,
      Φ₀ (rename Fin.castSucc p) = algebraMap B D (Ideal.Quotient.mk I p) :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext
      (f := Φ₀.comp (rename Fin.castSucc))
      (g := (IsScalarTower.toAlgHom A B D).comp (Ideal.Quotient.mkₐ A I)) fun j ↦ by
        simp only [Φ₀, AlgHom.comp_apply, rename_X, aeval_X, Fin.snoc_castSucc,
          IsScalarTower.coe_toAlgHom']; rfl)
  have hΦ₀_ker : I' ≤ RingHom.ker Φ₀.toRingHom := by
    rw [Ideal.span_le, Set.range_subset_iff]; intro i
    cases i using Fin.lastCases with
    | cast i =>
      change Φ₀ (f' i.castSucc) = 0
      rw [show f' i.castSucc = rename Fin.castSucc (f i) from Fin.snoc_castSucc _ _ _, hΦ₀_cast,
        (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (Ideal.subset_span ⟨i, rfl⟩), map_zero]
    | last =>
      change Φ₀ (f' (Fin.last r)) = 0
      have hf_last : f' (Fin.last r) = X (Fin.last m) * rename Fin.castSucc (M * t) - 1 := by
        simp [f']
      have hprod : Φ₀ (X (Fin.last m) * rename Fin.castSucc (M * t)) = 1 :=
        (map_mul Φ₀ _ _).trans ((congrArg₂ (· * ·)
          (by simp [Φ₀] : Φ₀ (X (Fin.last m)) =
            IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t)))
          (hΦ₀_cast (M * t))).trans ((mul_comm _ _).trans (IsLocalization.Away.mul_invSelf _)))
      exact (congrArg Φ₀ hf_last).trans
        ((map_sub Φ₀ _ _).trans (by rw [hprod, map_one Φ₀, sub_self]))
  let Φ : B' →ₐ[A] D := Ideal.Quotient.liftₐ I' Φ₀ hΦ₀_ker
  let ψ₀ : B →ₐ[A] B' :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ A I').comp (rename Fin.castSucc)) fun p hp ↦ by
      change Ideal.Quotient.mk I' (rename Fin.castSucc p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hsub : Ideal.map (rename Fin.castSucc) I ≤ I' := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩
      exact hsub (Ideal.mem_map_of_mem _ hp)
  have hZ_unit : Ideal.Quotient.mk I' (X (Fin.last m)) * ψ₀ (Ideal.Quotient.mk I (M * t)) = 1 := by
    change Ideal.Quotient.mk I' (X (Fin.last m)) *
      Ideal.Quotient.mk I' (rename Fin.castSucc (M * t)) = 1
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I'), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.subset_span ⟨Fin.last r, ?_⟩
    simp [f']
  have hu : IsUnit (ψ₀ (Ideal.Quotient.mk I (M * t))) :=
    ⟨⟨ψ₀ (Ideal.Quotient.mk I (M * t)), Ideal.Quotient.mk I' (X (Fin.last m)),
      (mul_comm _ _).trans hZ_unit, hZ_unit⟩, rfl⟩
  let Ψ : D →ₐ[A] B' := IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I (M * t)) hu
  have hΦΨ : Φ.comp Ψ = AlgHom.id A D := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (R := B) (.powers (Ideal.Quotient.mk I (M * t)))
    apply Ideal.Quotient.ringHom_ext; refine RingHom.ext fun p ↦ ?_
    change Φ (Ψ (algebraMap B D (Ideal.Quotient.mk I p))) = algebraMap B D (Ideal.Quotient.mk I p)
    rw [show Ψ (algebraMap B D (Ideal.Quotient.mk I p)) = ψ₀ (Ideal.Quotient.mk I p) by
      dsimp only [Ψ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl]
    exact hΦ₀_cast p
  have hΨΦ : Ψ.comp Φ = AlgHom.id A B' := by
    apply AlgHom.toRingHom_injective; apply Ideal.Quotient.ringHom_ext
    refine MvPolynomial.ringHom_ext (fun a ↦ (Ψ.comp Φ).commutes a) fun j ↦ ?_
    cases j using Fin.lastCases with
    | cast j =>
      rw [← rename_X Fin.castSucc j]
      change Ψ (Φ (Ideal.Quotient.mk I' (rename Fin.castSucc (X j)))) =
        Ideal.Quotient.mk I' (rename Fin.castSucc (X j))
      rw [show Φ (Ideal.Quotient.mk I' (rename Fin.castSucc (X j))) =
        Φ₀ (rename Fin.castSucc (X j)) from rfl, hΦ₀_cast]
      dsimp only [Ψ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
    | last =>
      change Ψ (Φ (Ideal.Quotient.mk I' (X (Fin.last m)))) =
        Ideal.Quotient.mk I' (X (Fin.last m))
      rw [show Φ (Ideal.Quotient.mk I' (X (Fin.last m))) =
        IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t)) by
          change Φ₀ (X (Fin.last m)) = _; simp [Φ₀]]
      apply hu.mul_left_cancel
      have h1 : ψ₀ (Ideal.Quotient.mk I (M * t)) =
          Ψ (algebraMap B D (Ideal.Quotient.mk I (M * t))) :=
        (IsLocalization.Away.lift_eq (Ideal.Quotient.mk I (M * t)) hu _).symm
      have hmul_inv : algebraMap B D (Ideal.Quotient.mk I (M * t)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t)) = 1 :=
        IsLocalization.Away.mul_invSelf _
      have h2 : ψ₀ (Ideal.Quotient.mk I (M * t)) *
          Ψ (IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t))) = 1 := by
        calc ψ₀ (Ideal.Quotient.mk I (M * t)) *
              Ψ (IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t)))
            = Ψ (algebraMap B D (Ideal.Quotient.mk I (M * t))) *
                Ψ (IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t))) := by rw [h1]
          _ = Ψ (algebraMap B D (Ideal.Quotient.mk I (M * t)) *
                IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * t))) := (Ψ.map_mul _ _).symm
          _ = Ψ 1 := congrArg Ψ hmul_inv
          _ = 1 := map_one Ψ
      exact h2.trans ((mul_comm _ _).trans hZ_unit).symm
  let f_mem : Fin (r + 1) → I' := fun i ↦ ⟨f' i, Ideal.subset_span ⟨i, rfl⟩⟩
  let σ' : Fin (r + 1) ↪ Fin (m + 1) :=
    ⟨Fin.snoc (fun j : Fin r ↦ (σ j).castSucc) (Fin.last m), fun a b hab ↦ by
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (Fin.castSucc_lt_last _).ne
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (Fin.castSucc_lt_last _).ne
      · simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (σ.injective (Fin.castSucc_injective _ hab))⟩
  have hσ'_cast : ∀ j : Fin r, σ' j.castSucc = (σ j).castSucc := fun j ↦
    Fin.snoc_castSucc (α := fun _ ↦ Fin (m + 1)) (Fin.last m) (fun i ↦ (σ i).castSucc) j
  have hσ'_last : σ' (Fin.last r) = Fin.last m :=
    Fin.snoc_last (α := fun _ ↦ Fin (m + 1)) (Fin.last m) (fun i ↦ (σ i).castSucc)
  have hN' : (1 : MvPolynomial (Fin (m + 1)) A) ∈
      (Ideal.span (Set.range fun i ↦ (f_mem i).1)).colon I' := by
    rw [Submodule.mem_colon]; intro q hq; rwa [smul_eq_mul, one_mul]
  have hdet : Matrix.det (Matrix.of fun i j : Fin (r + 1) ↦ pderiv (σ' j) (f_mem i).1) =
      rename Fin.castSucc (M * (M * t)) := by
    let J₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (m + 1)) A) :=
      Matrix.of fun i j ↦ pderiv (σ' j) (f' i)
    change J₁.det = _
    rw [Matrix.det_succ_column J₁ (Fin.last r), Fin.sum_univ_castSucc]
    have hlast_var : ∀ p : MvPolynomial (Fin m) A,
        pderiv (Fin.last m) (rename Fin.castSucc p) = 0 := fun p ↦ by
      apply pderiv_eq_zero_of_notMem_vars; intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc p hmem)
      exact (Fin.castSucc_lt_last j).ne hj
    have htop0 : ∑ i : Fin r, (-1 : MvPolynomial (Fin (m + 1)) A) ^
        (i.castSucc.val + (Fin.last r).val) * J₁ i.castSucc (Fin.last r) *
        (J₁.submatrix i.castSucc.succAbove (Fin.last r).succAbove).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [J₁, Matrix.of_apply, hσ'_last, f', Fin.snoc_castSucc, hlast_var,
          mul_zero, zero_mul]
    have hsign : (-1 : MvPolynomial (Fin (m + 1)) A) ^
        ((Fin.last r).val + (Fin.last r).val) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hlast : J₁ (Fin.last r) (Fin.last r) = rename Fin.castSucc (M * t) := by
      simp only [J₁, Matrix.of_apply, hσ'_last, f', Fin.snoc_last]
      rw [map_sub, pderiv_one, sub_zero, pderiv_mul, pderiv_X_self, hlast_var, mul_zero,
        add_zero, one_mul]
    have hsub : (J₁.submatrix (Fin.last r).succAbove (Fin.last r).succAbove).det =
        rename Fin.castSucc M := by
      let rfn := (rename Fin.castSucc : MvPolynomial (Fin m) A →ₐ[A] _).toRingHom
      have hmat : J₁.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
          rfn.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i)) := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, J₁, Matrix.of_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, hσ'_cast, f', Fin.snoc_castSucc, rfn]
        exact pderiv_rename (Fin.castSucc_injective m) (σ j) (f i)
      rw [hmat, ← RingHom.map_det rfn]; rfl
    rw [htop0, zero_add, hsign, one_mul, hlast, hsub, ← map_mul, mul_comm]
  have hu' : IsUnit (Ideal.Quotient.mk I'
      (Matrix.det (Matrix.of fun i j : Fin (r + 1) ↦ pderiv (σ' j) (f_mem i).1) * 1)) := by
    rw [mul_one, hdet]
    let e := AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ
    have he_img : e (Ideal.Quotient.mk I' (rename Fin.castSucc (M * (M * t)))) =
        algebraMap B D (Ideal.Quotient.mk I M) * algebraMap B D (Ideal.Quotient.mk I (M * t)) := by
      have h1 := (Ideal.Quotient.mk I).map_mul M (M * t)
      have h2 := (algebraMap B D).map_mul (Ideal.Quotient.mk I M) (Ideal.Quotient.mk I (M * t))
      change Φ₀ (rename Fin.castSucc (M * (M * t))) = _; rw [hΦ₀_cast, h1, h2]
    have huMt : IsUnit (algebraMap B D (Ideal.Quotient.mk I (M * t))) :=
      IsLocalization.Away.algebraMap_isUnit _
    have huM : IsUnit (algebraMap B D (Ideal.Quotient.mk I M)) := by
      have h1 := (Ideal.Quotient.mk I).map_mul M t
      have h2 := (algebraMap B D).map_mul (Ideal.Quotient.mk I M) (Ideal.Quotient.mk I t)
      have huMt' : IsUnit (algebraMap B D (Ideal.Quotient.mk I M) *
          algebraMap B D (Ideal.Quotient.mk I t)) := by
        convert huMt using 1
        exact h2.symm.trans (congrArg (algebraMap B D) h1.symm)
      exact (IsUnit.mul_iff.mp huMt').1
    exact (RingHom.isUnit_map e.symm.toRingHom (he_img ▸ huM.mul huMt)).elim fun u hu_eq ↦
      ⟨u, by simpa using hu_eq⟩
  have _ : Algebra.IsStandardSmooth A B' := isStandardSmooth_of_single_minor f_mem σ' hN' hu'
  exact Algebra.IsStandardSmooth.of_algEquiv (R := A) (AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ)

private lemma exists_fin_tmul_sum {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (u : R ⊗[k] S) :
    ∃ (M : ℕ) (c : Fin M → R) (a : Fin M → S), u = ∑ s : Fin M, c s ⊗ₜ[k] a s := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  | add _ _ hu₁ hu₂ =>
    obtain ⟨M₁, c₁, a₁, h₁⟩ := hu₁
    obtain ⟨M₂, c₂, a₂, h₂⟩ := hu₂
    refine ⟨M₁ + M₂, Fin.append c₁ c₂, Fin.append a₁ a₂, ?_⟩
    rw [h₁, h₂, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left, Fin.append_right]

private lemma map_maximalIdeal_quotient {R : Type*} [CommRing R] [IsLocalRing R]
    (J : Ideal R) [IsLocalRing (R ⧸ J)] :
    (maximalIdeal R).map (Ideal.Quotient.mk J) = maximalIdeal (R ⧸ J) := by
  have _ : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  rw [← IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk J)]
  exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _

private lemma residue_comp_algebraMap_quotient_surjective {k R : Type*} [Field k]
    [CommRing R] [IsLocalRing R] [Algebra k R] (J : Ideal R) [IsLocalRing (R ⧸ J)]
    (hsurj : Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R))) :
    Function.Surjective ((IsLocalRing.residue (R ⧸ J)).comp (algebraMap k (R ⧸ J))) := by
  intro x
  obtain ⟨q, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue R r)
  have hdiff : algebraMap k R c - r ∈ maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]; exact hc
  refine ⟨c, ?_⟩
  change IsLocalRing.residue (R ⧸ J) (Ideal.Quotient.mk J (algebraMap k R c)) =
    IsLocalRing.residue (R ⧸ J) (Ideal.Quotient.mk J r)
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← map_sub,
    ← map_maximalIdeal_quotient J]
  exact Ideal.mem_map_of_mem _ hdiff

private lemma isUnit_of_sub_mem_span_X {D : Type u} {A' : Type v} [CommRing D] [CommRing A']
    [IsLocalRing A'] [Algebra D A'] {n : ℕ} (t : Fin n → A')
    (ht : ∀ j : Fin n, t j ∈ maximalIdeal A') (q : MvPolynomial (Fin n) D) (c : D)
    (hc : IsUnit (algebraMap D A' c))
    (hq : q - C c ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) D))) :
    IsUnit (aeval t q) := by
  have hker : Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) D)) ≤
      (maximalIdeal A').comap (aeval t).toRingHom := by
    rw [Ideal.span_le, Set.range_subset_iff]; intro j; simpa using ht j
  have hmem : aeval t q - algebraMap D A' c ∈ maximalIdeal A' := by
    simpa [map_sub, aeval_C] using hker hq
  rw [← IsLocalRing.notMem_maximalIdeal]; intro hqm
  exact (IsLocalRing.notMem_maximalIdeal.mpr hc) (by simpa using (maximalIdeal A').sub_mem hqm hmem)

end PrivateHelpers

section Section3LemmaD

/-- **Section 3 Lemma 13** (`main.tex:393-397`): under the Section 1 hypotheses (`A, A'`
1-dimensional Noetherian local domains over `ℚ`, flat local map with `m A' = m'`, and compatible
coefficient fields `k ⊂ A`, `k' ⊂ A'`), for any nonzero `d ∈ maximalIdeal A` and any `A`-algebra
map `v : A[Y]/I →ₐ[A] A'`, there exists a standard smooth `A`-algebra `D`, an `A`-algebra
morphism `w : D →ₐ[A] A'`, and `y' : Fin n → D` satisfying `I(y') ⊆ d^3 D` and
`v(Y_j) ≡ w(y'_j) mod d^3 A'`. -/
theorem lemma_D_smooth_factorization
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra ℚ A] (hdimA : ringKrullDim A = 1)
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A']
    [Module.Flat A A'] (hdimA' : ringKrullDim A' = 1)
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    {k k' : Type*} [Field k] [Field k'] [Algebra k A] [Algebra k' A'] [Algebra k k']
    (hsurj_k : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A)))
    (hsurj_k' : Function.Surjective ((IsLocalRing.residue A').comp (algebraMap k' A')))
    (hcomm : ∀ c : k, algebraMap A A' (algebraMap k A c) = algebraMap k' A' (algebraMap k k' c))
    {d : A} (hd0 : d ≠ 0) (hdm : d ∈ maximalIdeal A)
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)} (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A D) (w : D →ₐ[A] A') (y' : Fin n → D),
      Algebra.IsStandardSmooth A D ∧
        (∀ p ∈ I, MvPolynomial.eval y' (MvPolynomial.map (algebraMap A D) p) ∈
          Ideal.span {algebraMap A D (d ^ 3)}) ∧
        (∀ j : Fin n, v (Ideal.Quotient.mk I (MvPolynomial.X j)) - w (y' j) ∈
          Ideal.span {algebraMap A A' (d ^ 3)}) := by
  classical
  let Ā := A ⧸ Ideal.span {d ^ 3}
  let Ā' := A' ⧸ Ideal.span {algebraMap A A' (d ^ 3)}
  let mkĀ : A →+* Ā := Ideal.Quotient.mk (Ideal.span {d ^ 3})
  let mkĀ' : A' →+* Ā' := Ideal.Quotient.mk (Ideal.span {algebraMap A A' (d ^ 3)})
  have hd3_ne : d ^ 3 ≠ 0 := pow_ne_zero 3 hd0
  have hd3_mem : d ^ 3 ∈ maximalIdeal A := by
    rw [pow_succ]; exact (maximalIdeal A).mul_mem_left _ hdm
  have _ : IsLocalHom (algebraMap A A') :=
    ((IsLocalRing.local_hom_tfae (algebraMap A A')).out 3 1).mp (le_of_eq hm)
  have _ : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hd3'_ne : algebraMap A A' (d ^ 3) ≠ 0 := fun h0 ↦
    hd3_ne ((FaithfulSMul.algebraMap_injective A A') (by simpa using h0))
  have hd3'_mem : algebraMap A A' (d ^ 3) ∈ maximalIdeal A' :=
    hm ▸ Ideal.mem_map_of_mem _ hd3_mem
  obtain ⟨hloc_Ā, _, N_nil, hnil_Ā⟩ :=
    artinian_quotient_of_dim_one_local_domain hdimA hd3_ne hd3_mem
  obtain ⟨hloc_Ā', _, _, _⟩ :=
    artinian_quotient_of_dim_one_local_domain hdimA' hd3'_ne hd3'_mem
  let _ : IsLocalRing Ā := hloc_Ā
  let _ : IsLocalRing Ā' := hloc_Ā'
  let φĀ : Ā →+* Ā' :=
    Ideal.Quotient.lift (Ideal.span {d ^ 3}) (mkĀ'.comp (algebraMap A A')) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkĀ' (algebraMap A A' (d ^ 3 * r)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let _ : Algebra Ā Ā' := RingHom.toAlgebra φĀ
  have hflat_ĀĀ' : Module.Flat Ā Ā' := by
    have hmap_eq : (Ideal.span {d ^ 3} : Ideal A).map (algebraMap A A') =
        Ideal.span {algebraMap A A' (d ^ 3)} := by rw [Ideal.map_span, Set.image_singleton]
    let e_qt := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A' (Ideal.span {d ^ 3} : Ideal A)
    let e_ring : Ā' ≃+* Ā ⊗[A] A' := (Ideal.quotEquivOfEq hmap_eq.symm).trans e_qt.toRingEquiv
    have he_comm : ∀ x : Ā, e_ring (algebraMap Ā Ā' x) = algebraMap Ā (Ā ⊗[A] A') x := by
      intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change e_qt (Ideal.Quotient.mk ((Ideal.span {d ^ 3}).map (algebraMap A A'))
        (algebraMap A A' a)) = (Ideal.Quotient.mk (Ideal.span {d ^ 3}) a) ⊗ₜ[A] (1 : A')
      rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
        ← Algebra.TensorProduct.tmul_one_eq_one_tmul]; rfl
    let e_lin : Ā' ≃ₗ[Ā] Ā ⊗[A] A' :=
      { e_ring.toAddEquiv with
        map_smul' := fun r x ↦ by
          dsimp; rw [Algebra.smul_def, map_mul, he_comm, ← Algebra.smul_def] }
    have _ : Module.Flat Ā (Ā ⊗[A] A') := Module.Flat.baseChange A Ā A'
    exact Module.Flat.of_linearEquiv e_lin
  have hcomm_bar : ∀ c : k,
      algebraMap Ā Ā' (algebraMap k Ā c) = algebraMap k' Ā' (algebraMap k k' c) := fun c ↦ by
    change mkĀ' (algebraMap A A' (algebraMap k A c)) = mkĀ' (algebraMap k' A' (algebraMap k k' c))
    rw [hcomm c]
  have hm_bar : (maximalIdeal Ā).map (algebraMap Ā Ā') = maximalIdeal Ā' := by
    rw [← map_maximalIdeal_quotient (Ideal.span {d ^ 3}), Ideal.map_map]
    have hcomp : (algebraMap Ā Ā').comp mkĀ = mkĀ'.comp (algebraMap A A') := rfl
    rw [hcomp, ← Ideal.map_map, hm, map_maximalIdeal_quotient]
  let e : k' ⊗[k] Ā ≃+* Ā' :=
    tensorResidueRingEquiv hcomm_bar hm_bar ⟨N_nil, hnil_Ā⟩
      (residue_comp_algebraMap_quotient_surjective (Ideal.span {d ^ 3}) hsurj_k)
      (residue_comp_algebraMap_quotient_surjective
        (Ideal.span {algebraMap A A' (d ^ 3)}) hsurj_k')
  have he_tmul : ∀ (c : k') (a : Ā), e (c ⊗ₜ[k] a) = algebraMap k' Ā' c * algebraMap Ā Ā' a :=
    fun c a ↦ tensorResidueRingEquiv_tmul hcomm_bar hm_bar ⟨N_nil, hnil_Ā⟩ _ _ c a
  choose M_fn c_fn a_fn h_sum using fun j : Fin n ↦
    exists_fin_tmul_sum (e.symm (mkĀ' (v (Ideal.Quotient.mk I (X j)))))
  let S₀ : Finset k' := Finset.univ.biUnion fun j : Fin n ↦ Finset.univ.image (c_fn j)
  let m : ℕ := S₀.card
  let eS₀ : S₀ ≃ Fin m := S₀.equivFin
  let c_enum : Fin m → k' := fun ν ↦ (eS₀.symm ν).1
  let R_S : Subalgebra k k' := Algebra.adjoin k (S₀ : Set k')
  let ψ : MvPolynomial (Fin m) k →ₐ[k] R_S :=
    aeval fun ν : Fin m ↦ (⟨c_enum ν, Algebra.subset_adjoin (eS₀.symm ν).2⟩ : R_S)
  have hψ_surj : Function.Surjective ψ := fun ⟨x, hx⟩ ↦ by
    have hx' := Algebra.adjoin_le (R := k) (A := k') (s := (S₀ : Set k'))
      (S := (R_S.val.comp ψ).range) (fun z hz ↦ ⟨X (eS₀ ⟨z, hz⟩), by simp [ψ, c_enum]⟩) hx
    obtain ⟨q, hq⟩ := hx'
    exact ⟨q, Subtype.ext hq⟩
  let J_bar : Ideal (MvPolynomial (Fin m) k) := RingHom.ker ψ.toRingHom
  have _ : J_bar.IsPrime := RingHom.ker_isPrime _
  have hJ_comap : J_bar.comap MvPolynomial.C = ⊥ := by
    rw [eq_bot_iff]; intro a ha
    exact (algebraMap k R_S).injective (by simpa [J_bar, ψ] using ha)
  let _ : CharZero A := (RingHom.charZero_iff (algebraMap ℚ A).injective).mp inferInstance
  let _ : CharZero k := (RingHom.charZero_iff (algebraMap k A).injective).mpr inferInstance
  let _ : Algebra ℚ k := RingHom.toAlgebra (Rat.castHom k)
  obtain ⟨r, _, ω_k, σ, τ_k, hτ_k, hρτ_k⟩ := exists_minor_colon_ne_zero_of_prime J_bar hJ_comap
  let ω : Fin r → MvPolynomial (Fin m) A := fun i ↦ MvPolynomial.map (algebraMap k A) (ω_k i).1
  let τ : MvPolynomial (Fin m) A := MvPolynomial.map (algebraMap k A) τ_k
  let I_ω : Ideal (MvPolynomial (Fin m) A) := Ideal.span (Set.range ω)
  let ρ : MvPolynomial (Fin m) A := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (ω i))
  let ρ_k : MvPolynomial (Fin m) k :=
    Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (ω_k i).1)
  have hρ_eq : ρ = MvPolynomial.map (algebraMap k A) ρ_k := by
    let mkA : MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) A := MvPolynomial.map (algebraMap k A)
    have hmat : Matrix.of (fun i j : Fin r ↦ pderiv (σ j) (ω i)) =
        mkA.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (ω_k i).1) := by
      refine Matrix.ext fun i j ↦ ?_; simp [ω, mkA, pderiv_map]
    change (Matrix.of (fun i j : Fin r ↦ pderiv (σ j) (ω i))).det = mkA ρ_k
    rw [hmat, ← RingHom.map_det mkA]
  let B_ω := MvPolynomial (Fin m) A ⧸ I_ω
  let D : Type u := Localization.Away (Ideal.Quotient.mk I_ω (ρ * τ))
  have hstd_D : Algebra.IsStandardSmooth A D := isStandardSmooth_away_span_minor ω σ τ
  let w_poly : MvPolynomial (Fin m) A →ₐ[A] A' :=
    aeval fun ν : Fin m ↦ algebraMap k' A' (c_enum ν)
  have hw_map : ∀ q : MvPolynomial (Fin m) k,
      w_poly (MvPolynomial.map (algebraMap k A) q) = algebraMap k' A' (R_S.val (ψ q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp only [map_C, w_poly, ψ, aeval_C]; rw [hcomm a]; rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p ν hp => simp [map_mul, hp, w_poly, ψ]
  have hw_ker : I_ω ≤ RingHom.ker w_poly.toRingHom := by
    rw [Ideal.span_le, Set.range_subset_iff]; intro i
    change w_poly (ω i) = 0
    rw [hw_map, show ψ (ω_k i).1 = 0 from (ω_k i).2, map_zero, map_zero]
  let w_quot : B_ω →ₐ[A] A' := Ideal.Quotient.liftₐ I_ω w_poly hw_ker
  have hw_unit : IsUnit (w_quot (Ideal.Quotient.mk I_ω (ρ * τ))) := by
    change IsUnit (w_poly (ρ * τ))
    rw [hρ_eq, ← map_mul, hw_map]
    exact RingHom.isUnit_map (algebraMap k' A')
      (Ne.isUnit fun h0 ↦ hρτ_k (RingHom.mem_ker.mpr (Subtype.ext h0)))
  let w : D →ₐ[A] A' := IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I_ω (ρ * τ)) hw_unit
  choose a_lift ha_lift_eq using fun j (s : Fin (M_fn j)) ↦ Ideal.Quotient.mk_surjective (a_fn j s)
  let idx : ∀ j (s : Fin (M_fn j)), Fin m := fun j s ↦
    eS₀ ⟨c_fn j s, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _
      (Finset.mem_univ s)⟩⟩
  let y' : Fin n → D := fun j ↦
    ∑ s : Fin (M_fn j), algebraMap A D (a_lift j s) *
      algebraMap B_ω D (Ideal.Quotient.mk I_ω (X (idx j s)))
  have hy'_w : ∀ j : Fin n, v (Ideal.Quotient.mk I (X j)) - w (y' j) ∈
      Ideal.span {algebraMap A A' (d ^ 3)} := by
    intro j; rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hwy' : mkĀ' (w (y' j)) = e (e.symm (mkĀ' (v (Ideal.Quotient.mk I (X j))))) := by
      rw [h_sum j, map_sum]; simp only [map_sum, map_mul, AlgHom.commutes]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hX : w (algebraMap B_ω D (Ideal.Quotient.mk I_ω (X (idx j s)))) =
          algebraMap k' A' (c_fn j s) := by
        dsimp only [w]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
        change w_poly (X (idx j s)) = _; simp [w_poly, c_enum, idx]
      rw [hX, he_tmul, mul_comm (algebraMap k' Ā' (c_fn j s)), ← ha_lift_eq j s]; rfl
    exact (e.apply_symm_apply _).symm.trans hwy'.symm
  have hpoly_zero : ∀ f : MvPolynomial (Fin m) A, mkĀ' (w_poly f) = 0 →
      algebraMap B_ω D (Ideal.Quotient.mk I_ω f) ∈ Ideal.span {algebraMap A D (d ^ 3)} := by
    intro f hf0
    let e_ten : Ā ⊗[k] (MvPolynomial (Fin m) k ⧸ J_bar) ≃ₐ[Ā] Ā ⊗[k] R_S :=
      Algebra.TensorProduct.congr AlgEquiv.refl (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)
    let J_inc : Ideal (Ā ⊗[k] MvPolynomial (Fin m) k) :=
      J_bar.map (Algebra.TensorProduct.includeRight (A := Ā) (R := k)).toRingHom
    let e_q : ((Ā ⊗[k] MvPolynomial (Fin m) k) ⧸ J_inc) ≃ₐ[Ā]
        Ā ⊗[k] (MvPolynomial (Fin m) k ⧸ J_bar) :=
      (Algebra.TensorProduct.tensorQuotientEquiv (R := k) Ā (MvPolynomial (Fin m) k) Ā J_bar).symm
    let e_mv := (MvPolynomial.algebraTensorAlgEquiv k Ā (σ := Fin m)).symm
    let incl : Ā ⊗[k] R_S →ₐ[Ā] Ā ⊗[k] k' := Algebra.TensorProduct.map (AlgHom.id Ā Ā) R_S.val
    let comm_ten := Algebra.TensorProduct.comm k Ā k'
    have hdiag : ∀ q : MvPolynomial (Fin m) A,
        e (comm_ten (incl (e_ten (e_q (Ideal.Quotient.mk J_inc
          (e_mv (MvPolynomial.map mkĀ q))))))) = mkĀ' (w_poly q) := by
      let lhs : MvPolynomial (Fin m) A →+* Ā' :=
        e.toRingHom.comp (comm_ten.toRingHom.comp (incl.toRingHom.comp (e_ten.toRingHom.comp
          (e_q.toRingHom.comp ((Ideal.Quotient.mk J_inc).comp (e_mv.toRingHom.comp
            (MvPolynomial.map mkĀ)))))))
      refine RingHom.congr_fun (f := lhs) (g := mkĀ'.comp w_poly.toRingHom)
        (MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun ν ↦ ?_))
      · simp only [lhs, RingHom.comp_apply, map_C]
        change e (comm_ten (incl (e_ten (e_q (Ideal.Quotient.mk J_inc
          (e_mv (algebraMap Ā _ (mkĀ a)))))))) = mkĀ' (w_poly (C a))
        rw [AlgEquiv.commutes, show Ideal.Quotient.mk J_inc (algebraMap Ā _ (mkĀ a)) =
            algebraMap Ā _ (mkĀ a) from rfl,
          AlgEquiv.commutes, AlgEquiv.commutes, AlgHom.commutes,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.comm_tmul,
          Algebra.algebraMap_self, RingHom.id_apply, he_tmul, map_one, one_mul]
        simp only [w_poly, aeval_C]; rfl
      · simp only [lhs, RingHom.comp_apply, map_X]
        change e (comm_ten (incl (e_ten (e_q (Ideal.Quotient.mk J_inc (e_mv (X ν))))))) =
          mkĀ' (w_poly (X ν))
        rw [show e_mv (X ν) = (1 : Ā) ⊗ₜ[k] X ν from
          MvPolynomial.algebraTensorAlgEquiv_symm_X k Ā ν]
        have heq_q : e_q (Ideal.Quotient.mk J_inc ((1 : Ā) ⊗ₜ[k] X ν)) =
            (1 : Ā) ⊗ₜ[k] Ideal.Quotient.mk J_bar (X ν) :=
          (Algebra.TensorProduct.tensorQuotientEquiv (R := k) Ā
            (MvPolynomial (Fin m) k) Ā J_bar).symm_apply_eq.mpr rfl
        rw [heq_q]
        change e (comm_ten (incl (1 ⊗ₜ[k] ψ (X ν)))) = mkĀ' (w_poly (X ν))
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.comm_tmul,
          he_tmul, map_one, mul_one]
        simp [ψ, w_poly, c_enum]; rfl
    have hincl_inj : Function.Injective incl := by
      have _ : Module.Flat k Ā := Module.Flat.of_free
      exact Module.Flat.lTensor_preserves_injective_linearMap
        (M := Ā) R_S.val.toLinearMap Subtype.val_injective
    have he_mem : e_mv (MvPolynomial.map mkĀ f) ∈ J_inc :=
      (Ideal.Quotient.eq_zero_iff_mem).mp (e_q.injective (by
        rw [map_zero]
        exact e_ten.injective (hincl_inj (comm_ten.injective (e.injective
          (by rw [hdiag f, hf0, map_zero, map_zero, map_zero, map_zero]))))))
    have hf_bar_mem : MvPolynomial.map mkĀ f ∈
        J_bar.map (MvPolynomial.map (algebraMap k Ā) :
          MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) Ā) := by
      have himg : Ideal.map (MvPolynomial.algebraTensorAlgEquiv k Ā).toRingHom J_inc =
          J_bar.map (MvPolynomial.map (algebraMap k Ā) :
            MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) Ā) := by
        rw [Ideal.map_map]; congr 1; ext q <;> simp [Algebra.smul_def]
      have h1 := Ideal.mem_map_of_mem (MvPolynomial.algebraTensorAlgEquiv k Ā).toRingHom he_mem
      rw [himg] at h1; simpa [e_mv] using h1
    have hτ_eq : MvPolynomial.map mkĀ τ = MvPolynomial.map (algebraMap k Ā) τ_k := by
      dsimp only [τ]; rw [MvPolynomial.map_map]; rfl
    have hτf_bar : MvPolynomial.map mkĀ (τ * f) ∈
        Ideal.span (Set.range fun i : Fin r ↦ MvPolynomial.map mkĀ (ω i)) := by
      rw [map_mul, hτ_eq]
      refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Ideal.zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Ideal.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx)
        hf_bar_mem
      rintro _ ⟨q, hq, rfl⟩
      have hmap_ω : Ideal.map (MvPolynomial.map (algebraMap k Ā) :
          MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) Ā)
          (Ideal.span (Set.range fun i : Fin r ↦ (ω_k i).1)) ≤
          Ideal.span (Set.range fun i : Fin r ↦ MvPolynomial.map mkĀ (ω i)) := by
        rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Ideal.subset_span ⟨i, ?_⟩; dsimp only [ω]; rw [MvPolynomial.map_map]; rfl
      have hmem := Ideal.mem_map_of_mem
        (MvPolynomial.map (algebraMap k Ā) : MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) Ā)
        ((Submodule.mem_colon.mp hτ_k) q hq)
      rw [smul_eq_mul, map_mul] at hmem
      exact hmap_ω hmem
    have himg_ω : Ideal.map (MvPolynomial.map mkĀ) I_ω =
        Ideal.span (Set.range fun i : Fin r ↦ MvPolynomial.map mkĀ (ω i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← himg_ω, Ideal.mem_map_iff_of_surjective _
      (MvPolynomial.map_surjective mkĀ Ideal.Quotient.mk_surjective)] at hτf_bar
    obtain ⟨q_ω, hq_ω, hdiff⟩ := hτf_bar
    have hdiff_mem : τ * f - q_ω ∈ Ideal.span {C (d ^ 3)} := by
      rw [(τ * f - q_ω).as_sum]; refine Ideal.sum_mem _ fun α _ ↦ ?_
      have hcoeff : mkĀ ((τ * f - q_ω).coeff α) = 0 := by
        rw [← MvPolynomial.coeff_map, map_sub, hdiff, sub_self]; simp
      obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hcoeff)
      rw [show monomial α ((τ * f - q_ω).coeff α) = C (d ^ 3) * monomial α r₀ by
        rw [hr₀, C_mul_monomial]]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    obtain ⟨h_poly, hh_poly⟩ := Ideal.mem_span_singleton.mp hdiff_mem
    have hτf_D : algebraMap B_ω D (Ideal.Quotient.mk I_ω (τ * f)) =
        algebraMap A D (d ^ 3) * algebraMap B_ω D (Ideal.Quotient.mk I_ω h_poly) := by
      have h1 : Ideal.Quotient.mk I_ω (τ * f) =
          Ideal.Quotient.mk I_ω (C (d ^ 3)) * Ideal.Quotient.mk I_ω h_poly := by
        rw [show τ * f = q_ω + C (d ^ 3) * h_poly by rw [← hh_poly]; ring,
          map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq_ω, zero_add, map_mul]
      rw [h1, map_mul]; rfl
    have hmul_D : algebraMap B_ω D (Ideal.Quotient.mk I_ω τ) *
        algebraMap B_ω D (Ideal.Quotient.mk I_ω f) ∈ Ideal.span {algebraMap A D (d ^ 3)} := by
      rw [← map_mul, ← map_mul, hτf_D]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hu_prod : IsUnit (algebraMap B_ω D (Ideal.Quotient.mk I_ω ρ) *
        algebraMap B_ω D (Ideal.Quotient.mk I_ω τ)) := by
      have h := IsLocalization.Away.algebraMap_isUnit (S := D) (Ideal.Quotient.mk I_ω (ρ * τ))
      have h1 := (Ideal.Quotient.mk I_ω).map_mul ρ τ
      have h2 := (algebraMap B_ω D).map_mul (Ideal.Quotient.mk I_ω ρ) (Ideal.Quotient.mk I_ω τ)
      convert h using 1
      exact h2.symm.trans (congrArg (algebraMap B_ω D) h1.symm)
    obtain ⟨uτ, huτ⟩ := (IsUnit.mul_iff.mp hu_prod).2
    have hres := (Ideal.span {algebraMap A D (d ^ 3)}).mul_mem_left (↑uτ⁻¹ : D) hmul_D
    simpa [← huτ, mul_assoc] using hres
  refine ⟨D, inferInstance, inferInstance, w, y', hstd_D, ?_, hy'_w⟩
  intro p hp
  let z : D := eval y' (MvPolynomial.map (algebraMap A D) p)
  obtain ⟨⟨b₀, m₀⟩, hz_eq⟩ :=
    IsLocalization.mk'_surjective (.powers (Ideal.Quotient.mk I_ω (ρ * τ))) z
  dsimp only at hz_eq; obtain ⟨K, hK⟩ := m₀.2
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b₀
  have hzw : mkĀ' (w z) = 0 := by
    have hwz : w z = aeval (fun j ↦ w (y' j)) p := by
      change w (eval y' (MvPolynomial.map (algebraMap A D) p)) = _
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := w.comp (aeval y'))
        (g := aeval fun j ↦ w (y' j)) fun j ↦ by simp) p
    rw [hwz]
    let mkĀ'_alg : A' →ₐ[A] Ā' := Ideal.Quotient.mkₐ A (Ideal.span {algebraMap A A' (d ^ 3)})
    have hcomp :
        mkĀ'_alg.comp (aeval (R := A) fun j ↦ w (y' j)) =
          mkĀ'_alg.comp (v.comp (Ideal.Quotient.mkₐ A I)) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk, mkĀ'_alg]
      rw [eq_comm, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hy'_w j)
    have h0 := AlgHom.congr_fun hcomp p
    simp only [AlgHom.comp_apply, mkĀ'_alg, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero] at h0
    exact h0
  have hmul_eq : algebraMap B_ω D (Ideal.Quotient.mk I_ω (ρ * τ)) ^ K * z =
      algebraMap B_ω D (Ideal.Quotient.mk I_ω f) := by
    rw [← hz_eq, ← map_pow, show (Ideal.Quotient.mk I_ω (ρ * τ)) ^ K = (m₀ : B_ω) from hK,
      IsLocalization.mk'_spec']
  have hw_f : mkĀ' (w_poly f) = 0 := by
    have h0 : mkĀ' (w (algebraMap B_ω D (Ideal.Quotient.mk I_ω (ρ * τ)) ^ K) * w z) =
        mkĀ' (w (algebraMap B_ω D (Ideal.Quotient.mk I_ω f))) := by
      convert congrArg (fun x : D ↦ mkĀ' (w x)) hmul_eq using 2
      exact (map_mul w _ _).symm
    rw [mkĀ'.map_mul, hzw, mul_zero] at h0
    have hw_f' : w (algebraMap B_ω D (Ideal.Quotient.mk I_ω f)) = w_poly f := by
      dsimp only [w]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
    exact (congrArg mkĀ' hw_f').symm.trans h0.symm
  obtain ⟨uK, huK⟩ := (IsLocalization.Away.algebraMap_isUnit (S := D)
    (Ideal.Quotient.mk I_ω (ρ * τ))).pow K
  have hres := (Ideal.span {algebraMap A D (d ^ 3)}).mul_mem_left (↑uK⁻¹ : D) (hpoly_zero f hw_f)
  rw [← hmul_eq, ← huK, ← mul_assoc, Units.inv_mul, one_mul] at hres
  exact hres

/-- **Section 3 Lemma 13 (modulo `d^3` tensor-factorization form)** (`main.tex:393-397`):
under the standing hypotheses of `lemma_D_smooth_factorization`, the reduced morphism
`Ā ⊗[A] B →ₐ[A] Ā'` factors through `Ā ⊗[A] D` for a standard smooth `A`-algebra `D`. -/
theorem lemma_D_bar_factorization
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra ℚ A] (hdimA : ringKrullDim A = 1)
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A']
    [Module.Flat A A'] (hdimA' : ringKrullDim A' = 1)
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    {k k' : Type*} [Field k] [Field k'] [Algebra k A] [Algebra k' A'] [Algebra k k']
    (hsurj_k : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A)))
    (hsurj_k' : Function.Surjective ((IsLocalRing.residue A').comp (algebraMap k' A')))
    (hcomm : ∀ c : k, algebraMap A A' (algebraMap k A c) = algebraMap k' A' (algebraMap k k' c))
    {d : A} (hd0 : d ≠ 0) (hdm : d ∈ maximalIdeal A)
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)} (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') :
    let Ā := A ⧸ Ideal.span {d ^ 3}
    let Ā' := A' ⧸ Ideal.span {algebraMap A A' (d ^ 3)}
    let mkĀ' : A' →ₐ[A] Ā' := Ideal.Quotient.mkₐ A (Ideal.span {algebraMap A A' (d ^ 3)})
    let φĀ : Ā →ₐ[A] Ā' := Ideal.Quotient.liftₐ (Ideal.span {d ^ 3})
      (mkĀ'.comp (Algebra.ofId A A')) fun a ha ↦ by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        change Ideal.Quotient.mk _ (algebraMap A A' (d ^ 3 * r)) = 0
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let v_bar : Ā ⊗[A] (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] Ā' :=
      Algebra.TensorProduct.lift φĀ (mkĀ'.comp v) (fun _ _ ↦ Commute.all _ _)
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A D)
      (g : Ā ⊗[A] (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] Ā ⊗[A] D)
      (w_bar : Ā ⊗[A] D →ₐ[A] Ā'),
      Algebra.IsStandardSmooth A D ∧ w_bar.comp g = v_bar := by
  intro Ā Ā' mkĀ' φĀ v_bar
  obtain ⟨D, _, _, w, y', hstd, hy'_I, hy'_w⟩ :=
    lemma_D_smooth_factorization hdimA hdimA' hm hsurj_k hsurj_k' hcomm hd0 hdm v
  let incl : MvPolynomial (Fin n) A ⧸ I →ₐ[A] Ā ⊗[A] D :=
    Ideal.Quotient.liftₐ I (aeval fun j ↦ (1 : Ā) ⊗ₜ[A] y' j) fun p hp ↦ by
      change aeval (fun j ↦ (1 : Ā) ⊗ₜ[A] y' j) p = 0
      rw [MvPolynomial.aeval_one_tmul, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hy'_I p hp)
      rw [hc, ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have h0 : algebraMap A Ā (d ^ 3) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, TensorProduct.zero_tmul]
  let g : Ā ⊗[A] (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] Ā ⊗[A] D :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft incl (fun _ _ ↦ Commute.all _ _)
  let w_bar : Ā ⊗[A] D →ₐ[A] Ā' :=
    Algebra.TensorProduct.lift φĀ (mkĀ'.comp w) (fun _ _ ↦ Commute.all _ _)
  refine ⟨D, inferInstance, inferInstance, g, w_bar, hstd, ?_⟩
  apply Algebra.TensorProduct.ext'
  intro a b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hCr : Ideal.Quotient.mk I (C r) = algebraMap A (MvPolynomial (Fin n) A ⧸ I) r := rfl
    change w_bar (g (a ⊗ₜ[A] Ideal.Quotient.mk I (C r))) =
      v_bar (a ⊗ₜ[A] Ideal.Quotient.mk I (C r))
    rw [hCr]
    dsimp only [g, w_bar, v_bar]
    simp only [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
      AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul, map_one]
  | add p q hp hq =>
    simp only [map_add, TensorProduct.tmul_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    have hmul : a ⊗ₜ[A] Ideal.Quotient.mk I (p * X j) =
        (a ⊗ₜ[A] Ideal.Quotient.mk I p) * ((1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk I (X j)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hincl_X : incl (Ideal.Quotient.mk I (X j)) = (1 : Ā) ⊗ₜ[A] y' j := by
      change aeval (fun j ↦ (1 : Ā) ⊗ₜ[A] y' j) (X j) = _; exact aeval_X _ _
    have hXj : w_bar (g ((1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk I (X j))) =
        v_bar ((1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk I (X j)) := by
      dsimp only [g, w_bar, v_bar, mkĀ']
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
        show (1 : Ā) ⊗ₜ[A] (1 : D) = 1 from rfl, one_mul, hincl_X]
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one,
        one_mul, one_mul, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hy'_w j
    rw [hmul, map_mul, map_mul, hp, AlgHom.comp_apply, hXj]

end Section3LemmaD

section Section3Remarks

/-- Quotient isomorphism `A / (d^3) ≃ₐ[A] Â / (d^3)` for the `(maximalIdeal A)`-adic completion
of a 1-dimensional Noetherian local domain (Remark 14, `main.tex:398`). -/
noncomputable def adicCompletion_quotientEquiv {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] (hdimA : ringKrullDim A = 1) {d : A} (hd0 : d ≠ 0)
    (hdm : d ∈ maximalIdeal A) :
    (A ⧸ Ideal.span {d ^ 3}) ≃ₐ[A]
      (AdicCompletion (maximalIdeal A) A ⧸
        Ideal.span {algebraMap A (AdicCompletion (maximalIdeal A) A) (d ^ 3)}) := by
  let A' := AdicCompletion (maximalIdeal A) A
  let I_d : Ideal A := Ideal.span {d ^ 3}
  have hd3_ne : d ^ 3 ≠ 0 := pow_ne_zero 3 hd0
  have hd3_mem : d ^ 3 ∈ maximalIdeal A := by
    rw [pow_succ]; exact (maximalIdeal A).mul_mem_left _ hdm
  have hI_ne_top : I_d ≠ ⊤ := fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    (eq_top_iff.mpr (htop ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hd3_mem))
  have _ : Nontrivial (A ⧸ I_d) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  let _ : IsLocalRing (A ⧸ I_d) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I_d) Ideal.Quotient.mk_surjective
  have hN_ex : ∃ N : ℕ, (maximalIdeal (A ⧸ I_d)) ^ N = ⊥ := by
    obtain ⟨_, _, N, hN⟩ := artinian_quotient_of_dim_one_local_domain hdimA hd3_ne hd3_mem
    exact ⟨N, hN⟩
  let N := hN_ex.choose
  have hN : (maximalIdeal (A ⧸ I_d)) ^ N = ⊥ := hN_ex.choose_spec
  have hmN : (maximalIdeal A) ^ N ≤ I_d := by
    intro x hx; rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmem : Ideal.Quotient.mk I_d x ∈ ((maximalIdeal A) ^ N).map (Ideal.Quotient.mk I_d) :=
      Ideal.mem_map_of_mem _ hx
    rwa [Ideal.map_pow, map_maximalIdeal_quotient, hN] at hmem
  let π : A' →ₐ[A] A ⧸ I_d :=
    (Ideal.Quotient.factorₐ A hmN).comp (AdicCompletion.evalₐ (maximalIdeal A) N)
  have hπ_surj : Function.Surjective π :=
    (Ideal.Quotient.factor_surjective hmN).comp (AdicCompletion.surjective_evalₐ (maximalIdeal A) N)
  have hker : RingHom.ker π.toRingHom = Ideal.span {algebraMap A A' (d ^ 3)} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) N x)
      have ha_mem : a ∈ I_d := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact (show Ideal.Quotient.factor hmN (Ideal.Quotient.mk _ a) = 0 by
          simpa [π, ← ha] using hx)
      have hdiff_ker : x - algebraMap A A' a ∈ (AdicCompletion.eval (maximalIdeal A) A N).ker := by
        rw [LinearMap.mem_ker, map_sub,
          ← AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal A) x (by simp),
          ← AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal A) (algebraMap A A' a) (by simp),
          ← ha, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]; simp
      rw [← AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
        Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at hdiff_ker
      have hmap_le : ((maximalIdeal A) ^ N).map (algebraMap A A') ≤
          Ideal.span {algebraMap A A' (d ^ 3)} :=
        (by rw [Ideal.map_span, Set.image_singleton] :
          I_d.map (algebraMap A A') = Ideal.span {algebraMap A A' (d ^ 3)}) ▸ Ideal.map_mono hmN
      have ha_mem' : algebraMap A A' a ∈ Ideal.span {algebraMap A A' (d ^ 3)} := by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha_mem
        rw [map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      simpa using (Ideal.span {algebraMap A A' (d ^ 3)}).add_mem (hmap_le hdiff_ker) ha_mem'
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change π (algebraMap A A' (d ^ 3)) = 0
      rw [AlgHom.commutes]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  exact ((Ideal.quotientEquivAlgOfEq A hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hπ_surj)).symm

/-- **Section 3 Remark 14** (`main.tex:398`): when
`A' = AdicCompletion (maximalIdeal A) A`, the base algebra `D = A` with `w = Algebra.ofId A A'`
satisfies the conclusion of Lemma 13. -/
theorem remark_adicCompletion_D_eq_base {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] (hdimA : ringKrullDim A = 1) {d : A} (hd0 : d ≠ 0)
    (hdm : d ∈ maximalIdeal A) {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] AdicCompletion (maximalIdeal A) A) :
    let A' := AdicCompletion (maximalIdeal A) A
    ∃ y' : Fin n → A,
      Algebra.IsStandardSmooth A A ∧
        (∀ p ∈ I, MvPolynomial.eval y' (MvPolynomial.map (algebraMap A A) p) ∈
          Ideal.span {algebraMap A A (d ^ 3)}) ∧
        (∀ j : Fin n, v (Ideal.Quotient.mk I (X j)) - Algebra.ofId A A' (y' j) ∈
          Ideal.span {algebraMap A A' (d ^ 3)}) := by
  intro A'
  let e_bar := adicCompletion_quotientEquiv hdimA hd0 hdm
  choose y' hy' using fun j : Fin n ↦ Ideal.Quotient.mk_surjective
    (e_bar.symm (Ideal.Quotient.mk (Ideal.span {algebraMap A A' (d ^ 3)})
      (v (Ideal.Quotient.mk I (X j)))))
  refine ⟨y', Algebra.IsStandardSmooth.of_algEquiv (MvPolynomial.isEmptyAlgEquiv A Empty), ?_, ?_⟩
  · intro p hp
    have hcomp_alg :
        e_bar.toAlgHom.comp ((Ideal.Quotient.mkₐ A (Ideal.span {d ^ 3})).comp (aeval y')) =
          (Ideal.Quotient.mkₐ A (Ideal.span
            {algebraMap A (AdicCompletion (maximalIdeal A) A) (d ^ 3)})).comp
            (v.comp (Ideal.Quotient.mkₐ A I)) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk, hy' j]
      exact e_bar.apply_symm_apply _
    have h0 := AlgHom.congr_fun hcomp_alg p
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero] at h0
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← Ideal.Quotient.eq_zero_iff_mem]
    exact e_bar.injective (h0.trans (map_zero e_bar).symm)
  · intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have h1 := congrArg e_bar (hy' j); rw [e_bar.apply_symm_apply] at h1
    change e_bar (algebraMap A _ (y' j)) = _ at h1; rw [e_bar.commutes] at h1; exact h1.symm

/-- **Section 3 remark without residue-field sections** (`main.tex:401-404`):
given `ω : Fin r → A[U]`, minor `ρ = det(∂ω_i/∂U_{σ j})`, `τ, γ : A[U]`, and `d : A`, the
algebra `D_Z := (A[U, Z] / (ω_i - d^3 Z_i))_{ρ τ γ}` is standard smooth over `A`, satisfies
`D_Z / d^3 D_Z ≃ₐ[A] ((A/(d^3))[U, Z] / (ω_bar))_{ρ τ γ}`, and any `A`-algebra morphism
`C := (A[U]/(ω))_{ρ τ γ} →ₐ[A] A'/d^3 A'` (into a local `A`-algebra `A'` with `d ∈ m_{A'}`)
extends to `w : D_Z →ₐ[A] A'` lifting `U_j ↦ λ_j` with `ω_i(λ) = d^3 z_i`. -/
theorem remark_D_without_residue_section
    {A : Type u} {A' : Type v} [CommRing A] [CommRing A'] [IsLocalRing A'] [Algebra A A']
    {d : A} (hd'm : algebraMap A A' d ∈ maximalIdeal A')
    {m r : ℕ} (ω : Fin r → MvPolynomial (Fin m) A) (σ : Fin r ↪ Fin m)
    (τ γ : MvPolynomial (Fin m) A) :
    let ρ : MvPolynomial (Fin m) A := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (ω i))
    let I_ω : Ideal (MvPolynomial (Fin m) A) := Ideal.span (Set.range ω)
    let C_alg := Localization.Away (Ideal.Quotient.mk I_ω (ρ * τ * γ))
    let I_Z : Ideal (MvPolynomial (Fin m ⊕ Fin r) A) :=
      Ideal.span (Set.range fun i : Fin r ↦
        rename Sum.inl (ω i) - MvPolynomial.C (d ^ 3) * X (Sum.inr i))
    let D_Z := Localization.Away (Ideal.Quotient.mk I_Z (rename Sum.inl (ρ * τ * γ)))
    let Ā := A ⧸ Ideal.span {d ^ 3}
    let mkĀ : A →+* Ā := Ideal.Quotient.mk (Ideal.span {d ^ 3})
    let I_bar : Ideal (MvPolynomial (Fin m ⊕ Fin r) Ā) :=
      Ideal.span (Set.range fun i : Fin r ↦ MvPolynomial.map mkĀ (rename Sum.inl (ω i)))
    let D_bar := Localization.Away
      (Ideal.Quotient.mk I_bar (MvPolynomial.map mkĀ (rename Sum.inl (ρ * τ * γ))))
    Algebra.IsStandardSmooth A D_Z ∧
      Nonempty ((D_Z ⧸ Ideal.span {algebraMap A D_Z (d ^ 3)}) ≃ₐ[A] D_bar) ∧
      ∀ φ_bar : C_alg →ₐ[A] (A' ⧸ Ideal.span {algebraMap A A' (d ^ 3)}),
        ∃ (w : D_Z →ₐ[A] A') (lam : Fin m → A') (z : Fin r → A'),
          (∀ i : Fin r, aeval lam (ω i) = algebraMap A A' (d ^ 3) * z i) ∧
          (∀ j : Fin m, w (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X (Sum.inl j)))) = lam j) ∧
          (∀ i : Fin r, w (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X (Sum.inr i)))) = z i) ∧
          (∀ p : MvPolynomial (Fin m) A,
            Ideal.Quotient.mk (Ideal.span {algebraMap A A' (d ^ 3)})
              (w (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (rename Sum.inl p)))) =
            φ_bar (algebraMap _ C_alg (Ideal.Quotient.mk I_ω p))) := by
  classical
  intro ρ I_ω C_alg I_Z D_Z Ā mkĀ I_bar D_bar
  have hstd : Algebra.IsStandardSmooth A D_Z := by
    let e_fin : Fin m ⊕ Fin r ≃ Fin (m + r) := finSumFinEquiv
    let e_mv := renameEquiv A e_fin
    let f_Z : Fin r → MvPolynomial (Fin (m + r)) A := fun i ↦
      e_mv (rename Sum.inl (ω i) - C (d ^ 3) * X (Sum.inr i))
    let σ_Z : Fin r ↪ Fin (m + r) :=
      σ.trans ⟨fun j ↦ e_fin (Sum.inl j), e_fin.injective.comp Sum.inl_injective⟩
    have hM_Z : Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ_Z j) (f_Z i)) =
        e_mv (rename Sum.inl ρ) := by
      let rfn : MvPolynomial (Fin m) A →+* MvPolynomial (Fin (m + r)) A :=
        e_mv.toRingHom.comp (rename Sum.inl : MvPolynomial (Fin m) A →ₐ[A] _).toRingHom
      have hmat : Matrix.of (fun i j : Fin r ↦ pderiv (σ_Z j) (f_Z i)) =
          rfn.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (ω i)) := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, f_Z, σ_Z,
          Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
        rw [show (e_mv : MvPolynomial _ A → MvPolynomial _ A) = rename e_fin from rfl,
          pderiv_rename e_fin.injective, map_sub, pderiv_C_mul, pderiv_X_of_ne (by simp),
          mul_zero, sub_zero, pderiv_rename Sum.inl_injective]; rfl
      rw [hmat, ← RingHom.map_det rfn]; rfl
    let I_Z' : Ideal (MvPolynomial (Fin (m + r)) A) := Ideal.span (Set.range f_Z)
    have hI_map : I_Z.map e_mv.toRingHom = I_Z' := by
      refine le_antisymm ?_ ?_
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨i, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩; exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    let e_quot := Ideal.quotientEquivAlg I_Z I_Z' e_mv hI_map.symm
    have he_el : e_quot (Ideal.Quotient.mk I_Z (rename Sum.inl (ρ * τ * γ))) =
        Ideal.Quotient.mk I_Z'
          (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ_Z j) (f_Z i)) *
            e_mv (rename Sum.inl (τ * γ))) := by
      rw [hM_Z, ← map_mul, ← map_mul, mul_assoc]; rfl
    let D_Z' := Localization.Away (Ideal.Quotient.mk I_Z'
      (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ_Z j) (f_Z i)) *
        e_mv (rename Sum.inl (τ * γ))))
    have _ : Algebra.IsStandardSmooth A D_Z' :=
      isStandardSmooth_away_span_minor f_Z σ_Z (e_mv (rename Sum.inl (τ * γ)))
    let e_loc : D_Z ≃ₐ[A] D_Z' := IsLocalization.algEquivOfAlgEquiv
      (M := Submonoid.powers (Ideal.Quotient.mk I_Z (rename Sum.inl (ρ * τ * γ))))
      (T := Submonoid.powers (Ideal.Quotient.mk I_Z'
        (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ_Z j) (f_Z i)) *
          e_mv (rename Sum.inl (τ * γ)))))
      D_Z D_Z' e_quot (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers he_el)
    exact Algebra.IsStandardSmooth.of_algEquiv (R := A) e_loc.symm
  have hequiv : Nonempty ((D_Z ⧸ Ideal.span {algebraMap A D_Z (d ^ 3)}) ≃ₐ[A] D_bar) := by
    let Q_Z := D_Z ⧸ Ideal.span {algebraMap A D_Z (d ^ 3)}
    let map_mkĀ : MvPolynomial (Fin m ⊕ Fin r) A →ₐ[A] MvPolynomial (Fin m ⊕ Fin r) Ā :=
      MvPolynomial.mapAlgHom (Ideal.Quotient.mkₐ A (Ideal.span {d ^ 3}))
    let Φ₀ : MvPolynomial (Fin m ⊕ Fin r) A →ₐ[A] D_bar :=
      (IsScalarTower.toAlgHom A (MvPolynomial (Fin m ⊕ Fin r) Ā ⧸ I_bar) D_bar).comp
        ((Ideal.Quotient.mkₐ A I_bar).comp map_mkĀ)
    have hΦ₀_ker : I_Z ≤ RingHom.ker Φ₀.toRingHom := by
      rw [Ideal.span_le, Set.range_subset_iff]; intro i
      change Φ₀ (rename Sum.inl (ω i) - C (d ^ 3) * X (Sum.inr i)) = 0
      simp only [Φ₀, map_mkĀ, AlgHom.comp_apply, map_sub, map_mul, MvPolynomial.mapAlgHom_apply,
        Ideal.Quotient.mkₐ_eq_mk, map_C]
      have hd0_bar : mkĀ (d ^ 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hω_bar : Ideal.Quotient.mk I_bar (MvPolynomial.map mkĀ (rename Sum.inl (ω i))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      change algebraMap _ D_bar
          (Ideal.Quotient.mk I_bar (MvPolynomial.map mkĀ (rename Sum.inl (ω i)))) -
        algebraMap _ D_bar (Ideal.Quotient.mk I_bar (C (mkĀ (d ^ 3)))) * _ = 0
      rw [hω_bar, hd0_bar, map_zero, map_zero, map_zero, map_zero, zero_mul, sub_self]
    let Φ₁ : (MvPolynomial (Fin m ⊕ Fin r) A ⧸ I_Z) →ₐ[A] D_bar :=
      Ideal.Quotient.liftₐ I_Z Φ₀ hΦ₀_ker
    have hu_Φ₁ : IsUnit (Φ₁ (Ideal.Quotient.mk I_Z (rename Sum.inl (ρ * τ * γ)))) := by
      change IsUnit (algebraMap _ D_bar (Ideal.Quotient.mk I_bar
        (MvPolynomial.map mkĀ (rename Sum.inl (ρ * τ * γ)))))
      exact IsLocalization.Away.algebraMap_isUnit _
    let Φ₂ : D_Z →ₐ[A] D_bar := IsLocalization.Away.liftAlgHom _ hu_Φ₁
    have hΦ₂_ker : Ideal.span {algebraMap A D_Z (d ^ 3)} ≤ RingHom.ker Φ₂.toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change Φ₂ (algebraMap A D_Z (d ^ 3)) = 0
      rw [AlgHom.commutes]
      have hd0_bar : mkĀ (d ^ 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      change algebraMap _ D_bar (Ideal.Quotient.mk I_bar (C (mkĀ (d ^ 3)))) = 0
      rw [hd0_bar, map_zero, map_zero, map_zero]
    let Φ : Q_Z →ₐ[A] D_bar := Ideal.Quotient.liftₐ _ Φ₂ hΦ₂_ker
    let φ_coeff : Ā →+* Q_Z := Ideal.Quotient.lift (Ideal.span {d ^ 3}) (algebraMap A Q_Z)
      fun a ha ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
        change Ideal.Quotient.mk (Ideal.span {algebraMap A D_Z (d ^ 3)})
          (algebraMap A D_Z (d ^ 3 * c)) = 0
        rw [(algebraMap A D_Z).map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    let ψ_poly : MvPolynomial (Fin m ⊕ Fin r) Ā →+* Q_Z :=
      eval₂Hom φ_coeff fun t ↦ Ideal.Quotient.mk _ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X t)))
    have hψ_map : ∀ q : MvPolynomial (Fin m ⊕ Fin r) A,
        ψ_poly (MvPolynomial.map mkĀ q) =
          Ideal.Quotient.mk _ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z q)) := by
      let lhs : MvPolynomial (Fin m ⊕ Fin r) A →+* Q_Z := ψ_poly.comp (MvPolynomial.map mkĀ)
      let rhs : MvPolynomial (Fin m ⊕ Fin r) A →+* Q_Z :=
        (Ideal.Quotient.mk (Ideal.span {algebraMap A D_Z (d ^ 3)})).comp
          ((algebraMap _ D_Z).comp (Ideal.Quotient.mk I_Z))
      refine RingHom.congr_fun (f := lhs) (g := rhs)
        (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun t ↦ ?_)
      · simp only [lhs, rhs, RingHom.comp_apply, map_C, ψ_poly, eval₂Hom_C, φ_coeff]
        change Ideal.Quotient.mk _ (algebraMap A D_Z a) =
          Ideal.Quotient.mk _ (algebraMap _ D_Z (algebraMap A _ a))
        rw [← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin m ⊕ Fin r) A ⧸ I_Z) D_Z]
      · simp only [lhs, rhs, RingHom.comp_apply, map_X, ψ_poly, eval₂Hom_X']
    have hψ_ker : I_bar ≤ RingHom.ker ψ_poly := by
      rw [Ideal.span_le, Set.range_subset_iff]; intro i
      change ψ_poly (MvPolynomial.map mkĀ (rename Sum.inl (ω i))) = 0; rw [hψ_map]
      have hrel : Ideal.Quotient.mk I_Z (rename Sum.inl (ω i)) =
          Ideal.Quotient.mk I_Z (C (d ^ 3) * X (Sum.inr i)) := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨i, rfl⟩
      have hmul : algebraMap _ D_Z (Ideal.Quotient.mk I_Z (rename Sum.inl (ω i))) =
          algebraMap A D_Z (d ^ 3) * algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X (Sum.inr i))) := by
        rw [hrel, (Ideal.Quotient.mk I_Z).map_mul, (algebraMap _ D_Z).map_mul]
        rfl
      exact (congrArg (Ideal.Quotient.mk (Ideal.span {algebraMap A D_Z (d ^ 3)})) hmul).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    let ψ_quot := Ideal.Quotient.lift I_bar ψ_poly hψ_ker
    have hu_ψ : IsUnit (ψ_quot (Ideal.Quotient.mk I_bar
        (MvPolynomial.map mkĀ (rename Sum.inl (ρ * τ * γ))))) := by
      change IsUnit (ψ_poly _); rw [hψ_map]
      exact RingHom.isUnit_map _ (IsLocalization.Away.algebraMap_isUnit (S := D_Z) _)
    let Ψ_ring : D_bar →+* Q_Z := IsLocalization.Away.lift _ hu_ψ
    let Ψ : D_bar →ₐ[A] Q_Z :=
      { Ψ_ring with
        commutes' := fun a ↦ by
          change Ψ_ring (algebraMap _ D_bar (Ideal.Quotient.mk I_bar (C (mkĀ a)))) = _
          dsimp only [Ψ_ring]; rw [IsLocalization.Away.lift_eq]
          change ψ_poly (C (mkĀ a)) = _; rw [← map_C, hψ_map]; rfl }
    have hΦΨ : Φ.comp Ψ = AlgHom.id A D_bar := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (R := MvPolynomial (Fin m ⊕ Fin r) Ā ⧸ I_bar)
        (.powers (Ideal.Quotient.mk I_bar (MvPolynomial.map mkĀ (rename Sum.inl (ρ * τ * γ)))))
      apply Ideal.Quotient.ringHom_ext
      refine MvPolynomial.ringHom_ext (fun a ↦ by
        obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective a; exact (Φ.comp Ψ).commutes r₀) fun t ↦ ?_
      change Φ (Ψ (algebraMap _ D_bar (Ideal.Quotient.mk I_bar (X t)))) = _
      rw [show Ψ (algebraMap _ D_bar (Ideal.Quotient.mk I_bar (X t))) =
        Ideal.Quotient.mk _ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X t))) by
          change Ψ_ring _ = _; dsimp only [Ψ_ring]; rw [IsLocalization.Away.lift_eq]
          simp [ψ_quot, ψ_poly]]
      change Φ₂ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X t))) = _
      dsimp only [Φ₂]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
      change Φ₀ (X t) = _; simp [Φ₀, map_mkĀ]
    have hΨΦ : Ψ.comp Φ = AlgHom.id A Q_Z := by
      apply AlgHom.toRingHom_injective; apply Ideal.Quotient.ringHom_ext
      apply IsLocalization.ringHom_ext (R := MvPolynomial (Fin m ⊕ Fin r) A ⧸ I_Z)
        (.powers (Ideal.Quotient.mk I_Z (rename Sum.inl (ρ * τ * γ))))
      apply Ideal.Quotient.ringHom_ext
      refine MvPolynomial.ringHom_ext (fun a ↦ (Ψ.comp Φ).commutes a) fun t ↦ ?_
      change Ψ (Φ (Ideal.Quotient.mk _ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X t))))) =
        algebraMap (MvPolynomial (Fin m ⊕ Fin r) A ⧸ I_Z) Q_Z (Ideal.Quotient.mk I_Z (X t))
      rw [show Φ (Ideal.Quotient.mk _ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X t)))) =
        algebraMap _ D_bar (Ideal.Quotient.mk I_bar (X t)) by
          change Φ₂ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X t))) = _
          dsimp only [Φ₂]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
          change Φ₀ (X t) = _; simp [Φ₀, map_mkĀ]]
      change Ψ_ring _ = _
      rw [show Ψ_ring (algebraMap _ D_bar (Ideal.Quotient.mk I_bar (X t))) =
        Ideal.Quotient.mk _ (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X t))) by
          dsimp only [Ψ_ring]; rw [IsLocalization.Away.lift_eq]; simp [ψ_quot, ψ_poly]]
      exact (IsScalarTower.algebraMap_apply
        (MvPolynomial (Fin m ⊕ Fin r) A ⧸ I_Z) D_Z Q_Z _).symm
    exact ⟨AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ⟩
  refine ⟨hstd, hequiv, fun φ_bar ↦ ?_⟩
  let mkĀ' := Ideal.Quotient.mk (Ideal.span {algebraMap A A' (d ^ 3)})
  choose lam hlam using fun j : Fin m ↦
    Ideal.Quotient.mk_surjective (φ_bar (algebraMap _ C_alg (Ideal.Quotient.mk I_ω (X j))))
  have haeval_mk_alg :
      (Ideal.Quotient.mkₐ A (Ideal.span {algebraMap A A' (d ^ 3)})).comp
          (aeval (R := A) lam) =
        φ_bar.comp ((IsScalarTower.toAlgHom A (MvPolynomial (Fin m) A ⧸ I_ω) C_alg).comp
          (Ideal.Quotient.mkₐ A I_ω)) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom']
    exact hlam j
  have haeval_mk : ∀ p : MvPolynomial (Fin m) A,
      mkĀ' (aeval lam p) = φ_bar (algebraMap _ C_alg (Ideal.Quotient.mk I_ω p)) :=
    fun p ↦ AlgHom.congr_fun haeval_mk_alg p
  have hz_ex : ∀ i : Fin r, ∃ zi : A', aeval lam (ω i) = algebraMap A A' (d ^ 3) * zi := by
    intro i
    have h0 : mkĀ' (aeval lam (ω i)) = 0 := by
      rw [haeval_mk, (Ideal.Quotient.eq_zero_iff_mem (I := I_ω)).mpr (Ideal.subset_span ⟨i, rfl⟩),
        map_zero, map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  choose z hz using hz_ex
  let w_poly : MvPolynomial (Fin m ⊕ Fin r) A →ₐ[A] A' := aeval (Sum.elim lam z)
  have hw_ker : I_Z ≤ RingHom.ker w_poly.toRingHom := by
    rw [Ideal.span_le, Set.range_subset_iff]; intro i
    change w_poly (rename Sum.inl (ω i) - C (d ^ 3) * X (Sum.inr i)) = 0
    simp only [w_poly, map_sub, map_mul, aeval_rename, Sum.elim_comp_inl, aeval_C, aeval_X,
      Sum.elim_inr, hz i, sub_self]
  let w_quot := Ideal.Quotient.liftₐ I_Z w_poly hw_ker
  have hu_w : IsUnit (w_quot (Ideal.Quotient.mk I_Z (rename Sum.inl (ρ * τ * γ)))) := by
    change IsUnit (w_poly (rename Sum.inl (ρ * τ * γ)))
    rw [show w_poly (rename Sum.inl (ρ * τ * γ)) = aeval lam (ρ * τ * γ) by
      simp [w_poly, aeval_rename]]
    have hu_bar : IsUnit (mkĀ' (aeval lam (ρ * τ * γ))) := by
      rw [haeval_mk]
      exact RingHom.isUnit_map φ_bar.toRingHom (IsLocalization.Away.algebraMap_isUnit _)
    rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
    obtain ⟨y_inv, hy_inv⟩ := hu_bar.exists_right_inv
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y_inv
    have hsub : aeval lam (ρ * τ * γ) * y' - 1 ∈ Ideal.span {algebraMap A A' (d ^ 3)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy_inv, sub_self]
    have hspan_le : Ideal.span {algebraMap A A' (d ^ 3)} ≤ maximalIdeal A' := by
      rw [Ideal.span_le, Set.singleton_subset_iff, map_pow, pow_succ]
      exact (maximalIdeal A').mul_mem_left _ hd'm
    exact (IsLocalRing.maximalIdeal.isMaximal A').ne_top ((Ideal.eq_top_iff_one _).mpr (by
      simpa using (maximalIdeal A').sub_mem
        ((maximalIdeal A').mul_mem_right y' hmem) (hspan_le hsub)))
  let w : D_Z →ₐ[A] A' := IsLocalization.Away.liftAlgHom _ hu_w
  refine ⟨w, lam, z, hz, ?_, ?_, ?_⟩
  · intro j; dsimp only [w]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    change w_poly (X (Sum.inl j)) = lam j; simp [w_poly]
  · intro i; dsimp only [w]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    change w_poly (X (Sum.inr i)) = z i; simp [w_poly]
  · intro p; dsimp only [w]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    change mkĀ' (w_poly (rename Sum.inl p)) = _
    rw [show w_poly (rename Sum.inl p) = aeval lam p by simp [w_poly, aeval_rename]]
    exact haeval_mk p

/-- **Section 3 remark without residue-field sections (`k ⊄ A` case, `main.tex:403`)**:
starting from polynomials `ω₀, τ₀, γ₀` over the residue field `k = A / maximalIdeal A` without
assuming any field section `k ⊂ A` or `k' ⊂ A'`, lifting `ω₀, τ₀, γ₀` to `ω, τ, γ ∈ A[U]`
produces `D_Z := (A[U, Z] / (ω - d^3 Z))_{ρ τ γ}` that is standard smooth over `A`, satisfies
`D_Z / (d^3) ≃ₐ[A] D_bar`, and lifts any `A`-algebra map `C_bar →ₐ[A] A' / (d^3)` to
`w : D_Z →ₐ[A] A'` agreeing modulo `d^3`. -/
theorem remark_D_without_any_residue_section
    {A : Type u} {A' : Type v} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
    [Algebra A A'] {d : A} (hd'm : algebraMap A A' d ∈ maximalIdeal A')
    {m r : ℕ} (ω₀ : Fin r → MvPolynomial (Fin m) (IsLocalRing.ResidueField A))
    (σ : Fin r ↪ Fin m) (τ₀ γ₀ : MvPolynomial (Fin m) (IsLocalRing.ResidueField A)) :
    ∃ (ω : Fin r → MvPolynomial (Fin m) A) (τ γ : MvPolynomial (Fin m) A),
      (∀ i, MvPolynomial.map (IsLocalRing.residue A) (ω i) = ω₀ i) ∧
      MvPolynomial.map (IsLocalRing.residue A) τ = τ₀ ∧
      MvPolynomial.map (IsLocalRing.residue A) γ = γ₀ ∧
      let ρ : MvPolynomial (Fin m) A :=
        Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (ω i))
      let I_Z : Ideal (MvPolynomial (Fin m ⊕ Fin r) A) :=
        Ideal.span (Set.range fun i : Fin r ↦
          rename Sum.inl (ω i) - MvPolynomial.C (d ^ 3) * X (Sum.inr i))
      let D_Z := Localization.Away (Ideal.Quotient.mk I_Z (rename Sum.inl (ρ * τ * γ)))
      let Ā := A ⧸ Ideal.span {d ^ 3}
      let mkĀ : A →+* Ā := Ideal.Quotient.mk (Ideal.span {d ^ 3})
      let I_ω_bar : Ideal (MvPolynomial (Fin m) Ā) :=
        Ideal.span (Set.range fun i : Fin r ↦ MvPolynomial.map mkĀ (ω i))
      let C_bar := Localization.Away
        (Ideal.Quotient.mk I_ω_bar (MvPolynomial.map mkĀ (ρ * τ * γ)))
      let I_bar : Ideal (MvPolynomial (Fin m ⊕ Fin r) Ā) :=
        Ideal.span (Set.range fun i : Fin r ↦ MvPolynomial.map mkĀ (rename Sum.inl (ω i)))
      let D_bar := Localization.Away
        (Ideal.Quotient.mk I_bar (MvPolynomial.map mkĀ (rename Sum.inl (ρ * τ * γ))))
      Algebra.IsStandardSmooth A D_Z ∧
        Nonempty ((D_Z ⧸ Ideal.span {algebraMap A D_Z (d ^ 3)}) ≃ₐ[A] D_bar) ∧
        ∀ φ_bar : C_bar →ₐ[A] (A' ⧸ Ideal.span {algebraMap A A' (d ^ 3)}),
          ∃ (w : D_Z →ₐ[A] A') (lam : Fin m → A') (z : Fin r → A'),
            (∀ i : Fin r, aeval lam (ω i) = algebraMap A A' (d ^ 3) * z i) ∧
            (∀ j : Fin m, w (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X (Sum.inl j)))) = lam j) ∧
            (∀ i : Fin r, w (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (X (Sum.inr i)))) = z i) ∧
            (∀ p : MvPolynomial (Fin m) A,
              Ideal.Quotient.mk (Ideal.span {algebraMap A A' (d ^ 3)})
                (w (algebraMap _ D_Z (Ideal.Quotient.mk I_Z (rename Sum.inl p)))) =
              φ_bar (algebraMap _ C_bar
                (Ideal.Quotient.mk I_ω_bar (MvPolynomial.map mkĀ p)))) := by
  have hsurj : Function.Surjective
      (MvPolynomial.map (IsLocalRing.residue A) :
        MvPolynomial (Fin m) A →+* MvPolynomial (Fin m) (IsLocalRing.ResidueField A)) :=
    MvPolynomial.map_surjective _ IsLocalRing.residue_surjective
  choose ω hω using fun i ↦ hsurj (ω₀ i)
  obtain ⟨τ, hτ⟩ := hsurj τ₀
  obtain ⟨γ, hγ⟩ := hsurj γ₀
  refine ⟨ω, τ, γ, hω, hτ, hγ, ?_⟩
  intro ρ I_Z D_Z Ā mkĀ I_ω_bar C_bar I_bar D_bar
  obtain ⟨hstd, hequiv, hlift⟩ := remark_D_without_residue_section hd'm ω σ τ γ
  refine ⟨hstd, hequiv, fun φ_bar ↦ ?_⟩
  let I_ω : Ideal (MvPolynomial (Fin m) A) := Ideal.span (Set.range ω)
  let C_alg := Localization.Away (Ideal.Quotient.mk I_ω (ρ * τ * γ))
  let map_mkĀ : MvPolynomial (Fin m) A →ₐ[A] MvPolynomial (Fin m) Ā :=
    MvPolynomial.mapAlgHom (Ideal.Quotient.mkₐ A (Ideal.span {d ^ 3}))
  let q_alg : (MvPolynomial (Fin m) A ⧸ I_ω) →ₐ[A] (MvPolynomial (Fin m) Ā ⧸ I_ω_bar) :=
    Ideal.Quotient.liftₐ I_ω ((Ideal.Quotient.mkₐ A I_ω_bar).comp map_mkĀ) fun p hp ↦ by
      rw [Ideal.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, rfl⟩ := hp
      change Ideal.Quotient.mk I_ω_bar (MvPolynomial.map mkĀ (∑ i, c i * ω i)) = 0
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul, (Ideal.Quotient.mk I_ω_bar).map_mul,
        (Ideal.Quotient.eq_zero_iff_mem (I := I_ω_bar)).mpr (Ideal.subset_span ⟨i, rfl⟩),
        mul_zero]
  let q_loc : (MvPolynomial (Fin m) A ⧸ I_ω) →ₐ[A] C_bar :=
    (IsScalarTower.toAlgHom A (MvPolynomial (Fin m) Ā ⧸ I_ω_bar) C_bar).comp q_alg
  have hu_q : IsUnit (q_loc (Ideal.Quotient.mk I_ω (ρ * τ * γ))) := by
    change IsUnit (algebraMap _ C_bar
      (Ideal.Quotient.mk I_ω_bar (MvPolynomial.map mkĀ (ρ * τ * γ))))
    exact IsLocalization.Away.algebraMap_isUnit _
  let ι_C : C_alg →ₐ[A] C_bar :=
    IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I_ω (ρ * τ * γ)) hu_q
  obtain ⟨w, lam, z, hz, hw_inl, hw_inr, hcompat⟩ := hlift (φ_bar.comp ι_C)
  refine ⟨w, lam, z, hz, hw_inl, hw_inr, fun p ↦ ?_⟩
  have hcomp_p : ι_C (algebraMap _ C_alg (Ideal.Quotient.mk I_ω p)) =
      algebraMap _ C_bar (Ideal.Quotient.mk I_ω_bar (MvPolynomial.map mkĀ p)) := by
    dsimp only [ι_C]
    rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    rfl
  exact (hcompat p).trans (congrArg φ_bar hcomp_p)

end Section3Remarks

section Section3MainTheorem

/-- **Section 3 scaled-Taylor factorization (`main.tex:524-555`)**: given a single minor-colon
witness `det(∂f/∂Y_σ) * N ≡ C d mod I₁` with `0 ≠ d ∈ maximalIdeal A` and a smooth factor
`(D, w, y')` satisfying `I₁(y') ⊆ d^3 D` and `v₁(Y_j) ≡ w(y'_j) mod d^3 A'`, `v₁` factors through
the standard smooth `A`-algebra `E_{s s' s''}`. -/
theorem theorem_m_of_smooth_factor
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [Algebra A A'] [FaithfulSMul A A']
    (hm : (maximalIdeal A).map (algebraMap A A') ≤ maximalIdeal A')
    {d : A} (hd0 : d ≠ 0) (hdm : d ∈ maximalIdeal A)
    {n r : ℕ} {I₁ : Ideal (MvPolynomial (Fin n) A)}
    (v₁ : MvPolynomial (Fin n) A ⧸ I₁ →ₐ[A] A')
    (f : Fin r → I₁) (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A)
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I₁)
    (hPd : Ideal.Quotient.mk I₁ (C d) =
      Ideal.Quotient.mk I₁ (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N))
    {D : Type u} [CommRing D] [Algebra A D] [Algebra.IsStandardSmooth A D]
    (w : D →ₐ[A] A') (y' : Fin n → D)
    (hy'_I : ∀ p ∈ I₁, MvPolynomial.eval y' (MvPolynomial.map (algebraMap A D) p) ∈
      Ideal.span {algebraMap A D (d ^ 3)})
    (hy'_w : ∀ j : Fin n, v₁ (Ideal.Quotient.mk I₁ (X j)) - w (y' j) ∈
      Ideal.span {algebraMap A A' (d ^ 3)}) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E)
      (g : MvPolynomial (Fin n) A ⧸ I₁ →ₐ[A] E) (h : E →ₐ[A] A'),
      Algebra.IsStandardSmooth A E ∧ h.comp g = v₁ := by
  classical
  let d_D : D := algebraMap A D d
  let d_A' : A' := algebraMap A A' d
  let mapD : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) D := MvPolynomial.map (algebraMap A D)
  let I_D : Ideal (MvPolynomial (Fin n) D) := I₁.map mapD
  let f_D : Fin r → I_D := fun i ↦ ⟨mapD (f i).1, Ideal.mem_map_of_mem _ (f i).2⟩
  let N_D : MvPolynomial (Fin n) D := mapD N
  have hN_D : N_D ∈ (Ideal.span (Set.range fun i ↦ (f_D i).1)).colon I_D := by
    rw [Submodule.mem_colon]; intro q hq; rw [smul_eq_mul]; dsimp only [I_D] at hq
    rw [Ideal.map] at hq
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Ideal.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Ideal.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hx) hq
    rintro _ ⟨p, hp, rfl⟩
    rw [show N_D * mapD p = mapD (N * p) from (map_mul _ N p).symm]
    have hmap : Ideal.map mapD (Ideal.span (Set.range fun i ↦ (f i).1)) ≤
        Ideal.span (Set.range fun i ↦ (f_D i).1) := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨i, rfl⟩
    exact hmap (Ideal.mem_map_of_mem _ ((Submodule.mem_colon.mp hN) p hp))
  let M : MvPolynomial (Fin n) A := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
  let M_D : MvPolynomial (Fin n) D :=
    Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f_D i).1)
  have hM_D : M_D = mapD M := by
    have hmat : Matrix.of (fun i j : Fin r ↦ pderiv (σ j) (f_D i).1) =
        mapD.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) := by
      refine Matrix.ext fun i j ↦ ?_; simp [f_D, mapD, pderiv_map]
    change (Matrix.of (fun i j : Fin r ↦ pderiv (σ j) (f_D i).1)).det = mapD M
    rw [hmat, ← RingHom.map_det mapD]
  have hPd_mem : M * N - C d ∈ I₁ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hPd, sub_self]
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp (hy'_I (M * N - C d) hPd_mem)
  let s : D := 1 + d_D ^ 2 * c₀
  have hP_eval : eval y' (M_D * N_D) = d_D * s := by
    have hsub : eval y' (M_D * N_D) - d_D = eval y' (mapD (M * N - C d)) := by
      simp [hM_D, N_D, mapD, d_D, map_sub, map_mul]
    rw [hc₀, map_pow] at hsub
    calc eval y' (M_D * N_D) = d_D + d_D ^ 3 * c₀ := by rw [← hsub]; ring
      _ = d_D * s := by simp [s]; ring
  choose b₀ hb₀ using fun i : Fin r ↦ Ideal.mem_span_singleton.mp (hy'_I (f i).1 (f i).2)
  let b : Fin r → D := fun i ↦ d_D * b₀ i
  have hb : ∀ i : Fin r, eval y' (f_D i).1 = d_D ^ 2 * b i := fun i ↦ by
    have h := hb₀ i
    change eval y' (f_D i).1 = algebraMap A D (d ^ 3) * b₀ i at h
    rw [h, map_pow]; simp [b, d_D]; ring
  have hd_reg : d_D ∈ nonZeroDivisors D := by
    have _ : Module.Flat A D := Algebra.Smooth.flat A D
    have hsmul : IsSMulRegular D d :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd0)
    exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ hsmul (by simpa [Algebra.smul_def] using hx)
  let E := Localization.Away (scaledTaylorLocEl f_D σ N_D s d_D y' b)
  have hstd_E : Algebra.IsStandardSmooth A E := by
    have _ : Algebra.IsStandardSmooth D E :=
      isStandardSmooth_away_scaledTaylorQuot f_D σ N_D s d_D y' b hd_reg hN_D hP_eval hb
    exact Algebra.IsStandardSmooth.trans A D E
  let _ : Algebra D A' := RingHom.toAlgebra w.toRingHom
  have _ : IsScalarTower A D A' := IsScalarTower.of_algebraMap_eq fun a ↦ (w.commutes a).symm
  let y : Fin n → A' := fun j ↦ v₁ (Ideal.Quotient.mk I₁ (X j))
  choose e₀ he₀ using fun j : Fin n ↦ Ideal.mem_span_singleton.mp (hy'_w j)
  let eps : Fin n → A' := fun j ↦ d_A' * e₀ j
  let H₀ := (borderedJacobianMatrix σ fun i ↦ (f_D i).1).map (eval y')
  let G₀ := (borderedJacobianAdj σ N_D fun i ↦ (f_D i).1).map (eval y')
  let t : Fin n → A' := fun k ↦ ∑ j : Fin n, w (H₀ k j) * eps j
  have hd_max' : d_A' ∈ maximalIdeal A' := hm (Ideal.mem_map_of_mem _ hdm)
  have ht_max : ∀ k : Fin n, t k ∈ maximalIdeal A' := fun k ↦
    (maximalIdeal A').sum_mem fun j _ ↦
      (maximalIdeal A').mul_mem_left _ ((maximalIdeal A').mul_mem_right _ hd_max')
  have hy_eval : ∀ p ∈ I_D, aeval y p = 0 := by
    intro p hp; dsimp only [I_D] at hp; rw [Ideal.map] at hp
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ ⟨q, hq, rfl⟩
    have hae : aeval y (mapD q) = v₁ (Ideal.Quotient.mk I₁ q) := by
      have halg : ((aeval y).restrictScalars A).comp (MvPolynomial.mapAlgHom (Algebra.ofId A D)) =
          v₁.comp (Ideal.Quotient.mkₐ A I₁) := by
        refine MvPolynomial.algHom_ext fun j ↦ ?_
        simp [y]
      exact AlgHom.congr_fun halg q
    rw [hae, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  have hh_eval : ∀ k : Fin n, aeval (Sum.elim y t) (scaledTaylorH s d_D y' G₀ k) = 0 := by
    intro k; rw [aeval_sumElim_scaledTaylorH]
    have hGH : G₀ * H₀ = (d_D * s) • 1 := by
      have hmul := congrArg (fun M ↦ M.map (eval y'))
        (borderedJacobianAdj_mul σ N_D fun i ↦ (f_D i).1)
      rw [Matrix.map_mul] at hmul
      change G₀ * H₀ = _ at hmul; rw [hmul]
      ext a b
      by_cases hab : a = b
      · subst hab; simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hP_eval
      · simp [hab, Matrix.smul_apply, smul_eq_mul]
    have hGt : ∑ j : Fin n, w (G₀ k j) * t j = d_A' * w s * eps k := by
      calc ∑ j : Fin n, w (G₀ k j) * t j
          = ∑ i : Fin n, (∑ j : Fin n, w (G₀ k j) * w (H₀ j i)) * eps i := by
            simp_rw [t, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul]
        _ = ∑ i : Fin n, w ((G₀ * H₀) k i) * eps i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.mul_apply, map_sum, map_mul]
        _ = ∑ i : Fin n, (if k = i then w (d_D * s) else 0) * eps i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hGH, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
        _ = d_A' * w s * eps k := by simp [map_mul, show w d_D = d_A' from w.commutes d]
    have hy_diff : y k - w (y' k) = d_A' ^ 2 * eps k := by
      have h := he₀ k; change y k - w (y' k) = algebraMap A A' (d ^ 3) * e₀ k at h
      rw [h, map_pow]; simp [eps, d_A']; ring
    change w s * (y k - w (y' k)) - w d_D * ∑ j : Fin n, w (G₀ k j) * t j = 0
    rw [hGt, hy_diff, show w d_D = d_A' from w.commutes d]; ring
  have hd_reg' : algebraMap D A' d_D ∈ nonZeroDivisors A' :=
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hd0
      ((FaithfulSMul.algebraMap_injective A A') (by
        simpa [IsScalarTower.algebraMap_apply A D A' d, d_D] using h0))
  have hg_eval : ∀ i : Fin r, aeval t (scaledTaylorG f_D σ N_D s d_D y' b i) = 0 :=
    eval_scaledTaylorG_eq_zero_of_mul_sq f_D σ N_D s d_D y' b hP_eval hb y t hd_reg'
      (fun i ↦ hy_eval _ (f_D i).2) hh_eval
  have hs_unit : IsUnit (algebraMap D A' s) := by
    rw [← IsLocalRing.notMem_maximalIdeal]; intro hsm
    have hd2_max : d_A' ^ 2 ∈ maximalIdeal A' := by
      rw [pow_two]; exact (maximalIdeal A').mul_mem_left _ hd_max'
    have hsub := (maximalIdeal A').sub_mem hsm
      ((maximalIdeal A').mul_mem_right (algebraMap D A' c₀) hd2_max)
    simp [s, map_add, map_mul, map_pow, show algebraMap D A' d_D = d_A' from w.commutes d]
      at hsub
  have hs'_unit : IsUnit (aeval t (scaledTaylorSPrime f_D σ N_D s d_D y' b)) :=
    isUnit_of_sub_mem_span_X t ht_max _ _ (by rw [map_pow]; exact hs_unit.pow _)
      (scaledTaylorSPrime_sub_mem f_D σ N_D s d_D y' b)
  have hs''_unit : IsUnit (aeval t (scaledTaylorSDoublePrime f_D σ N_D s d_D y')) :=
    isUnit_of_sub_mem_span_X t ht_max _ _ (by rw [map_pow]; exact hs_unit.pow _)
      (scaledTaylorSDoublePrime_sub_mem f_D σ N_D s d_D y')
  let incl_AD : (MvPolynomial (Fin n) A ⧸ I₁) →ₐ[A] (MvPolynomial (Fin n) D ⧸ I_D) :=
    Ideal.Quotient.liftₐ I₁
      ((Ideal.Quotient.mkₐ A I_D).comp (MvPolynomial.mapAlgHom (Algebra.ofId A D))) fun p hp ↦ by
        change Ideal.Quotient.mk I_D (mapD p) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
  let g : (MvPolynomial (Fin n) A ⧸ I₁) →ₐ[A] E :=
    ((scaledTaylorIncl f_D σ N_D s d_D y' b).restrictScalars A).comp incl_AD
  let h : E →ₐ[A] A' :=
    (scaledTaylorLift f_D σ N_D s d_D y' b y t hy_eval hh_eval hg_eval hs_unit hs'_unit
      hs''_unit).restrictScalars A
  refine ⟨E, inferInstance, inferInstance, g, h, hstd_E, ?_⟩
  apply Ideal.Quotient.algHom_ext A; ext j
  change h (g (Ideal.Quotient.mk I₁ (X j))) = v₁ (Ideal.Quotient.mk I₁ (X j))
  have hg_X : g (Ideal.Quotient.mk I₁ (X j)) =
      scaledTaylorIncl f_D σ N_D s d_D y' b (Ideal.Quotient.mk I_D (X j)) :=
    congrArg (scaledTaylorIncl f_D σ N_D s d_D y' b)
      (show incl_AD (Ideal.Quotient.mk I₁ (X j)) = Ideal.Quotient.mk I_D (X j) by
        change Ideal.Quotient.mk I_D (MvPolynomial.map _ (X j)) = _; rw [map_X])
  rw [hg_X]
  change (scaledTaylorLift f_D σ N_D s d_D y' b y t hy_eval hh_eval hg_eval hs_unit hs'_unit
    hs''_unit).comp (scaledTaylorIncl f_D σ N_D s d_D y' b) (Ideal.Quotient.mk I_D (X j)) = y j
  rw [scaledTaylorLift_comp_incl]; change (aeval y) (X j) = y j; exact aeval_X y j

/-- **Section 3 Popescu presentation step** (`main.tex:524-555`): upgrades
`theorem_m_of_smooth_factor` to an explicit quotient presentation `A[Y']/I'` satisfying both
`IsPopescuStandardSmooth A I'` and `Algebra.IsStandardSmooth A (A[Y']/I')`. -/
theorem theorem_m_section3
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [Algebra A A'] [FaithfulSMul A A']
    (hm : (maximalIdeal A).map (algebraMap A A') ≤ maximalIdeal A')
    {d : A} (hd0 : d ≠ 0) (hdm : d ∈ maximalIdeal A)
    {n r : ℕ} {I₁ : Ideal (MvPolynomial (Fin n) A)}
    (v₁ : MvPolynomial (Fin n) A ⧸ I₁ →ₐ[A] A')
    (f : Fin r → I₁) (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A)
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I₁)
    (hPd : Ideal.Quotient.mk I₁ (C d) =
      Ideal.Quotient.mk I₁ (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N))
    {D : Type u} [CommRing D] [Algebra A D] [Algebra.IsStandardSmooth A D]
    (w : D →ₐ[A] A') (y' : Fin n → D)
    (hy'_I : ∀ p ∈ I₁, MvPolynomial.eval y' (MvPolynomial.map (algebraMap A D) p) ∈
      Ideal.span {algebraMap A D (d ^ 3)})
    (hy'_w : ∀ j : Fin n, v₁ (Ideal.Quotient.mk I₁ (X j)) - w (y' j) ∈
      Ideal.span {algebraMap A A' (d ^ 3)}) :
    ∃ (n' : ℕ) (I' : Ideal (MvPolynomial (Fin n') A))
      (g : MvPolynomial (Fin n) A ⧸ I₁ →ₐ[A] MvPolynomial (Fin n') A ⧸ I')
      (h : MvPolynomial (Fin n') A ⧸ I' →ₐ[A] A'),
      IsPopescuStandardSmooth A I' ∧
        Algebra.IsStandardSmooth A (MvPolynomial (Fin n') A ⧸ I') ∧
        h.comp g = v₁ := by
  obtain ⟨E, _, _, g₀, h₀, hstd_E, hcomp⟩ :=
    theorem_m_of_smooth_factor hm hd0 hdm v₁ f σ N hN hPd w y' hy'_I hy'_w
  obtain ⟨n', I', ⟨e_B'⟩, hpop⟩ :=
    exists_isPopescuStandardSmooth_of_isStandardSmooth (A := A) (B := E)
  have hstd_B' : Algebra.IsStandardSmooth A (MvPolynomial (Fin n') A ⧸ I') :=
    Algebra.IsStandardSmooth.of_algEquiv (R := A) e_B'.symm
  refine ⟨n', I', e_B'.symm.toAlgHom.comp g₀, h₀.comp e_B'.toAlgHom, hpop, hstd_B', ?_⟩
  ext x; simp [← hcomp]

/-- **Section 1 Theorem 3** (`main.tex:260-261`): under the standing hypotheses
(`main.tex:248`), any `A`-algebra morphism `v : A[Y]/I →ₐ[A] A'` factors through a Popescu
standard smooth `A`-algebra `B' = A[Y']/I'`. -/
theorem theorem_m
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra ℚ A] (hdimA : ringKrullDim A = 1)
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A']
    [Module.Flat A A'] (hdimA' : ringKrullDim A' = 1)
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    {k k' : Type*} [Field k] [Field k'] [Algebra k A] [Algebra k' A'] [Algebra k k']
    (hsurj_k : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A)))
    (hsurj_k' : Function.Surjective ((IsLocalRing.residue A').comp (algebraMap k' A')))
    (hcomm : ∀ c : k, algebraMap A A' (algebraMap k A c) = algebraMap k' A' (algebraMap k k' c))
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)} (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') :
    ∃ (n' : ℕ) (I' : Ideal (MvPolynomial (Fin n') A))
      (g : MvPolynomial (Fin n) A ⧸ I →ₐ[A] MvPolynomial (Fin n') A ⧸ I')
      (h : MvPolynomial (Fin n') A ⧸ I' →ₐ[A] A'),
      IsPopescuStandardSmooth A I' ∧
        Algebra.IsStandardSmooth A (MvPolynomial (Fin n') A ⧸ I') ∧
        h.comp g = v := by
  have _ : IsLocalHom (algebraMap A A') :=
    ((IsLocalRing.local_hom_tfae (algebraMap A A')).out 3 1).mp (le_of_eq hm)
  have _ : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨n₁, I₁, ι, v₁, r₁, _, f₁, σ₁, N₁, d, hcomp₁, hd0, hdm, hN₁, hPd, _⟩ :=
    reduction_to_elkikIdeal_inter_base_ne_zero hdimA hdimA' (le_of_eq hm) v
  obtain ⟨D, _, _, w, y', hstd_D, hy'_I, hy'_w⟩ :=
    lemma_D_smooth_factorization hdimA hdimA' hm hsurj_k hsurj_k' hcomm hd0 hdm v₁
  obtain ⟨n', I', g₁, h, hpop, hstd_B', hcomp₂⟩ :=
    theorem_m_section3 (le_of_eq hm) hd0 hdm v₁ f₁ σ₁ N₁ hN₁ hPd w y' hy'_I hy'_w
  refine ⟨n', I', g₁.comp ι, h, hpop, hstd_B', ?_⟩
  rw [← AlgHom.comp_assoc, hcomp₂, hcomp₁]

end Section3MainTheorem

section IntroductionGND

/-- **Introduction Theorem 1** (`main.tex:235-236`): General Néron Desingularization for
a regular morphism `A → A'` of Noetherian rings and any finite-type `A`-algebra `B`. -/
theorem theorem_gnd {A A' B : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    [IsNoetherianRing A] [IsNoetherianRing A'] [TauCeti.Excellence.RegularAlgebraMap A A']
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (v : B →ₐ[A] A') :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (h : C →ₐ[A] A'),
      Algebra.Smooth A C ∧ h.comp g = v := by
  have _ : Algebra.FinitePresentation A B :=
    (Algebra.FinitePresentation.of_finiteType (R := A) (A := B)).mp inferInstance
  exact Algebra.exists_smooth_factorization_of_finitePresentation v

/-- Specialization of `theorem_gnd` to the Section 1 setting (`main.tex:248`) via
`regularAlgebraMap_of_dim_one_local_domain`. -/
theorem theorem_gnd_of_dim_one_local_domain {A A' B : Type u}
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Algebra ℚ A]
    (hdimA : ringKrullDim A = 1)
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A']
    [Module.Flat A A'] (hdimA' : ringKrullDim A' = 1)
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (v : B →ₐ[A] A') :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (h : C →ₐ[A] A'),
      Algebra.Smooth A C ∧ h.comp g = v := by
  have _ : TauCeti.Excellence.RegularAlgebraMap A A' :=
    regularAlgebraMap_of_dim_one_local_domain hdimA hdimA' hm
  exact theorem_gnd v

end IntroductionGND

end Papers.arxiv_1508_05511
