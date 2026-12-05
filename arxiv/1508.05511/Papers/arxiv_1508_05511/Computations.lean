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
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Papers.arxiv_1508_05511.Defs
public import Papers.arxiv_1508_05511.Examples
public import Papers.arxiv_1508_05511.JacobianTaylor

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FinCases
import Papers.arxiv_1508_05511.DimOneDomains
import Papers.arxiv_1508_05511.MainTheorem

/-!
# Worked Computations, Section 5 Verification, Errata Disproofs & Intended-Domain Witness

This module formalizes the remaining worked examples, matrix/Taylor computations, Section 5
errata witnesses, and the intended-domain non-vacuity check for `arXiv:1508.05511` (`v1`):

* Section 2 (`main.tex:365-370`): `isDomain_quotient_X_sq_sub_C_of_no_root`, `ex10RelIdeal`,
  `ex10CoordRing`, `ex10LocalRing`, `ex10_stage1_isDomain`, `ex10_stage2_isDomain`,
  `ex10_eval_and_minor`.
* Section 3 (`main.tex:379, 431-518`): `artinian_quotient_mul_mem_maximalIdeal`,
  `ex14_ideal_eq`, `ex4'2_ideal_eq`, `ex15_ex16_d_cube_eq`, `ex16_isUnit_of_isNilpotent_one_sub`.
* Section 5 (`main.tex:637-1035`): `sec5Ex21_*`, `sec5Ex4'3_*`, `sec5Ex15_*`,
  `taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one`, `sec5Ex15_quadRemainder_eq_zero`,
  `sec5Ex16_*`, `exists_colon_pow_eq_colon_pow_succ`.
* Section 5 errata witnesses (`main.tex:746, 899, 908-910, 1004`):
  `sec5Ex4'3_printed_matrix_ne_adjugate`, `sec5Ex16_printed_matrix_ne_adjugate`,
  `sec5Ex16_printed_f1_ne_zero`.
* Intended-domain non-vacuity witness (`main.tex:248, 260, 393`):
  `theorem_m_intended_domain_nonvacuity` instantiating `lemma_D_smooth_factorization` and
  `theorem_m` on `ℚ⟦X⟧ → (ℚ(ω))⟦X⟧`.

## Formalization notes

* `main.tex:746` (`ex 4'.3`): printed `G'[2,3] = -3Y₁²Y₂²` instead of `9Y₁²Y₂²`.
* `main.tex:908-910` (`ex 16`): printed `G[4,3]`, `G[5,2]`, `G[5,3]`, `G[5,4]` omit factors of `4`
  on their `2`-coefficient terms.
* `main.tex:899, 1004` (`ex 16`): printed equation `Y₃² - x₁²Y₁Y₂` (and the `x₁²` row-2 Jacobian
  entries) uses `x₁²` instead of `x₂²` from `ex 10` (`main.tex:366`), so it does not vanish at
  the evaluation `y`.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial IsLocalRing

section PrivateArithHelpers

private lemma evalSq_coeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : S)
    (P : Polynomial R) (n : ℕ) :
    (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.C u * Polynomial.X ^ 2) P).coeff
        n = if Even n then u ^ (n / 2) * φ (P.coeff (n / 2)) else 0 := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb =>
    simp only [map_add, Polynomial.coeff_add, ha, hb]; split_ifs <;> simp [mul_add]
  | monomial k a =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
      mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hnk : n = 2 * k
    · subst hnk
      simp [show Even (2 * k) from ⟨k, by omega⟩, show 2 * k / 2 = k by omega, mul_comm (φ a)]
    · simp only [ite_eq_right (fun h ↦ absurd h hnk), mul_zero]
      split_ifs with h1
      · rcases h1 with ⟨m, rfl⟩
        rw [Finsupp.single_eq_of_ne (by omega), map_zero, mul_zero]
      · rfl

private lemma evalSq_injective {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S} {u : S}
    {t : R} (hφ : Function.Injective φ) (hu : u * φ t = 1) :
    Function.Injective
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.C u * Polynomial.X ^ 2)) := by
  intro P Q hPQ; ext k
  have hk := congrArg (fun p : Polynomial S ↦ p.coeff (2 * k)) hPQ
  simp only [evalSq_coeff, show Even (2 * k) from ⟨k, by omega⟩, ↓reduceIte,
    show 2 * k / 2 = k by omega] at hk
  exact hφ (((IsUnit.of_mul_eq_one (φ t) hu).pow k).mul_left_cancel hk)

private lemma mk_sq_eq_of_neg_add_mem {R : Type*} [CommRing R] {I : Ideal R} {a b c : R}
    (h : -a + b * c ∈ I) :
    Ideal.Quotient.mk I (a ^ 2) = Ideal.Quotient.mk I (b ^ 2 * c ^ 2) := by
  have h0 : Ideal.Quotient.mk I (-a + b * c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hq : Ideal.Quotient.mk I a = Ideal.Quotient.mk I (b * c) := by
    rw [map_add, map_neg, map_mul, neg_add_eq_zero] at h0; exact h0
  calc Ideal.Quotient.mk I (a ^ 2) = Ideal.Quotient.mk I a ^ 2 := map_pow _ a 2
    _ = Ideal.Quotient.mk I (b * c) ^ 2 := congrArg (· ^ 2) hq
    _ = Ideal.Quotient.mk I (b ^ 2 * c ^ 2) := by rw [← map_pow, mul_pow]

end PrivateArithHelpers

section QuadraticDomainCriterion

/-- General domain criterion (`main.tex:367`): if `R` is a domain and `Y² - C u` has no root in
`FractionRing R`, then `R[Y] ⧸ (Y² - C u)` is a domain. -/
theorem isDomain_quotient_X_sq_sub_C_of_no_root {R : Type*} [CommRing R] [IsDomain R] (u : R)
    (hno : ∀ q : FractionRing R, q ^ 2 ≠ algebraMap R (FractionRing R) u) :
    IsDomain (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C u}) := by
  let K := FractionRing R; let f : Polynomial R := Polynomial.X ^ 2 - Polynomial.C u
  let fK : Polynomial K := f.map (algebraMap R K)
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C u (by norm_num)
  have hmK : fK.Monic := hm.map (algebraMap R K)
  have hndK : fK.natDegree = 2 := by rw [hm.natDegree_map]; exact Polynomial.natDegree_X_pow_sub_C u
  have hirr : Irreducible fK := by_contra fun hnot ↦ by
    obtain ⟨c₁, c₂, hmul, hadd⟩ :=
      (Polynomial.Monic.not_irreducible_iff_exists_add_mul_eq_coeff hmK hndK).mp hnot
    simp only [fK, f, Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] at hmul hadd
    norm_num at hmul hadd; rw [eq_neg_of_add_eq_zero_right hadd.symm] at hmul
    exact hno c₁ (by linear_combination hmul)
  have hpr : Prime fK := irreducible_iff_prime.mp hirr
  have hcomap : Ideal.span {f} =
      (Ideal.span {fK}).comap (Polynomial.mapRingHom (algebraMap R K)) := by
    refine le_antisymm (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| Ideal.subset_span rfl)
      fun g hg ↦ ?_
    change g.map (algebraMap R K) ∈ Ideal.span {fK} at hg; rw [Ideal.mem_span_singleton] at hg ⊢
    have hdiv : g %ₘ f + f * (g /ₘ f) = g := Polynomial.modByMonic_add_div g f
    have hdvd : fK ∣ (g %ₘ f).map (algebraMap R K) :=
      (show (g %ₘ f).map (algebraMap R K) =
          g.map (algebraMap R K) - fK * (g /ₘ f).map (algebraMap R K) by
        conv_rhs => lhs; rw [← hdiv]
        simp [fK]) ▸ dvd_sub hg (dvd_mul_right _ _)
    have hrem0 : (g %ₘ f).map (algebraMap R K) = 0 := by_contra fun hne ↦
      not_le_of_gt (lt_of_le_of_lt Polynomial.degree_map_le
        ((hm.degree_map (algebraMap R K)) ▸ Polynomial.degree_modByMonic_lt g hm))
        (Polynomial.degree_le_of_dvd hdvd hne)
    have hrem : g %ₘ f = 0 := Polynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K) (by simpa using hrem0)
    rw [hrem, zero_add] at hdiv; exact ⟨g /ₘ f, hdiv.symm⟩
  rw [Ideal.Quotient.isDomain_iff_prime, hcomap]
  exact ((Ideal.span_singleton_prime hpr.ne_zero).mpr hpr).comap _

private lemma isDomain_quot_sq_sub_of_embed {R K : Type*} [CommRing R] [IsDomain R]
    [CommRing K] [IsDomain K] {u : R} (ψ : R →+* Polynomial K) (hinj : Function.Injective ψ)
    {c : K} (hc : c ≠ 0) {k : ℕ} (hk : Odd k) (hu : ψ u = Polynomial.C c * Polynomial.X ^ k) :
    IsDomain (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C u}) := by
  refine isDomain_quotient_X_sq_sub_C_of_no_root u fun q hq ↦ ?_
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) q
  have hsq : p ^ 2 = u * s ^ 2 := IsFractionRing.injective R (FractionRing R) <| by
    have hsm := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hs
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hsm)] at hq; simpa only [← map_pow, ← map_mul] using hq
  have hs0 : ψ s ≠ 0 := fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp hs) (hinj (by simpa using h))
  have hcx := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero k Polynomial.X_ne_zero)
  have heq : (ψ p) ^ 2 = (Polynomial.C c * Polynomial.X ^ k) * (ψ s) ^ 2 := by
    simpa [map_mul, map_pow, hu] using congrArg ψ hsq
  have hp : ψ p ≠ 0 := fun hp0 ↦ by
    rw [hp0, zero_pow (by norm_num)] at heq; exact mul_ne_zero hcx (pow_ne_zero 2 hs0) heq.symm
  have hd := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hcx (pow_ne_zero 2 hs0),
    Polynomial.natDegree_pow, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow] at hd
  rcases hk with ⟨m, rfl⟩; omega

end QuadraticDomainCriterion

section Ex10

/-- Defining ideal `(x₁² - x₂³)` in `ℚ[x₁, x₂]` for `ex 10` (`main.tex:365`). -/
@[expose] noncomputable def ex10RelIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2 - X 1 ^ 3}

/-- Coordinate ring `ℚ[x₁, x₂] / (x₁² - x₂³)` for `ex 10`. -/
@[expose] noncomputable def ex10CoordRing : Type := MvPolynomial (Fin 2) ℚ ⧸ ex10RelIdeal

/-- Commutative ring structure on `ex10CoordRing`. -/
noncomputable instance instCommRingEx10CoordRing : CommRing ex10CoordRing :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 2) ℚ ⧸ ex10RelIdeal))

/-- `ℚ`-algebra structure on `ex10CoordRing`. -/
noncomputable instance instAlgebraRatEx10CoordRing : Algebra ℚ ex10CoordRing :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 2) ℚ ⧸ ex10RelIdeal))

/-- Coordinate swap equivalence `ex10CoordRing ≃ₐ[ℚ] cuspCoordRing`. -/
@[expose] noncomputable def ex10EquivCusp : ex10CoordRing ≃ₐ[ℚ] cuspCoordRing :=
  let sw := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
  Ideal.quotientEquivAlg ex10RelIdeal cuspRelIdeal sw (by
    rw [ex10RelIdeal, cuspRelIdeal_def, Ideal.map_span, Set.image_singleton]
    have h : sw (X 0 ^ 2 - X 1 ^ 3) = -(X 0 ^ 3 - X 1 ^ 2) := by simp [sw, rename_X]
    change Ideal.span {X 0 ^ 3 - X 1 ^ 2} = Ideal.span {sw (X 0 ^ 2 - X 1 ^ 3)}
    rw [h, Ideal.span_singleton_neg])

private lemma ex10EquivCusp_mk (p : MvPolynomial (Fin 2) ℚ) :
    ex10EquivCusp (Ideal.Quotient.mk ex10RelIdeal p) =
      Ideal.Quotient.mk cuspRelIdeal (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) p) := rfl

/-- Integral domain instance on `ex10CoordRing`. -/
instance isDomain_ex10CoordRing : IsDomain ex10CoordRing :=
  ex10EquivCusp.injective.isDomain ex10EquivCusp.toRingHom

/-- Maximal ideal `(x₁, x₂)` of `ex10CoordRing`. -/
@[expose] noncomputable def ex10MaxIdeal : Ideal ex10CoordRing :=
  cuspMaxIdeal.comap ex10EquivCusp.toRingHom

/-- `ex10MaxIdeal` is a maximal ideal of `ex10CoordRing`. -/
instance ex10MaxIdeal_isMaximal : ex10MaxIdeal.IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ ex10EquivCusp.surjective

/-- Localized ring `A = (ℚ[x₁, x₂]/(x₁² - x₂³))_{(x₁, x₂)}` for `ex 10`. -/
@[expose] noncomputable def ex10LocalRing : Type := Localization.AtPrime ex10MaxIdeal

/-- Commutative ring structure on `ex10LocalRing`. -/
noncomputable instance instCommRingEx10LocalRing : CommRing ex10LocalRing :=
  inferInstanceAs (CommRing (Localization.AtPrime ex10MaxIdeal))

/-- Canonical `ex10CoordRing`-algebra structure on `ex10LocalRing`. -/
noncomputable instance instAlgebraEx10CoordLocal : Algebra ex10CoordRing ex10LocalRing :=
  inferInstanceAs (Algebra ex10CoordRing (Localization.AtPrime ex10MaxIdeal))

/-- Canonical `ℚ`-algebra structure on `ex10LocalRing`. -/
noncomputable instance instAlgebraRatEx10Local : Algebra ℚ ex10LocalRing :=
  inferInstanceAs (Algebra ℚ (Localization.AtPrime ex10MaxIdeal))

/-- Scalar tower `ℚ → ex10CoordRing → ex10LocalRing`. -/
instance instIsScalarTowerRatEx10Local : IsScalarTower ℚ ex10CoordRing ex10LocalRing :=
  inferInstanceAs (IsScalarTower ℚ ex10CoordRing (Localization.AtPrime ex10MaxIdeal))

/-- Localization-at-prime instance for `ex10LocalRing`. -/
instance instIsLocalizationEx10Local : IsLocalization.AtPrime ex10LocalRing ex10MaxIdeal :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime ex10MaxIdeal) ex10MaxIdeal)

/-- Local ring instance on `ex10LocalRing`. -/
instance instIsLocalRingEx10Local : IsLocalRing ex10LocalRing :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime ex10MaxIdeal))

/-- Integral domain instance on `ex10LocalRing`. -/
instance instIsDomainEx10Local : IsDomain ex10LocalRing :=
  IsLocalization.isDomain_localization ex10MaxIdeal.primeCompl_le_nonZeroDivisors

/-- Image of `x₁` in `ex10LocalRing`. -/
@[expose] noncomputable def ex10LocalX1 : ex10LocalRing :=
  algebraMap ex10CoordRing ex10LocalRing (Ideal.Quotient.mk ex10RelIdeal (X 0))

/-- Image of `x₂` in `ex10LocalRing`. -/
@[expose] noncomputable def ex10LocalX2 : ex10LocalRing :=
  algebraMap ex10CoordRing ex10LocalRing (Ideal.Quotient.mk ex10RelIdeal (X 1))

/-- `x₂ ≠ 0` in `ex10LocalRing`. -/
theorem ex10LocalX2_ne_zero : ex10LocalX2 ≠ 0 := fun h0 ↦ by
  have hx : Ideal.Quotient.mk ex10RelIdeal (X 1) = 0 :=
    IsLocalization.injective ex10LocalRing ex10MaxIdeal.primeCompl_le_nonZeroDivisors
      (a₁ := Ideal.Quotient.mk ex10RelIdeal (X 1)) (a₂ := 0) (by simpa [ex10LocalX2] using h0)
  have h1 : cuspX1 = 0 := by
    have h0 := (congrArg ex10EquivCusp hx).trans (map_zero ex10EquivCusp)
    rw [ex10EquivCusp_mk] at h0
    change Ideal.Quotient.mk cuspRelIdeal (rename (Equiv.swap (0 : Fin 2) 1) (X 1)) =
      (0 : cuspCoordRing) at h0
    rw [rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide] at h0
    exact h0
  exact cuspLocalX_spec.1 (by simp [cuspLocalX1_def, h1])

/-- Defining ideal `(Y₃² - x₂² Y₁ Y₂)` of `ex10Stage1Ring` (`main.tex:367`). -/
@[expose] noncomputable def ex10Stage1Ideal :
    Ideal (Polynomial (MvPolynomial (Fin 2) ex10LocalRing)) :=
  Ideal.span {Polynomial.X ^ 2 -
    Polynomial.C ((C (ex10LocalX2 ^ 2) * X 0 * X 1 : MvPolynomial (Fin 2) ex10LocalRing))}

/-- Intermediate ring `R₁ = A[Y₁, Y₂, Y₃] / (Y₃² - x₂² Y₁ Y₂)` (`main.tex:367`). -/
@[expose] noncomputable def ex10Stage1Ring : Type :=
  Polynomial (MvPolynomial (Fin 2) ex10LocalRing) ⧸ ex10Stage1Ideal

/-- Commutative ring structure on `ex10Stage1Ring`. -/
noncomputable instance instCommRingEx10Stage1Ring : CommRing ex10Stage1Ring :=
  inferInstanceAs
    (CommRing (Polynomial (MvPolynomial (Fin 2) ex10LocalRing) ⧸ ex10Stage1Ideal))

/-- Defining ideal `(Y₄² - x₂ Y₂ Y₃)` of `ex10Stage2Ring` (`main.tex:367`). -/
@[expose] noncomputable def ex10Stage2Ideal : Ideal (Polynomial ex10Stage1Ring) :=
  Ideal.span {Polynomial.X ^ 2 - Polynomial.C (Ideal.Quotient.mk ex10Stage1Ideal
    (Polynomial.C ((C ex10LocalX2 * X 1 : MvPolynomial (Fin 2) ex10LocalRing)) * Polynomial.X))}

/-- Full algebra `B = R₁[Y₄] / (Y₄² - x₂ Y₂ Y₃)` (`main.tex:367`). -/
@[expose] noncomputable def ex10Stage2Ring : Type :=
  Polynomial ex10Stage1Ring ⧸ ex10Stage2Ideal

/-- Commutative ring structure on `ex10Stage2Ring`. -/
noncomputable instance instCommRingEx10Stage2Ring : CommRing ex10Stage2Ring :=
  inferInstanceAs (CommRing (Polynomial ex10Stage1Ring ⧸ ex10Stage2Ideal))

/-- `R₁ = A[Y₁, Y₂, Y₃]/(Y₃² - x₂²Y₁Y₂)` is an integral domain (`main.tex:367`). -/
instance ex10_stage1_isDomain : IsDomain ex10Stage1Ring := by
  let e : MvPolynomial (Fin 2) ex10LocalRing →+*
      Polynomial (MvPolynomial (Fin 1) ex10LocalRing) :=
    (finSuccEquiv ex10LocalRing 1).toRingHom
  have hc0 : (C (ex10LocalX2 ^ 2) * X 0 : MvPolynomial (Fin 1) ex10LocalRing) ≠ 0 := fun h0 ↦
    pow_ne_zero 2 ex10LocalX2_ne_zero (by simpa using congrArg (eval ![1]) h0)
  have heC : e (C (ex10LocalX2 ^ 2)) = Polynomial.C (C (ex10LocalX2 ^ 2)) := by
    change finSuccEquiv ex10LocalRing 1 (C (ex10LocalX2 ^ 2)) = _
    simp [finSuccEquiv_apply]
  have he0 : e (X 0) = Polynomial.X := by
    change finSuccEquiv ex10LocalRing 1 (X 0) = _
    simp [finSuccEquiv_apply]
  have he1 : e (X 1) = Polynomial.C (X 0) := by
    change finSuccEquiv ex10LocalRing 1 (X 1) = _
    rw [finSuccEquiv_apply, eval₂Hom_X']
    rfl
  refine isDomain_quot_sq_sub_of_embed (R := MvPolynomial (Fin 2) ex10LocalRing)
    (K := MvPolynomial (Fin 1) ex10LocalRing) e (finSuccEquiv ex10LocalRing 1).injective
    hc0 ⟨0, rfl⟩ ?_
  rw [map_mul, map_mul, heC, he0, he1, show 2 * 0 + 1 = 1 by norm_num, pow_one, map_mul]; ring

/-- `B = R₁[Y₄]/(Y₄² - x₂Y₂Y₃)` is an integral domain (`main.tex:367`). -/
theorem ex10_stage2_isDomain : IsDomain ex10Stage2Ring := by
  let P₁ := MvPolynomial (Fin 1) ex10LocalRing; let t₀ : P₁ := C (ex10LocalX2 ^ 2) * X 0
  have ht₀ : t₀ ≠ 0 := fun h0 ↦
    pow_ne_zero 2 ex10LocalX2_ne_zero (by simpa [t₀] using congrArg (eval ![1]) h0)
  let L₀ := Localization.Away t₀
  have _ : IsDomain L₀ := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ht₀))
  let α : P₁ →+* L₀ := algebraMap P₁ L₀; let u : L₀ := IsLocalization.Away.invSelf t₀
  have hinj₀ := IsLocalization.injective L₀ (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero ht₀))
  let e₁ : MvPolynomial (Fin 2) ex10LocalRing ≃+* Polynomial P₁ :=
    (renameEquiv ex10LocalRing (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans
      (finSuccEquiv ex10LocalRing 1).toRingEquiv
  have heC (r : ex10LocalRing) : e₁ (C r) = Polynomial.C (C r) := by
    change finSuccEquiv ex10LocalRing 1 (renameEquiv ex10LocalRing _ (C r)) = _
    simp [finSuccEquiv_apply]
  have he0 : e₁ (X 0) = Polynomial.C (X 0) := by
    change finSuccEquiv ex10LocalRing 1 (rename _ (X 0)) = _
    rw [rename_X, show Equiv.swap (0 : Fin 2) 1 0 = 1 by decide, finSuccEquiv_apply, eval₂Hom_X']
    rfl
  have he1 : e₁ (X 1) = Polynomial.X := by
    change finSuccEquiv ex10LocalRing 1 (rename _ (X 1)) = _
    rw [rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide, finSuccEquiv_apply, eval₂Hom_X']
    rfl
  let evalSq : Polynomial P₁ →+* Polynomial L₀ :=
    Polynomial.eval₂RingHom (Polynomial.C.comp α) (Polynomial.C u * Polynomial.X ^ 2)
  let ψ₀ : MvPolynomial (Fin 2) ex10LocalRing →+* Polynomial L₀ := evalSq.comp e₁.toRingHom
  let ψ₁ : Polynomial (MvPolynomial (Fin 2) ex10LocalRing) →+* Polynomial L₀ :=
    Polynomial.eval₂RingHom ψ₀ Polynomial.X
  let f₁ : Polynomial (MvPolynomial (Fin 2) ex10LocalRing) :=
    Polynomial.X ^ 2 - Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)
  have hψ_ker : ex10Stage1Ideal ≤ RingHom.ker ψ₁ := by
    change Ideal.span {f₁} ≤ RingHom.ker ψ₁
    rw [Ideal.span_le, Set.singleton_subset_iff]; change ψ₁ f₁ = 0
    have het0 : e₁ (C (ex10LocalX2 ^ 2) * X 0 * X 1) = Polynomial.C t₀ * Polynomial.X := by
      rw [map_mul, map_mul, heC, he0, he1]; simp only [t₀, ← Polynomial.C_mul]
    have hev : ψ₀ (C (ex10LocalX2 ^ 2) * X 0 * X 1) = Polynomial.X ^ 2 := by
      change evalSq (e₁ (C (ex10LocalX2 ^ 2) * X 0 * X 1)) = _
      rw [het0]; simp only [evalSq, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, RingHom.comp_apply]
      rw [← mul_assoc, ← Polynomial.C_mul, IsLocalization.Away.mul_invSelf, Polynomial.C_1,
        one_mul]
    dsimp only [f₁]
    rw [map_sub, show ψ₁ (Polynomial.X ^ 2) = Polynomial.X ^ 2 by
        rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X],
      show ψ₁ (Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) =
        ψ₀ (C (ex10LocalX2 ^ 2) * X 0 * X 1) by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C],
      hev, sub_self]
  let ψ : ex10Stage1Ring →+* Polynomial L₀ :=
    Ideal.Quotient.lift ex10Stage1Ideal ψ₁ fun _ ha ↦ hψ_ker ha
  have hψ_mk (p : Polynomial (MvPolynomial (Fin 2) ex10LocalRing)) :
      ψ (Ideal.Quotient.mk ex10Stage1Ideal p) = ψ₁ p :=
    Ideal.Quotient.lift_mk _ _ _
  have hut : u * α t₀ = 1 := by rw [mul_comm, IsLocalization.Away.mul_invSelf]
  have heval_inj : Function.Injective evalSq := evalSq_injective hinj₀ hut
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hm : f₁.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
    have hnd : f₁.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
    let r := q %ₘ f₁
    have hqr : Ideal.Quotient.mk ex10Stage1Ideal q = Ideal.Quotient.mk ex10Stage1Ideal r := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      change q - r ∈ Ideal.span {f₁}; rw [Ideal.mem_span_singleton]
      exact ⟨q /ₘ f₁, by dsimp only [r]; nth_rw 1 [← Polynomial.modByMonic_add_div q f₁]; ring⟩
    have hrlt : r.natDegree < 2 :=
      (Polynomial.natDegree_modByMonic_lt q hm fun h1 ↦ by
        have h' := congrArg Polynomial.natDegree h1
        rw [hnd, Polynomial.natDegree_one] at h'; omega).trans_eq hnd
    have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
      AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
        rcases n with _ | _ | n
        · simp
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 1 + 1)]
          simp
    rw [hqr] at hx ⊢
    have hx' : evalSq (e₁ (r.coeff 0)) + evalSq (e₁ (r.coeff 1)) * Polynomial.X = 0 := by
      rw [hr_eq, hψ_mk] at hx
      simpa only [ψ₁, ψ₀, map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom] using hx
    have hodd (k : ℕ) : ¬ Even (2 * k + 1) := by rintro ⟨t, ht⟩; omega
    have hQ0 : evalSq (e₁ (r.coeff 0)) = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases k with _ | k
        · simpa using congrArg (fun p : Polynomial L₀ ↦ p.coeff 0) hx'
        · have hn := congrArg (fun p : Polynomial L₀ ↦ p.coeff (2 * k + 1 + 1)) hx'
          have hodd1 : (evalSq (e₁ (r.coeff 1))).coeff (2 * k + 1) = 0 := by
            dsimp only [evalSq]
            rw [evalSq_coeff, ite_eq_right (hodd k)]
          rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, hodd1, add_zero,
            show 2 * k + 1 + 1 = (k + 1) + (k + 1) by omega] at hn
          exact hn
      · dsimp only [evalSq]
        rw [evalSq_coeff, ite_eq_right (hodd k), Polynomial.coeff_zero]
    have hr0 : r.coeff 0 = 0 :=
      e₁.injective (by simpa using heval_inj (hQ0.trans (map_zero evalSq).symm))
    have hQ1 : evalSq (e₁ (r.coeff 1)) = 0 := by
      rw [hQ0, zero_add] at hx'; exact (mul_eq_zero.mp hx').resolve_right Polynomial.X_ne_zero
    have hr1 : r.coeff 1 = 0 :=
      e₁.injective (by simpa using heval_inj (hQ1.trans (map_zero evalSq).symm))
    have hr_zero : r = 0 := by rw [hr_eq, hr0, hr1]; simp
    rw [hr_zero, map_zero]; rfl
  let c₂ : L₀ := α (C ex10LocalX2) * u
  have hc₂ : c₂ ≠ 0 := mul_ne_zero (fun h0 ↦ ex10LocalX2_ne_zero
      (by simpa using congrArg (eval ![1]) (hinj₀ (h0.trans (map_zero α).symm))))
    (IsUnit.of_mul_eq_one (α t₀) hut).ne_zero
  refine isDomain_quot_sq_sub_of_embed (R := ex10Stage1Ring) (K := L₀) ψ hψ_inj hc₂ ⟨1, rfl⟩ ?_
  rw [hψ_mk, map_mul]
  simp only [ψ₁, ψ₀, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [map_mul, heC, he1, map_mul]
  simp only [evalSq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    RingHom.comp_apply, c₂, Polynomial.C_mul]; ring

/-- Evaluation and `2 × 2` minor for `ex 10` (`main.tex:365-369`): `f₁, f₂` vanish at
`(θ₃³/θ₄², θ₄²/θ₃, x₂θ₃, x₂θ₄)`, `∂(f₁,f₂)/∂(Y₃,Y₄) = 4Y₃Y₄`, and `x₂⁴ ≡ (4Y₃Y₄)² Y₅²`. -/
theorem ex10_eval_and_minor {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) :
    let x₂ := algebraMap ex10LocalRing A' ex10LocalX2
    let y : Fin 4 → A' :=
      ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A'), x₂ * θ₃, x₂ * θ₄]
    let f₁ : MvPolynomial (Fin 4) ex10LocalRing := X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1
    let f₂ : MvPolynomial (Fin 4) ex10LocalRing := X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2
    let M : MvPolynomial (Fin 4) ex10LocalRing :=
      Matrix.det (Matrix.of fun i j : Fin 2 ↦ pderiv (![2, 3] j) (![f₁, f₂] i))
    let I₁ : Ideal (MvPolynomial (Fin 5) ex10LocalRing) :=
      Ideal.span {rename Fin.castSucc f₁, rename Fin.castSucc f₂,
        -C (ex10LocalX2 ^ 2) + rename Fin.castSucc M * X 4}
    aeval y f₁ = 0 ∧ aeval y f₂ = 0 ∧ M = 4 * X 2 * X 3 ∧
      Ideal.Quotient.mk I₁ (C (ex10LocalX2 ^ 4)) =
        Ideal.Quotient.mk I₁ ((4 * X 2 * X 3) ^ 2 * X 4 ^ 2) := by
  intro x₂ y f₁ f₂ M I₁
  have hM : M = 4 * X 2 * X 3 := by
    dsimp only [M]; rw [Matrix.det_fin_two]; simp [f₁, f₂, pderiv_X]; ring
  refine ⟨?_, ?_, hM, ?_⟩
  · simp only [f₁, y, map_sub, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    calc (x₂ * ↑θ₃) ^ 2 - x₂ ^ 2 * (↑θ₃ ^ 3 * (↑(θ₄⁻¹) : A') ^ 2) * (↑θ₄ ^ 2 * (↑(θ₃⁻¹) : A'))
        = x₂ ^ 2 * ↑θ₃ ^ 2 - x₂ ^ 2 * (↑θ₃ ^ 2 * (↑θ₃ * (↑(θ₃⁻¹) : A')) *
            (↑θ₄ * (↑(θ₄⁻¹) : A')) ^ 2) := by ring
      _ = 0 := by simp [Units.mul_inv]
  · simp only [f₂, y, map_sub, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    calc (x₂ * ↑θ₄) ^ 2 - x₂ * (↑θ₄ ^ 2 * (↑(θ₃⁻¹) : A')) * (x₂ * ↑θ₃)
        = x₂ ^ 2 * ↑θ₄ ^ 2 - x₂ ^ 2 * ↑θ₄ ^ 2 * (↑θ₃ * (↑(θ₃⁻¹) : A')) := by ring
      _ = 0 := by simp [Units.mul_inv]
  · have hq := mk_sq_eq_of_neg_add_mem (Ideal.subset_span (Or.inr (Or.inr rfl)) :
        -C (ex10LocalX2 ^ 2) + rename Fin.castSucc M * X 4 ∈ I₁)
    have hM' : (4 * X 2 * X 3 : MvPolynomial (Fin 5) ex10LocalRing) = rename Fin.castSucc M := by
      rw [hM]; simp [map_mul, map_ofNat, rename_X]
    rw [show (ex10LocalX2 ^ 4 : ex10LocalRing) = (ex10LocalX2 ^ 2) ^ 2 by ring, map_pow, hM']
    exact hq

end Ex10

section Section3Examples

/-- Remark (`main.tex:379`): for nonzero `u ∈ maximalIdeal A` and `d ≠ 0` in a 1-dim Noetherian
local domain `A`, `A / (d² u)` is Artinian local with nilpotent maximal ideal. -/
theorem artinian_quotient_mul_mem_maximalIdeal
    {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (hdimA : ringKrullDim A = 1) {d u : A} (hd0 : d ≠ 0) (hu0 : u ≠ 0) (hu : u ∈ maximalIdeal A) :
    ∃ _ : IsLocalRing (A ⧸ Ideal.span {d ^ 2 * u}),
      IsArtinianRing (A ⧸ Ideal.span {d ^ 2 * u}) ∧
        ∃ N : ℕ, (maximalIdeal (A ⧸ Ideal.span {d ^ 2 * u})) ^ N = ⊥ :=
  artinian_quotient_of_dim_one_local_domain hdimA
    (mul_ne_zero (pow_ne_zero 2 hd0) hu0) ((maximalIdeal A).mul_mem_left _ hu)

/-- Singular ideal equality in `ex 14` (`main.tex:431-433`):
`(2a₁a₃a + a₁a - 1, a₃² + a₃ + 1) = (3a₁a + 2a₃ + 1, a₃² + a₃ + 1)` in `ℚ[a₁, a₃, a]`. -/
theorem ex14_ideal_eq :
    Ideal.span ({2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) ℚ)) =
      Ideal.span ({3 * X 0 * X 2 + 2 * X 1 + 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) ℚ)) := by
  let q : MvPolynomial (Fin 3) ℚ := X 1 ^ 2 + X 1 + 1
  refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro s (rfl | rfl)
  · have h13 : C (1 / 3 : ℚ) * 3 = (1 : MvPolynomial (Fin 3) ℚ) := by
      rw [← map_ofNat (C : ℚ →+* _) 3, ← map_mul]; norm_num
    exact (show (2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1 : MvPolynomial (Fin 3) ℚ) =
        C (1 / 3 : ℚ) * ((2 * X 1 + 1) * (3 * X 0 * X 2 + 2 * X 1 + 1) - 4 * q) by
          simp only [q]; linear_combination -(2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1) * h13) ▸
      Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _
        (Ideal.subset_span (Or.inl rfl))) (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))))
  · exact Ideal.subset_span (Or.inr rfl)
  · exact (show (3 * X 0 * X 2 + 2 * X 1 + 1 : MvPolynomial (Fin 3) ℚ) =
        4 * X 0 * X 2 * q - (2 * X 1 + 1) * (2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1) by
          simp only [q]; ring) ▸ Ideal.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
  · exact Ideal.subset_span (Or.inr rfl)

/-- Singular ideal equality in `ex 4'.2` (`main.tex:463`):
`(a₁²a₃²a - 1, a₃² + a₃ + 1) = (a₁²a - a₃, a₃² + a₃ + 1)` in `ℚ[a₁, a₃, a]`. -/
theorem ex4'2_ideal_eq :
    Ideal.span ({X 0 ^ 2 * X 1 ^ 2 * X 2 - 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) ℚ)) =
      Ideal.span ({X 0 ^ 2 * X 2 - X 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) ℚ)) := by
  refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro s (rfl | rfl)
  · exact (show (X 0 ^ 2 * X 1 ^ 2 * X 2 - 1 : MvPolynomial (Fin 3) ℚ) =
        X 1 ^ 2 * (X 0 ^ 2 * X 2 - X 1) + (X 1 - 1) * (X 1 ^ 2 + X 1 + 1) by ring) ▸
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
  · exact Ideal.subset_span (Or.inr rfl)
  · exact (show (X 0 ^ 2 * X 2 - X 1 : MvPolynomial (Fin 3) ℚ) =
        X 1 * (X 0 ^ 2 * X 1 ^ 2 * X 2 - 1) -
          X 0 ^ 2 * X 2 * (X 1 - 1) * (X 1 ^ 2 + X 1 + 1) by ring) ▸
      Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
  · exact Ideal.subset_span (Or.inr rfl)

/-- Power identities for `d³` in `ex 15` (`(x₁x₃²)³ = x₃⁸`, `main.tex:477`) and `ex 16`
(`(x₂⁴)³ = x₁⁸`, `main.tex:507`). -/
theorem ex15_ex16_d_cube_eq :
    (ex7X 0 * ex7X 2 ^ 2) ^ 3 = ex7X 2 ^ 8 ∧ ex10LocalX2 ^ 12 = ex10LocalX1 ^ 8 := by
  refine ⟨by rw [mul_pow, ← pow_mul, ex7X_cube_eq.1]; ring, ?_⟩
  have hrel : Ideal.Quotient.mk ex10RelIdeal (X 0 ^ 2) =
      Ideal.Quotient.mk ex10RelIdeal (X 1 ^ 3) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have h1 : (Ideal.Quotient.mk ex10RelIdeal (X 0) : ex10CoordRing) ^ 2 =
      (Ideal.Quotient.mk ex10RelIdeal (X 1) : ex10CoordRing) ^ 3 :=
    (((Ideal.Quotient.mk ex10RelIdeal).map_pow (X 0) 2).symm.trans hrel).trans
      ((Ideal.Quotient.mk ex10RelIdeal).map_pow (X 1) 3)
  have hloc : ex10LocalX1 ^ 2 = ex10LocalX2 ^ 3 :=
    calc ex10LocalX1 ^ 2
        = algebraMap ex10CoordRing ex10LocalRing
            ((Ideal.Quotient.mk ex10RelIdeal (X 0) : ex10CoordRing) ^ 2) :=
          ((algebraMap ex10CoordRing ex10LocalRing).map_pow _ 2).symm
      _ = algebraMap ex10CoordRing ex10LocalRing
            ((Ideal.Quotient.mk ex10RelIdeal (X 1) : ex10CoordRing) ^ 3) :=
          congrArg (algebraMap ex10CoordRing ex10LocalRing) h1
      _ = ex10LocalX2 ^ 3 := (algebraMap ex10CoordRing ex10LocalRing).map_pow _ 3
  rw [show (12 : ℕ) = 3 * 4 by norm_num, pow_mul, ← hloc]; ring

/-- If `1 - θ` is nilpotent (`(1 - θ) ^ e = 0`), then `θ` is a unit with geometric-series inverse
`∑ j : Fin e, (1 - θ) ^ (j : ℕ)` (`main.tex:495`). -/
theorem ex16_isUnit_of_isNilpotent_one_sub {R : Type*} [CommRing R] {θ : R} {e : ℕ}
    (he : (1 - θ) ^ e = 0) :
    θ * (∑ j : Fin e, (1 - θ) ^ (j : ℕ)) = 1 ∧ IsUnit θ := by
  have hg : θ * (∑ j : Fin e, (1 - θ) ^ (j : ℕ)) = 1 := by
    have h1 := mul_neg_geom_sum (1 - θ) e
    rw [show (1 - (1 - θ) : R) = θ by ring, he, sub_zero] at h1; rwa [Fin.sum_univ_eq_sum_range]
  exact ⟨hg, IsUnit.of_mul_eq_one _ hg⟩

end Section3Examples

section Section5Examples

private lemma sec5_scaled_identities {n : ℕ} {D R : Type*} [CommRing D] [IsDomain D]
    [CommRing R] (H₀ G₀ : Matrix (Fin n) (Fin n) D) (H G' : Matrix (Fin n) (Fin n) R)
    (d₀ : D) (hd₀ : d₀ ≠ 0) (hdet₀ : H₀.det = d₀) (hmul₀ : H₀ * G₀ = d₀ • 1)
    (ψ : D →+* R) (hH : H₀.map ψ = H) (hG : G₀.map ψ = G') (s : R) :
    H.det = ψ d₀ ∧ s • G' = s • H.adjugate ∧ (s • G') * H = (ψ d₀ * s) • 1 ∧
      H * (s • G') = (ψ d₀ * s) • 1 := by
  have hadj₀ : G₀ = H₀.adjugate := Matrix.ext fun i j ↦ mul_left_cancel₀ hd₀ <| by
    have h1 : d₀ • G₀ = d₀ • H₀.adjugate := by
      calc d₀ • G₀ = (H₀.adjugate * H₀) * G₀ := by
            rw [Matrix.adjugate_mul, hdet₀, Matrix.smul_mul, Matrix.one_mul]
        _ = H₀.adjugate * (H₀ * G₀) := Matrix.mul_assoc _ _ _
        _ = d₀ • H₀.adjugate := by rw [hmul₀, Matrix.mul_smul, Matrix.mul_one]
    simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h1 i) j
  have hdet : H.det = ψ d₀ := by
    rw [← hH]; change (ψ.mapMatrix H₀).det = ψ d₀; rw [← RingHom.map_det, hdet₀]
  have hadj : G' = H.adjugate := by
    rw [← hG, ← hH]; change ψ.mapMatrix G₀ = (ψ.mapMatrix H₀).adjugate
    rw [hadj₀, RingHom.map_adjugate]
  refine ⟨hdet, by rw [hadj], ?_, ?_⟩ <;>
    simp only [hadj, Matrix.smul_mul, Matrix.mul_smul, Matrix.adjugate_mul, Matrix.mul_adjugate,
      hdet, smul_smul, mul_comm]

private lemma det_border4 {D : Type*} [CommRing D] (a b c d e : D) :
    (Matrix.of ![![a, b, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![c, d, 0, e]]).det = b * e := by
  have hs (p : Fin 4) (i : Fin 3) :
      p.succAbove i = ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] p i := by
    fin_cases p <;> fin_cases i <;> decide
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, hs]

/-- Bordered matrix `H` of `ex 21` (`main.tex:638-642`). -/
@[expose] noncomputable def sec5Ex21H (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of ![![2 * X 0 + X 1, X 0 + 2 * X 1, 0, 0], ![0, 0, 1, 0],
    ![1, 0, 0, 0], ![X 3, 2 * X 3, 0, X 0 + 2 * X 1]]

/-- Adjugate factor `G'` of `sec5Ex21H` (`main.tex:643-649`). -/
@[expose] noncomputable def sec5Ex21G' (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of ![![0, 0, (X 0 + 2 * X 1) ^ 2, 0],
    ![X 0 + 2 * X 1, 0, -2 * X 0 ^ 2 - 5 * X 0 * X 1 - 2 * X 1 ^ 2, 0],
    ![0, (X 0 + 2 * X 1) ^ 2, 0, 0], ![-2 * X 3, 0, 3 * X 0 * X 3, X 0 + 2 * X 1]]

/-- Scaled adjugate `G = Y₄² • G'` of `ex 21` (`main.tex:643-649`). -/
@[expose] noncomputable def sec5Ex21G (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  (X 3 ^ 2 : MvPolynomial (Fin 4) R) • sec5Ex21G' R

/-- Bordered Jacobian determinant, adjugate, and `G * H = H * G = ((Y₁ + 2Y₂)² Y₄²) • 1`
identities for `ex 21` (`main.tex:638-649`). -/
theorem sec5Ex21_identities (R : Type*) [CommRing R] :
    (sec5Ex21H R).det = (X 0 + 2 * X 1) ^ 2 ∧
      sec5Ex21G R = (X 3 ^ 2 : MvPolynomial (Fin 4) R) • (sec5Ex21H R).adjugate ∧
      sec5Ex21G R * sec5Ex21H R = ((X 0 + 2 * X 1) ^ 2 * X 3 ^ 2 : MvPolynomial (Fin 4) R) • 1 ∧
      sec5Ex21H R * sec5Ex21G R = ((X 0 + 2 * X 1) ^ 2 * X 3 ^ 2 : MvPolynomial (Fin 4) R) • 1 := by
  let ψ : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 4) R := map (Int.castRingHom R)
  have hres := sec5_scaled_identities (sec5Ex21H ℤ) (sec5Ex21G' ℤ)
    (sec5Ex21H R) (sec5Ex21G' R) ((X 0 + 2 * X 1) ^ 2)
    (fun h0 ↦ by have := congrArg (eval ![1, 0, 0, 0]) h0; norm_num at this)
    (by dsimp [sec5Ex21H]; rw [det_border4]; ring)
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sec5Ex21H, sec5Ex21G'] <;> ring)
    ψ (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sec5Ex21H, ψ])
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sec5Ex21G', ψ]) (X 3 ^ 2)
  rw [show ψ ((X 0 + 2 * X 1) ^ 2) = (X 0 + 2 * X 1) ^ 2 by simp [ψ]] at hres
  exact hres

/-- Bordered matrix `H` of `ex 4'.3` (`main.tex:737-741`). -/
@[expose] noncomputable def sec5Ex4'3H (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of ![![3 * X 0 ^ 2, -3 * X 1 ^ 2, 0, 0], ![0, 0, 1, 0],
    ![1, 0, 0, 0], ![0, -6 * X 1 * X 3, 0, -3 * X 1 ^ 2]]

/-- Exact adjugate `G'` of `sec5Ex4'3H` (`G'[2,3] = 9Y₁²Y₂²`, correcting `-3Y₁²Y₂²` in
`main.tex:746`). -/
@[expose] noncomputable def sec5Ex4'3G' (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of ![![0, 0, 9 * X 1 ^ 4, 0], ![-3 * X 1 ^ 2, 0, 9 * X 0 ^ 2 * X 1 ^ 2, 0],
    ![0, 9 * X 1 ^ 4, 0, 0], ![6 * X 1 * X 3, 0, -18 * X 0 ^ 2 * X 1 * X 3, -3 * X 1 ^ 2]]

/-- Scaled adjugate `G = Y₄² • G'` of `ex 4'.3` (`main.tex:743-749`). -/
@[expose] noncomputable def sec5Ex4'3G (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  (X 3 ^ 2 : MvPolynomial (Fin 4) R) • sec5Ex4'3G' R

/-- Bordered Jacobian determinant, adjugate, and `G * H = H * G = (9Y₂⁴ Y₄²) • 1` identities
for `ex 4'.3` (`main.tex:737-749`). -/
theorem sec5Ex4'3_identities (R : Type*) [CommRing R] :
    (sec5Ex4'3H R).det = 9 * X 1 ^ 4 ∧
      sec5Ex4'3G R = (X 3 ^ 2 : MvPolynomial (Fin 4) R) • (sec5Ex4'3H R).adjugate ∧
      sec5Ex4'3G R * sec5Ex4'3H R = (9 * X 1 ^ 4 * X 3 ^ 2 : MvPolynomial (Fin 4) R) • 1 ∧
      sec5Ex4'3H R * sec5Ex4'3G R = (9 * X 1 ^ 4 * X 3 ^ 2 : MvPolynomial (Fin 4) R) • 1 := by
  let ψ : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 4) R := map (Int.castRingHom R)
  have hres := sec5_scaled_identities (sec5Ex4'3H ℤ) (sec5Ex4'3G' ℤ)
    (sec5Ex4'3H R) (sec5Ex4'3G' R) (9 * X 1 ^ 4)
    (fun h0 ↦ by have := congrArg (eval ![0, 1, 0, 0]) h0; norm_num at this)
    (by dsimp [sec5Ex4'3H]; rw [det_border4]; ring)
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sec5Ex4'3H, sec5Ex4'3G'] <;> ring)
    ψ (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sec5Ex4'3H, ψ])
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sec5Ex4'3G', ψ]) (X 3 ^ 2)
  rw [show ψ (9 * X 1 ^ 4) = 9 * X 1 ^ 4 by simp [ψ, map_ofNat]] at hres
  exact hres

/-- Bordered matrix `H` of `ex 15` (`main.tex:800-805`). -/
@[expose] noncomputable def sec5Ex15H {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of ![![C x₂, -C x₁, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, -C (x₁ * x₃ ^ 2)]]

/-- Scaled adjugate `G = (x₃² Y₄²) • adj(H)` of `ex 15` (`main.tex:806-812`). -/
@[expose] noncomputable def sec5Ex15G {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  (X 3 ^ 2 : MvPolynomial (Fin 4) R) • Matrix.of
    ![![0, 0, C (x₁ ^ 2 * x₃ ^ 4), 0], ![-C (x₁ * x₃ ^ 4), 0, C (x₁ * x₂ * x₃ ^ 4), 0],
      ![0, C (x₁ ^ 2 * x₃ ^ 4), 0, 0], ![0, 0, 0, -C (x₁ * x₃ ^ 2)]]

/-- Bordered Jacobian determinant, adjugate, and `G * H = H * G = (x₁²x₃⁴ Y₄²) • 1` identities
for `ex 15` (`main.tex:800-812`). -/
theorem sec5Ex15_identities {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (sec5Ex15H x₁ x₂ x₃).det = C (x₁ ^ 2 * x₃ ^ 2) ∧
      sec5Ex15G x₁ x₂ x₃ = (C (x₃ ^ 2) * X 3 ^ 2 : MvPolynomial (Fin 4) R) •
        (sec5Ex15H x₁ x₂ x₃).adjugate ∧
      sec5Ex15G x₁ x₂ x₃ * sec5Ex15H x₁ x₂ x₃ =
        (C (x₁ ^ 2 * x₃ ^ 4) * X 3 ^ 2 : MvPolynomial (Fin 4) R) • 1 ∧
      sec5Ex15H x₁ x₂ x₃ * sec5Ex15G x₁ x₂ x₃ =
        (C (x₁ ^ 2 * x₃ ^ 4) * X 3 ^ 2 : MvPolynomial (Fin 4) R) • 1 := by
  let H₀ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) ℤ) :=
    Matrix.of ![![X 1, -X 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, -(X 0 * X 2 ^ 2)]]
  let G₀ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) ℤ) :=
    Matrix.of ![![0, 0, X 0 ^ 2 * X 2 ^ 2, 0], ![-(X 0 * X 2 ^ 2), 0, X 0 * X 1 * X 2 ^ 2, 0],
      ![0, X 0 ^ 2 * X 2 ^ 2, 0, 0], ![0, 0, 0, -X 0]]
  let ψ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 4) R :=
    C.comp (eval₂Hom (Int.castRingHom R) ![x₁, x₂, x₃])
  have hres := sec5_scaled_identities H₀ G₀ (sec5Ex15H x₁ x₂ x₃) (G₀.map ψ) (X 0 ^ 2 * X 2 ^ 2)
    (fun h0 ↦ by have := congrArg (eval ![1, 0, 1]) h0; norm_num at this)
    (by dsimp [H₀]; rw [det_border4]; ring)
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, H₀, G₀] <;> ring)
    ψ (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [H₀, sec5Ex15H, ψ])
    rfl (C (x₃ ^ 2) * X 3 ^ 2)
  have hG : (C (x₃ ^ 2) * X 3 ^ 2 : MvPolynomial (Fin 4) R) • (G₀.map ψ) = sec5Ex15G x₁ x₂ x₃ :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, G₀, sec5Ex15G, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [ψ] <;> ring
  have hsc : C (x₁ ^ 2 * x₃ ^ 2) * (C (x₃ ^ 2) * X 3 ^ 2) =
      (C (x₁ ^ 2 * x₃ ^ 4) * X 3 ^ 2 : MvPolynomial (Fin 4) R) := by
    rw [← mul_assoc, ← map_mul]; ring_nf
  rw [hG, show ψ (X 0 ^ 2 * X 2 ^ 2) = C (x₁ ^ 2 * x₃ ^ 2) by simp [ψ]] at hres
  exact ⟨hres.1, hres.2.1, hsc ▸ hres.2.2.1, hsc ▸ hres.2.2.2⟩

/-- For any polynomial `F` of total degree `≤ 1`, `taylorScaledQuadRemainder` vanishes
(`main.tex:822`). -/
theorem taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one {D : Type*} [CommRing D]
    {n : ℕ} (s d : D) (y' : Fin n → D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    {F : MvPolynomial (Fin n) D} (hF : F.totalDegree ≤ 1) :
    taylorScaledQuadRemainder s d y' G p F = 0 := by
  rw [taylorScaledQuadRemainder_def]; refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hle : α.sum (fun _ m ↦ m) ≤ 1 :=
    (Finset.le_sup (f := fun β : Fin n →₀ ℕ ↦ β.sum fun _ m ↦ m)
      (Finset.mem_filter.mp hα).1).trans ((totalDegree_taylor_le y' F).trans hF)
  rw [Finset.mem_filter] at hα; omega

/-- Vanishing of `Q₁ = 0` and `Q₂ = 0` for the linear equations of `ex 15` (`main.tex:823-825`). -/
theorem sec5Ex15_quadRemainder_eq_zero {D : Type*} [CommRing D] (x₁ x₂ x₃ s d : D)
    (y' : Fin 4 → D) (G : Matrix (Fin 4) (Fin 4) D) (p : ℕ) :
    taylorScaledQuadRemainder s d y' G p (C x₂ * X 0 - C x₁ * X 1) = 0 ∧
      taylorScaledQuadRemainder s d y' G p (C (x₁ * x₃ ^ 2) * X 3 - C (x₁ * x₃ ^ 2)) = 0 := by
  have hdm (c : D) (i : Fin 4) : (C c * X i : MvPolynomial (Fin 4) D).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      rcases subsingleton_or_nontrivial D with _ | _ <;> [simp [Subsingleton.elim (X i) 0]; simp])
  exact ⟨taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one s d y' G p <|
      (totalDegree_sub _ _).trans (max_le (hdm x₂ 0) (hdm x₁ 1)),
    taylorScaledQuadRemainder_eq_zero_of_totalDegree_le_one s d y' G p <|
      (totalDegree_sub _ _).trans
        (max_le (hdm (x₁ * x₃ ^ 2) 3) (by rw [totalDegree_C]; exact Nat.zero_le 1))⟩

/-- Bordered matrix `H` of `ex 16` Sec. 5 (`main.tex:896-902`). -/
@[expose] noncomputable def sec5Ex16H {R : Type*} [CommRing R] (x₁ x₂ : R) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R) :=
  Matrix.of
    ![![0, C x₂ * X 2, C x₂ * X 1, -2 * X 3, 0],
      ![C (x₁ ^ 2) * X 1, C (x₁ ^ 2) * X 0, -2 * X 2, 0, 0],
      ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 4 * X 3 * X 4, 4 * X 2 * X 4, 4 * X 2 * X 3]]

/-- Exact adjugate `G'` of `sec5Ex16H` (correcting missing factors of `4` on `G[4,3]`, `G[5,2]`,
`G[5,3]`, `G[5,4]` in `main.tex:908-910`). -/
@[expose] noncomputable def sec5Ex16G' {R : Type*} [CommRing R] (x₁ x₂ : R) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R) :=
  Matrix.of
    ![![0, 0, 0, 16 * X 2 ^ 2 * X 3 ^ 2, 0], ![0, 0, 16 * X 2 ^ 2 * X 3 ^ 2, 0, 0],
      ![0, -8 * X 2 * X 3 ^ 2, 8 * C (x₁ ^ 2) * X 0 * X 2 * X 3 ^ 2,
        8 * C (x₁ ^ 2) * X 1 * X 2 * X 3 ^ 2, 0],
      ![-8 * X 2 ^ 2 * X 3, -4 * C x₂ * X 1 * X 2 * X 3,
        4 * C (x₁ ^ 2 * x₂) * X 0 * X 1 * X 2 * X 3 + 8 * C x₂ * X 2 ^ 3 * X 3,
        4 * C (x₁ ^ 2 * x₂) * X 1 ^ 2 * X 2 * X 3, 0],
      ![8 * X 2 ^ 2 * X 4, 4 * C x₂ * X 1 * X 2 * X 4 + 8 * X 3 ^ 2 * X 4,
        -4 * C (x₁ ^ 2 * x₂) * X 0 * X 1 * X 2 * X 4 - 8 * C x₂ * X 2 ^ 3 * X 4 -
          8 * C (x₁ ^ 2) * X 0 * X 3 ^ 2 * X 4,
        -4 * C (x₁ ^ 2 * x₂) * X 1 ^ 2 * X 2 * X 4 - 8 * C (x₁ ^ 2) * X 1 * X 3 ^ 2 * X 4,
        4 * X 2 * X 3]]

/-- Scaled adjugate `G = Y₅² • G'` of `ex 16` Sec. 5 (`main.tex:903-910`). -/
@[expose] noncomputable def sec5Ex16G {R : Type*} [CommRing R] (x₁ x₂ : R) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R) :=
  (X 4 ^ 2 : MvPolynomial (Fin 5) R) • sec5Ex16G' x₁ x₂

/-- Bordered Jacobian determinant, adjugate, and `G * H = H * G = (16 Y₃² Y₄² Y₅²) • 1`
identities for `ex 16` Sec. 5 (`main.tex:896-910`). -/
theorem sec5Ex16_identities {R : Type*} [CommRing R] (x₁ x₂ : R) :
    (sec5Ex16H x₁ x₂).det = 16 * X 2 ^ 2 * X 3 ^ 2 ∧
      sec5Ex16G x₁ x₂ = (X 4 ^ 2 : MvPolynomial (Fin 5) R) • (sec5Ex16H x₁ x₂).adjugate ∧
      sec5Ex16G x₁ x₂ * sec5Ex16H x₁ x₂ =
        (16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 : MvPolynomial (Fin 5) R) • 1 ∧
      sec5Ex16H x₁ x₂ * sec5Ex16G x₁ x₂ =
        (16 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 : MvPolynomial (Fin 5) R) • 1 := by
  let H₀ := sec5Ex16H (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
  let G₀ := sec5Ex16G' (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
  let ψ : MvPolynomial (Fin 5) (MvPolynomial (Fin 2) ℤ) →+* MvPolynomial (Fin 5) R :=
    eval₂Hom (eval₂Hom (C.comp (Int.castRingHom R)) ![C x₁, C x₂]) X
  have hdet0 : H₀.det = 16 * X 2 ^ 2 * X 3 ^ 2 := by
    let p : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 1 2
    let e := (finSumFinEquiv (m := 2) (n := 3)).symm
    let B := (H₀.submatrix p id).reindex e e
    have hpv (k : Fin 5) : p k = ![3, 2, 1, 0, 4] k := by fin_cases k <;> decide
    have he0 (i : Fin 2) : e.symm (Sum.inl i) = ![0, 1] i := by fin_cases i <;> decide
    have he1 (i : Fin 3) : e.symm (Sum.inr i) = ![2, 3, 4] i := by fin_cases i <;> decide
    have hsub : H₀.det = B.det := by
      rw [Matrix.det_reindex_self e _, Matrix.det_permute,
        show (Equiv.Perm.sign p : MvPolynomial (Fin 5) (MvPolynomial (Fin 2) ℤ)) = 1 by
          simp [p, Equiv.Perm.sign_mul], one_mul]
    have h11 : B.toBlocks₁₁ = 1 := Matrix.ext fun i j ↦ by
      change H₀ (p (e.symm (Sum.inl i))) (e.symm (Sum.inl j)) =
        (1 : Matrix (Fin 2) (Fin 2) _) i j
      fin_cases i <;> fin_cases j <;> simp [he0, hpv, H₀, sec5Ex16H]
    have h12 : B.toBlocks₁₂ = 0 := Matrix.ext fun i j ↦ by
      change H₀ (p (e.symm (Sum.inl i))) (e.symm (Sum.inr j)) = 0
      fin_cases i <;> fin_cases j <;> simp [he0, he1, hpv, H₀, sec5Ex16H]
    have h22m : B.toBlocks₂₂ = Matrix.of ![![-2 * X 2, 0, 0], ![C (X 1) * X 1, -2 * X 3, 0],
        ![4 * X 3 * X 4, 4 * X 2 * X 4, 4 * X 2 * X 3]] := Matrix.ext fun i j ↦ by
      change H₀ (p (e.symm (Sum.inr i))) (e.symm (Sum.inr j)) = _
      fin_cases i <;> fin_cases j <;> simp [he1, hpv, H₀, sec5Ex16H]
    rw [hsub, ← Matrix.fromBlocks_toBlocks B, h12, Matrix.det_fromBlocks_zero₁₂, h11,
      Matrix.det_one, one_mul, h22m, Matrix.det_fin_three]; simp; ring
  have hres := sec5_scaled_identities H₀ G₀ (sec5Ex16H x₁ x₂)
    (sec5Ex16G' x₁ x₂) (16 * X 2 ^ 2 * X 3 ^ 2)
    (fun h0 ↦ by have h1 := congrArg (eval 0) (congrArg (eval ![0, 0, 1, 1, 0]) h0)
                 simp [map_ofNat] at h1)
    hdet0 (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, H₀, G₀, sec5Ex16H, sec5Ex16G',
        map_mul, map_pow] <;> ring)
    ψ (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [H₀, sec5Ex16H, ψ, map_ofNat, map_mul, map_pow, map_neg])
    (Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, G₀, sec5Ex16G', Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        simp [ψ, map_ofNat, map_mul, map_pow, map_neg, map_add, map_sub]) (X 4 ^ 2)
  rw [show ψ (16 * X 2 ^ 2 * X 3 ^ 2) = 16 * X 2 ^ 2 * X 3 ^ 2 by simp [ψ, map_ofNat]] at hres
  exact hres

/-- In any Noetherian ring `A`, `(0 :_A d^r)` stabilizes (`∃ r, (0 :_A d^r) = (0 :_A d^(r+1))`,
`main.tex:1035`). -/
theorem exists_colon_pow_eq_colon_pow_succ {A : Type*} [CommRing A] [IsNoetherianRing A]
    (d : A) :
    ∃ r : ℕ, (⊥ : Ideal A).colon (Ideal.span {d ^ r}) =
      (⊥ : Ideal A).colon (Ideal.span {d ^ (r + 1)}) := by
  let f : ℕ →o Ideal A :=
    { toFun := fun r ↦ (⊥ : Ideal A).colon (Ideal.span {d ^ r})
      monotone' := fun r s hrs x hx ↦ by
        rw [Submodule.mem_colon] at hx ⊢; rintro y hy
        rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy; obtain ⟨k, rfl⟩ := hy
        have hxdr : x * d ^ r = 0 := by simpa using hx (d ^ r) (Ideal.subset_span rfl)
        rw [smul_eq_mul,
          show d ^ s = d ^ r * d ^ (s - r) by rw [← pow_add, Nat.add_sub_cancel' hrs],
          show x * (d ^ r * d ^ (s - r) * k) = (x * d ^ r) * (d ^ (s - r) * k) by ring,
          hxdr, zero_mul]
        exact Submodule.zero_mem _ }
  obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  exact ⟨r, hr (r + 1) (Nat.le_succ r)⟩

end Section5Examples

section Section5ErrataDisproofs

/-- Printed matrix `G'` of `ex 4'.3` (`main.tex:743-749`), printing `-3Y₁²Y₂²` at position
`(1, 2)` (1-indexed `[2, 3]`) instead of `9Y₁²Y₂²`. -/
@[expose] noncomputable def sec5Ex4'3PrintedG' (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of ![![0, 0, 9 * X 1 ^ 4, 0], ![-3 * X 1 ^ 2, 0, -3 * X 0 ^ 2 * X 1 ^ 2, 0],
    ![0, 9 * X 1 ^ 4, 0, 0], ![6 * X 1 * X 3, 0, -18 * X 0 ^ 2 * X 1 * X 3, -3 * X 1 ^ 2]]

/-- The printed `G'` matrix in `main.tex:746` is not `(sec5Ex4'3H ℚ).adjugate` and fails
`H * G' = det(H) • 1` at entry `(0, 2)`. -/
theorem sec5Ex4'3_printed_matrix_ne_adjugate :
    sec5Ex4'3PrintedG' ℚ ≠ (sec5Ex4'3H ℚ).adjugate ∧
      (sec5Ex4'3H ℚ * sec5Ex4'3PrintedG' ℚ) 0 2 = 36 * X 0 ^ 2 * X 1 ^ 4 ∧
      sec5Ex4'3H ℚ * sec5Ex4'3PrintedG' ℚ ≠
        (sec5Ex4'3H ℚ).det • (1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℚ)) := by
  have hentry : (sec5Ex4'3H ℚ * sec5Ex4'3PrintedG' ℚ) 0 2 = 36 * X 0 ^ 2 * X 1 ^ 4 := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, sec5Ex4'3H, sec5Ex4'3PrintedG']; ring
  have hneq : sec5Ex4'3H ℚ * sec5Ex4'3PrintedG' ℚ ≠
      (sec5Ex4'3H ℚ).det • (1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℚ)) := by
    intro heq
    have h02 := congrFun (congrFun heq 0) 2
    rw [hentry, Matrix.smul_apply, Matrix.one_apply] at h02
    simp only [ite_eq_right (by decide : (0 : Fin 4) ≠ 2), smul_zero] at h02
    have hval := congrArg (eval ![1, 1, 0, 0]) h02
    norm_num at hval
  refine ⟨fun hadj ↦ hneq ?_, hentry, hneq⟩
  rw [hadj, Matrix.mul_adjugate]

/-- Printed matrix `G'` of `ex 16` Sec. 5 (`main.tex:903-910`), omitting factors of `4` on the
`2`-coefficient terms of `G[4,3]`, `G[5,2]`, `G[5,3]`, and `G[5,4]`. -/
@[expose] noncomputable def sec5Ex16PrintedG' {R : Type*} [CommRing R] (x₁ x₂ : R) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R) :=
  Matrix.of
    ![![0, 0, 0, 16 * X 2 ^ 2 * X 3 ^ 2, 0], ![0, 0, 16 * X 2 ^ 2 * X 3 ^ 2, 0, 0],
      ![0, -8 * X 2 * X 3 ^ 2, 8 * C (x₁ ^ 2) * X 0 * X 2 * X 3 ^ 2,
        8 * C (x₁ ^ 2) * X 1 * X 2 * X 3 ^ 2, 0],
      ![-8 * X 2 ^ 2 * X 3, -4 * C x₂ * X 1 * X 2 * X 3,
        4 * C (x₁ ^ 2 * x₂) * X 0 * X 1 * X 2 * X 3 + 2 * C x₂ * X 2 ^ 3 * X 3,
        4 * C (x₁ ^ 2 * x₂) * X 1 ^ 2 * X 2 * X 3, 0],
      ![8 * X 2 ^ 2 * X 4, C x₂ * X 1 * X 2 * X 4 + 2 * X 3 ^ 2 * X 4,
        -4 * C (x₁ ^ 2 * x₂) * X 0 * X 1 * X 2 * X 4 - 2 * C x₂ * X 2 ^ 3 * X 4 -
          2 * C (x₁ ^ 2) * X 0 * X 3 ^ 2 * X 4,
        -4 * C (x₁ ^ 2 * x₂) * X 1 ^ 2 * X 2 * X 4 - 2 * C (x₁ ^ 2) * X 1 * X 3 ^ 2 * X 4,
        4 * X 2 * X 3]]

/-- The printed `G'` matrix in `main.tex:908-910` is not `(sec5Ex16H 1 1).adjugate` and fails
`H * G' = det(H) • 1` at entry `(0, 2)`. -/
theorem sec5Ex16_printed_matrix_ne_adjugate :
    sec5Ex16PrintedG' (1 : ℚ) 1 ≠ (sec5Ex16H (1 : ℚ) 1).adjugate ∧
      sec5Ex16H (1 : ℚ) 1 * sec5Ex16PrintedG' (1 : ℚ) 1 ≠
        (sec5Ex16H (1 : ℚ) 1).det • (1 : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) ℚ)) := by
  have hneq : sec5Ex16H (1 : ℚ) 1 * sec5Ex16PrintedG' (1 : ℚ) 1 ≠
      (sec5Ex16H (1 : ℚ) 1).det • (1 : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) ℚ)) := by
    intro heq
    have h02 := congrFun (congrFun heq 0) 2
    rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.smul_apply, Matrix.one_apply] at h02
    simp only [ite_eq_right (by decide : (0 : Fin 5) ≠ 2), smul_zero, sec5Ex16H,
      sec5Ex16PrintedG', Matrix.of_apply] at h02
    have hval := congrArg (eval ![1, 1, 1, 1, 1]) h02
    simp [map_ofNat] at hval
    norm_num at hval
  exact ⟨fun hadj ↦ hneq (by rw [hadj, Matrix.mul_adjugate]), hneq⟩

/-- Formal power series cusp ring `K⟦x₁, x₂⟧ / (x₁² - x₂³)` for `ex 10` / `ex 16`
(`main.tex:365, 1003`). -/
abbrev ex10PowerSeriesRing (K : Type*) [CommRing K] : Type _ :=
  MvPowerSeries (Fin 2) K ⧸
    Ideal.span {(MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3 : MvPowerSeries (Fin 2) K)}

/-- Disproof of the printed `f₁ = Y₃² - x₁² Y₁ Y₂` relation (`main.tex:899, 1004`): over any
field `K` and parameters `a₁, a₂ : K`, the evaluation `y` from `main.tex:365, 1026-1029` satisfies
`y₃² - x₂² y₁ y₂ = 0` and `y₄² - x₂ y₂ y₃ = 0`, whereas `y₃² - x₁² y₁ y₂ ≠ 0`. -/
theorem sec5Ex16_printed_f1_ne_zero {K : Type*} [Field K] (a₁ a₂ : K) :
    let I : Ideal (MvPowerSeries (Fin 2) K) :=
      Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
    let x₁ : ex10PowerSeriesRing K := Ideal.Quotient.mk I (MvPowerSeries.X 0)
    let x₂ : ex10PowerSeriesRing K := Ideal.Quotient.mk I (MvPowerSeries.X 1)
    let θ₃ : ex10PowerSeriesRing K := 1 + algebraMap K _ a₁ * x₂
    let θ₄ : ex10PowerSeriesRing K := 1 + algebraMap K _ a₂ * x₂ ^ 2
    ∃ (u₃ u₄ : (ex10PowerSeriesRing K)ˣ),
      (u₃ : ex10PowerSeriesRing K) = θ₃ ∧ (u₄ : ex10PowerSeriesRing K) = θ₄ ∧
      let y₁ : ex10PowerSeriesRing K := (u₃ : ex10PowerSeriesRing K) ^ 3 * (↑(u₄⁻¹) : _) ^ 2
      let y₂ : ex10PowerSeriesRing K := (u₄ : ex10PowerSeriesRing K) ^ 2 * (↑(u₃⁻¹) : _)
      let y₃ : ex10PowerSeriesRing K := x₂ * u₃
      let y₄ : ex10PowerSeriesRing K := x₂ * u₄
      y₃ ^ 2 - x₂ ^ 2 * y₁ * y₂ = 0 ∧ y₄ ^ 2 - x₂ * y₂ * y₃ = 0 ∧
        y₃ ^ 2 - x₁ ^ 2 * y₁ * y₂ ≠ 0 := by
  intro I x₁ x₂ θ₃ θ₄
  have hu₃s : IsUnit (1 + MvPowerSeries.C a₁ * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu₄s :
      IsUnit (1 + MvPowerSeries.C a₂ * MvPowerSeries.X 1 ^ 2 : MvPowerSeries (Fin 2) K) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu₃u : IsUnit θ₃ := (Ideal.Quotient.mk I).isUnit_map hu₃s
  have hu₄u : IsUnit θ₄ := (Ideal.Quotient.mk I).isUnit_map hu₄s
  refine ⟨hu₃u.unit, hu₄u.unit, rfl, rfl, ?_, ?_, ?_⟩
  · change (x₂ * θ₃) ^ 2 - x₂ ^ 2 * (θ₃ ^ 3 * (↑(hu₄u.unit⁻¹) : _) ^ 2) *
        (θ₄ ^ 2 * (↑(hu₃u.unit⁻¹) : _)) = 0
    have hid : x₂ ^ 2 * (θ₃ ^ 3 * (↑(hu₄u.unit⁻¹) : _) ^ 2) * (θ₄ ^ 2 * (↑(hu₃u.unit⁻¹) : _)) =
        (x₂ * θ₃) ^ 2 * (θ₃ * (↑(hu₃u.unit⁻¹) : _)) * (θ₄ * (↑(hu₄u.unit⁻¹) : _)) ^ 2 := by ring
    rw [hid, hu₃u.mul_val_inv, hu₄u.mul_val_inv, one_pow, mul_one, mul_one, sub_self]
  · change (x₂ * θ₄) ^ 2 - x₂ * (θ₄ ^ 2 * (↑(hu₃u.unit⁻¹) : _)) * (x₂ * θ₃) = 0
    have hid : x₂ * (θ₄ ^ 2 * (↑(hu₃u.unit⁻¹) : _)) * (x₂ * θ₃) =
        (x₂ * θ₄) ^ 2 * (θ₃ * (↑(hu₃u.unit⁻¹) : _)) := by ring
    rw [hid, hu₃u.mul_val_inv, mul_one, sub_self]
  · intro h0
    have hy12 : (θ₃ ^ 3 * (↑(hu₄u.unit⁻¹) : ex10PowerSeriesRing K) ^ 2) *
        (θ₄ ^ 2 * (↑(hu₃u.unit⁻¹) : _)) = θ₃ ^ 2 := by
      calc (θ₃ ^ 3 * (↑(hu₄u.unit⁻¹) : _) ^ 2) * (θ₄ ^ 2 * (↑(hu₃u.unit⁻¹) : _))
          = θ₃ ^ 2 * (θ₃ * (↑(hu₃u.unit⁻¹) : _)) * (θ₄ * (↑(hu₄u.unit⁻¹) : _)) ^ 2 := by ring
        _ = θ₃ ^ 2 := by rw [hu₃u.mul_val_inv, hu₄u.mul_val_inv, one_pow, mul_one, mul_one]
    have hmul0 : (x₂ ^ 2 - x₁ ^ 2) * θ₃ ^ 2 = 0 := by
      calc (x₂ ^ 2 - x₁ ^ 2) * θ₃ ^ 2
          = (x₂ * θ₃) ^ 2 - x₁ ^ 2 * θ₃ ^ 2 := by ring
        _ = (x₂ * θ₃) ^ 2 - x₁ ^ 2 * ((θ₃ ^ 3 * (↑(hu₄u.unit⁻¹) : _) ^ 2) *
              (θ₄ ^ 2 * (↑(hu₃u.unit⁻¹) : _))) := by rw [hy12]
        _ = 0 := by simpa only [IsUnit.unit_spec, ← mul_assoc] using h0
    have hdiff0 : x₂ ^ 2 - x₁ ^ 2 = 0 := by
      calc x₂ ^ 2 - x₁ ^ 2
          = ((x₂ ^ 2 - x₁ ^ 2) * θ₃ ^ 2) * (↑(hu₃u.unit⁻¹) : ex10PowerSeriesRing K) ^ 2 := by
            rw [mul_assoc, ← mul_pow, hu₃u.mul_val_inv, one_pow, mul_one]
        _ = 0 := by rw [hmul0, zero_mul]
    have hmem : (MvPowerSeries.X 1 ^ 2 - MvPowerSeries.X 0 ^ 2 : MvPowerSeries (Fin 2) K) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [x₁, x₂] using hdiff0)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    let α : Fin 2 →₀ ℕ := Finsupp.single 1 2
    have hlhs : MvPowerSeries.coeff α
        (MvPowerSeries.X 1 ^ 2 - MvPowerSeries.X 0 ^ 2 : MvPowerSeries (Fin 2) K) = 1 := by
      have hX1 : MvPowerSeries.coeff α
          ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) ^ 2) = 1 := by
        rw [MvPowerSeries.coeff_X_pow]; simp [α]
      have hX0 : MvPowerSeries.coeff α
          ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) ^ 2) = 0 := by
        rw [MvPowerSeries.coeff_X_pow]
        simp [α, Finsupp.ext_iff, show (0 : Fin 2) ≠ 1 by decide]
      rw [map_sub, hX1, hX0, sub_zero]
    have hrhs0 : ∀ p : MvPowerSeries (Fin 2) K,
        MvPowerSeries.coeff α (p * MvPowerSeries.X 0 ^ 2) = 0 := fun p ↦ by
      classical
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, ite_eq_right]
      intro hle
      have h0 := hle 0
      simp [α] at h0
    have hrhs1 : ∀ p : MvPowerSeries (Fin 2) K,
        MvPowerSeries.coeff α (p * MvPowerSeries.X 1 ^ 3) = 0 := fun p ↦ by
      classical
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, ite_eq_right]
      intro hle
      have h1 := hle 1
      simp [α] at h1
    have hc := congrArg (MvPowerSeries.coeff α) hq
    rw [hlhs, sub_mul, map_sub, mul_comm (MvPowerSeries.X 0 ^ 2) q, hrhs0 q,
      mul_comm (MvPowerSeries.X 1 ^ 3) q, hrhs1 q, sub_zero] at hc
    exact one_ne_zero hc

end Section5ErrataDisproofs

section IntendedDomainNonVacuity

private lemma algebraMap_residue_surjective_powerSeries (k : Type*) [Field k] :
    Function.Surjective
      ((IsLocalRing.residue (PowerSeries k)).comp (algebraMap k (PowerSeries k))) := by
  intro r
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective r
  refine ⟨PowerSeries.constantCoeff f, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  change (PowerSeries.C (PowerSeries.constantCoeff f) - f : PowerSeries k) ∈
    maximalIdeal (PowerSeries k)
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  simp

/-- Intended-domain non-vacuity check instantiating `lemma_D_smooth_factorization` (`main.tex:393`)
and `theorem_m` (`main.tex:260`) on the 1-dimensional local domain extension
`A = ℚ⟦X⟧ → A' = (ℚ(ω))⟦X⟧` with residue field extension `ℚ ⊂ ℚ(ω)` and singular curve
`I = (Y₀² + Y₀Y₁ + Y₁²)`, `v : (Y₀, Y₁) ↦ (X, ω X)`. -/
theorem theorem_m_intended_domain_nonvacuity :
    let A := PowerSeries ℚ
    let A' := PowerSeries omegaField
    let φ : A →+* A' := PowerSeries.map (algebraMap ℚ omegaField)
    let _ : Algebra A A' := RingHom.toAlgebra φ
    let I : Ideal (MvPolynomial (Fin 2) A) := Ideal.span {X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2}
    ∃ v : (MvPolynomial (Fin 2) A ⧸ I) →ₐ[A] A',
      (∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (w : D →ₐ[A] A') (y' : Fin 2 → D),
        Algebra.IsStandardSmooth A D ∧
          (∀ p ∈ I, MvPolynomial.eval y' (MvPolynomial.map (algebraMap A D) p) ∈
            Ideal.span {algebraMap A D (PowerSeries.X ^ 3)}) ∧
          (∀ j : Fin 2, v (Ideal.Quotient.mk I (X j)) - w (y' j) ∈
            Ideal.span {algebraMap A A' (PowerSeries.X ^ 3)})) ∧
      (∃ (n' : ℕ) (I' : Ideal (MvPolynomial (Fin n') A))
        (g : MvPolynomial (Fin 2) A ⧸ I →ₐ[A] MvPolynomial (Fin n') A ⧸ I')
        (h : MvPolynomial (Fin n') A ⧸ I' →ₐ[A] A'),
        IsPopescuStandardSmooth A I' ∧
          Algebra.IsStandardSmooth A (MvPolynomial (Fin n') A ⧸ I') ∧
          h.comp g = v) := by
  intro A A' φ _ I
  let v_poly : MvPolynomial (Fin 2) A →ₐ[A] A' :=
    aeval ![PowerSeries.X, PowerSeries.C omegaRoot * PowerSeries.X]
  let _ : Algebra ℚ A' := RingHom.toAlgebra (φ.comp (algebraMap ℚ A))
  have hdimA : ringKrullDim A = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one A
  have hdimA' : ringKrullDim A' = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one A'
  have hnotField : ¬ IsField A := fun hf ↦
    (inferInstance : IsDiscreteValuationRing A).not_a_field'
      (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
  let _ : IsDedekindDomain A :=
    ((IsDiscreteValuationRing.TFAE A hnotField).out 1 3).mp
      (inferInstance : IsDiscreteValuationRing A)
  let _ : Module.IsTorsionFree A A' :=
    { isSMulRegular := fun r hr x y hxy ↦ by
        change φ r * x = φ r * y at hxy
        have hr0 : r ≠ 0 := fun h0 ↦ one_ne_zero (hr.1 (by simp [h0]))
        have hφr : φ r ≠ 0 := fun h0 ↦
          hr0 (PowerSeries.map_injective (algebraMap ℚ omegaField)
            (algebraMap ℚ omegaField).injective (h0.trans (map_zero φ).symm))
        exact mul_left_cancel₀ hφr hxy }
  have hflat : Module.Flat A A' := inferInstance
  have hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A' := by
    change (maximalIdeal (PowerSeries ℚ)).map φ = maximalIdeal (PowerSeries omegaField)
    rw [PowerSeries.maximalIdeal_eq_span_X, PowerSeries.maximalIdeal_eq_span_X,
      Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (PowerSeries.map_X _)
  have hsurj_k : Function.Surjective ((IsLocalRing.residue A).comp (algebraMap ℚ A)) :=
    algebraMap_residue_surjective_powerSeries ℚ
  have hsurj_k' : Function.Surjective ((IsLocalRing.residue A').comp (algebraMap omegaField A')) :=
    algebraMap_residue_surjective_powerSeries omegaField
  have hcomm : ∀ c : ℚ, algebraMap A A' (algebraMap ℚ A c) =
      algebraMap omegaField A' (algebraMap ℚ omegaField c) := fun c ↦ by
    change PowerSeries.map (algebraMap ℚ omegaField) (PowerSeries.C c) =
      PowerSeries.C (algebraMap ℚ omegaField c)
    simp
  have hv_ker : I ≤ RingHom.ker v_poly.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change v_poly (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) = 0
    simp only [v_poly, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc PowerSeries.X ^ 2 + PowerSeries.X * (PowerSeries.C omegaRoot * PowerSeries.X) +
          (PowerSeries.C omegaRoot * PowerSeries.X) ^ 2
        = PowerSeries.X ^ 2 * PowerSeries.C (1 + omegaRoot + omegaRoot ^ 2) := by
          simp only [map_add, map_one, map_pow]; ring
      _ = 0 := by rw [show 1 + omegaRoot + omegaRoot ^ 2 = 0 by linear_combination omegaRoot_sq,
        map_zero, mul_zero]
  let v : (MvPolynomial (Fin 2) A ⧸ I) →ₐ[A] A' := Ideal.Quotient.liftₐ I v_poly hv_ker
  have hXd : (PowerSeries.X : A) ∈ maximalIdeal A := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; exact Ideal.subset_span rfl
  exact ⟨v, lemma_D_smooth_factorization hdimA hdimA' hm hsurj_k hsurj_k' hcomm
      PowerSeries.X_ne_zero hXd v,
    theorem_m hdimA hdimA' hm hsurj_k hsurj_k' hcomm v⟩

end IntendedDomainNonVacuity

end Papers.arxiv_1508_05511
