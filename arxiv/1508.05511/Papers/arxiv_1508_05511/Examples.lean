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
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.RingTheory.CohenMacaulay.Basic

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.FinCases
import Papers.arxiv_1508_05511.Defs

/-!
# Worked Examples and Structural Remarks (Section 2) for `arXiv:1508.05511` (`v1`)

* Section 2 (`L281-361`): `omegaField`, `omegaRoot`, `cuspCoordRing`, `cuspLocalRing`,
  `cuspX_mem_cuspMaxIdeal`, `cuspParamHom_injective`, `cuspLocalX_spec`, `ex4ParamRing_nontrivial`,
  `ex4_eval_vanishes`, `ex4_smoothModel_isStandardSmooth`, `ex4_eval_factors_smoothModel`,
  `ex4_minor_extracts_x2`, `ex4'_minor_extracts_x2_sq`,
  `cohenMacaulay_exists_regular_mem_of_not_le_minimalPrimes`,
  `dim_one_cohenMacaulay_exists_regular_mem_maximalIdeal`, `ex7CoordRing`, `ex7LocalRing`, `ex7X`,
  `ex7X_cube_eq`, `ex7Ker`, `ex7Ker_eval_eq_zero`, `ex7_neg_x3_sq_mem_colon`,
  `ex7_x1_sub_x2_zeroDivisor`, `ex7_x1_sub_x2_zeroDivisor_local`, `ex7_x1_mul_x3_sq_regular`,
  `mem_span_singleton_of_mem_sup_pow_two_mul`, `cuspLocalToPowerSeries`, `excUnitSeries_spec`,
  `exc_eval_and_extraction`.

## Formalization notes

None in these examples; Section 4 and Section 5 errata are documented in
`ErrataWitnesses.lean`, `Computations.lean`, `Section5Ex21.lean`, `Section5Ex4'3.lean`,
`Section5Ex15.lean`, and `Section5Ex16.lean`.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial IsLocalRing

/-- Defining ideal `(T² + T + 1)` of `omegaField` in `ℚ[T]`. -/
@[expose] noncomputable def omegaIdeal : Ideal (Polynomial ℚ) :=
  Ideal.span {Polynomial.X ^ 2 + Polynomial.X + 1}

/-- Cyclotomic quadratic field `ℚ[T] / (T² + T + 1)`. -/
@[expose] noncomputable def omegaField : Type :=
  Polynomial ℚ ⧸ omegaIdeal

private lemma omegaPoly_irreducible :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
  have hm : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).Monic := by monicity!
  have hnd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
    compute_degree!
  refine by_contra fun h ↦ ?_
  obtain ⟨c₁, c₂, hmul, hadd⟩ :=
    (Polynomial.Monic.not_irreducible_iff_exists_add_mul_eq_coeff hm hnd).mp h
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one] at hmul hadd
  norm_num at hmul hadd; nlinarith [sq_nonneg (c₁ - c₂)]

/-- Maximality of `(T² + T + 1)` in `ℚ[T]`. -/
theorem omegaIdeal_isMaximal : omegaIdeal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible omegaPoly_irreducible

/-- Field structure on `omegaField`. -/
noncomputable instance instFieldOmegaField : Field omegaField :=
  let _ : omegaIdeal.IsMaximal := omegaIdeal_isMaximal
  Ideal.Quotient.field omegaIdeal

/-- Canonical `ℚ`-algebra structure on `omegaField`. -/
noncomputable instance instAlgebraRatOmegaField : Algebra ℚ omegaField :=
  inferInstanceAs (Algebra ℚ (Polynomial ℚ ⧸ omegaIdeal))

/-- Characteristic zero instance for `omegaField`. -/
instance instCharZeroOmegaField : CharZero omegaField :=
  (RingHom.charZero_iff (algebraMap ℚ omegaField).injective).mp inferInstance

private noncomputable def omegaMkₐ : Polynomial ℚ →ₐ[ℚ] omegaField :=
  Ideal.Quotient.mkₐ ℚ omegaIdeal

private lemma omegaMkₐ_eq_zero_iff {p : Polynomial ℚ} : omegaMkₐ p = 0 ↔ p ∈ omegaIdeal :=
  Ideal.Quotient.eq_zero_iff_mem

private lemma omegaMkₐ_C (r : ℚ) : omegaMkₐ (Polynomial.C r) = algebraMap ℚ omegaField r := rfl

/-- Primitive cube root of unity in `omegaField` satisfying `ω² + ω + 1 = 0`. -/
@[expose] noncomputable def omegaRoot : omegaField :=
  Ideal.Quotient.mk omegaIdeal Polynomial.X

private lemma omegaMkₐ_X : omegaMkₐ Polynomial.X = omegaRoot := rfl

/-- `omegaRoot` satisfies `ω² + ω + 1 = 0`. -/
theorem omegaRoot_sq : omegaRoot ^ 2 + omegaRoot + 1 = 0 := by
  have h : omegaMkₐ (Polynomial.X ^ 2 + Polynomial.X + 1) = 0 :=
    omegaMkₐ_eq_zero_iff.mpr (Ideal.subset_span rfl)
  rwa [map_add, map_add, map_pow, map_one, omegaMkₐ_X] at h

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

private lemma mk_sq_eq_of_neg_add_mem {R : Type*} [CommRing R] {I : Ideal R} {a b c : R}
    (h : -a + b * c ∈ I) : Ideal.Quotient.mk I (a ^ 2) = Ideal.Quotient.mk I (b ^ 2 * c ^ 2) := by
  have h0 : Ideal.Quotient.mk I (-a + b * c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hq : Ideal.Quotient.mk I a = Ideal.Quotient.mk I (b * c) := by
    rw [map_add, map_neg, map_mul, neg_add_eq_zero] at h0; exact h0
  calc Ideal.Quotient.mk I (a ^ 2) = Ideal.Quotient.mk I a ^ 2 := map_pow _ a 2
    _ = Ideal.Quotient.mk I (b * c) ^ 2 := congrArg (· ^ 2) hq
    _ = Ideal.Quotient.mk I (b ^ 2 * c ^ 2) := by rw [← map_pow, mul_pow]

section CuspAndEx4

/-- Defining ideal `(x₁³ - x₂²)` of the plane cusp in `ℚ[x₁, x₂]`. -/
@[expose] noncomputable def cuspRelIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 3 - X 1 ^ 2}

/-- Definitional equality for `cuspRelIdeal`. -/
theorem cuspRelIdeal_def : cuspRelIdeal = Ideal.span {X 0 ^ 3 - X 1 ^ 2} := rfl

/-- Coordinate ring `ℚ[x₁, x₂] / (x₁³ - x₂²)` of the plane cusp. -/
@[expose] noncomputable def cuspCoordRing : Type := MvPolynomial (Fin 2) ℚ ⧸ cuspRelIdeal

/-- Commutative ring structure on `cuspCoordRing`. -/
noncomputable instance instCommRingCuspCoordRing : CommRing cuspCoordRing :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 2) ℚ ⧸ cuspRelIdeal))

/-- `ℚ`-algebra structure on `cuspCoordRing`. -/
noncomputable instance instAlgebraRatCuspCoordRing : Algebra ℚ cuspCoordRing :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 2) ℚ ⧸ cuspRelIdeal))

private noncomputable def cuspMk : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] cuspCoordRing :=
  Ideal.Quotient.mkₐ ℚ cuspRelIdeal

private lemma cuspMk_surjective : Function.Surjective cuspMk :=
  Ideal.Quotient.mk_surjective

private lemma cuspMk_eq_zero_iff {p : MvPolynomial (Fin 2) ℚ} : cuspMk p = 0 ↔ p ∈ cuspRelIdeal :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Evaluation at `(0, 0)` on `cuspCoordRing`. -/
@[expose] noncomputable def cuspEvalZeroHom : cuspCoordRing →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ cuspRelIdeal (aeval (0 : Fin 2 → ℚ)) fun p hp ↦ by
    rw [cuspRelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; simp

private lemma cuspEvalZeroHom_mk (p : MvPolynomial (Fin 2) ℚ) :
    cuspEvalZeroHom (cuspMk p) = aeval (0 : Fin 2 → ℚ) p := rfl

/-- Maximal ideal `(x₁, x₂)` of `cuspCoordRing`. -/
@[expose] noncomputable def cuspMaxIdeal : Ideal cuspCoordRing :=
  RingHom.ker cuspEvalZeroHom.toRingHom

/-- `cuspMaxIdeal` is a maximal ideal of `cuspCoordRing`. -/
instance cuspMaxIdeal_isMaximal : cuspMaxIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨cuspMk (C c), by
      change cuspEvalZeroHom (cuspMk (C c)) = c
      rw [cuspEvalZeroHom_mk]; simp⟩

/-- Coordinate generator `x₁` in `cuspCoordRing`. -/
@[expose] noncomputable def cuspX1 : cuspCoordRing := Ideal.Quotient.mk cuspRelIdeal (X 0)

/-- Coordinate generator `x₂` in `cuspCoordRing`. -/
@[expose] noncomputable def cuspX2 : cuspCoordRing := Ideal.Quotient.mk cuspRelIdeal (X 1)

/-- Both coordinate generators `x₁, x₂` lie in `cuspMaxIdeal`. -/
theorem cuspX_mem_cuspMaxIdeal : cuspX1 ∈ cuspMaxIdeal ∧ cuspX2 ∈ cuspMaxIdeal := by
  change cuspEvalZeroHom (cuspMk (X 0)) = 0 ∧ cuspEvalZeroHom (cuspMk (X 1)) = 0
  simp [cuspEvalZeroHom_mk]

/-- Localized cusp ring `A = (ℚ[x₁, x₂]/(x₁³ - x₂²))_{(x₁, x₂)}`. -/
@[expose] noncomputable def cuspLocalRing : Type := Localization.AtPrime cuspMaxIdeal

/-- Commutative ring structure on `cuspLocalRing`. -/
noncomputable instance instCommRingCuspLocalRing : CommRing cuspLocalRing :=
  inferInstanceAs (CommRing (Localization.AtPrime cuspMaxIdeal))

/-- Canonical `cuspCoordRing`-algebra structure on `cuspLocalRing`. -/
noncomputable instance instAlgebraCuspCoordLocal :
    Algebra cuspCoordRing cuspLocalRing :=
  inferInstanceAs (Algebra cuspCoordRing (Localization.AtPrime cuspMaxIdeal))

/-- Canonical `ℚ`-algebra structure on `cuspLocalRing`. -/
noncomputable instance instAlgebraRatCuspLocal : Algebra ℚ cuspLocalRing :=
  inferInstanceAs (Algebra ℚ (Localization.AtPrime cuspMaxIdeal))

/-- Scalar tower `ℚ → cuspCoordRing → cuspLocalRing`. -/
instance instIsScalarTowerRatCuspLocal : IsScalarTower ℚ cuspCoordRing cuspLocalRing :=
  inferInstanceAs (IsScalarTower ℚ cuspCoordRing (Localization.AtPrime cuspMaxIdeal))

/-- Localization-at-prime instance for `cuspLocalRing`. -/
instance instIsLocalizationCuspLocal : IsLocalization.AtPrime cuspLocalRing cuspMaxIdeal :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime cuspMaxIdeal) cuspMaxIdeal)

/-- Local ring instance on `cuspLocalRing`. -/
instance instIsLocalRingCuspLocal : IsLocalRing cuspLocalRing :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime cuspMaxIdeal))

/-- Image of `x₁` in `cuspLocalRing`. -/
@[expose] noncomputable def cuspLocalX1 : cuspLocalRing :=
  algebraMap cuspCoordRing cuspLocalRing cuspX1

/-- Definitional equality for `cuspLocalX1`. -/
theorem cuspLocalX1_def : cuspLocalX1 = algebraMap cuspCoordRing cuspLocalRing cuspX1 := rfl

/-- Image of `x₂` in `cuspLocalRing`. -/
@[expose] noncomputable def cuspLocalX2 : cuspLocalRing :=
  algebraMap cuspCoordRing cuspLocalRing cuspX2

/-- Parametrization `cuspCoordRing →ₐ[ℚ] Polynomial ℚ` sending `(x₁, x₂) ↦ (T², T³)`. -/
@[expose] noncomputable def cuspParamHom : cuspCoordRing →ₐ[ℚ] Polynomial ℚ :=
  Ideal.Quotient.liftₐ cuspRelIdeal (aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]) fun p hp ↦ by
    rw [cuspRelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    simp only [map_mul, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma cuspParamHom_mk (p : MvPolynomial (Fin 2) ℚ) :
    cuspParamHom (cuspMk p) = aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] p := rfl

private lemma cusp_normal_form (q : MvPolynomial (Fin 2) ℚ) :
    ∃ P₀ P₁ : Polynomial ℚ,
      q - (Polynomial.aeval (X 0) P₀ + X 1 * Polynomial.aeval (X 0) P₁) ∈ cuspRelIdeal := by
  let E (a b : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (X 0) a + X 1 * Polynomial.aeval (X 0) b
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 0, by simp⟩
  | add r s hr hs =>
    obtain ⟨P₀, P₁, hr⟩ := hr; obtain ⟨Q₀, Q₁, hs⟩ := hs
    refine ⟨P₀ + Q₀, P₁ + Q₁, ?_⟩
    rw [show (r + s) - E (P₀ + Q₀) (P₁ + Q₁) = (r - E P₀ P₁) + (s - E Q₀ Q₁) by
      dsimp only [E]; simp only [map_add]; ring]
    exact cuspRelIdeal.add_mem hr hs
  | mul_X r k hr =>
    obtain ⟨P₀, P₁, hr⟩ := hr; fin_cases k
    · refine ⟨Polynomial.X * P₀, Polynomial.X * P₁, ?_⟩
      change r * X 0 - E (Polynomial.X * P₀) (Polynomial.X * P₁) ∈ cuspRelIdeal
      rw [show r * X 0 - E (Polynomial.X * P₀) (Polynomial.X * P₁) = X 0 * (r - E P₀ P₁) by
        dsimp only [E]; simp only [map_mul, Polynomial.aeval_X]; ring]
      exact cuspRelIdeal.mul_mem_left _ hr
    · refine ⟨Polynomial.X ^ 3 * P₁, P₀, ?_⟩
      change r * X 1 - E (Polynomial.X ^ 3 * P₁) P₀ ∈ cuspRelIdeal
      rw [show r * X 1 - E (Polynomial.X ^ 3 * P₁) P₀ = X 1 * (r - E P₀ P₁) -
          (X 0 ^ 3 - X 1 ^ 2) * Polynomial.aeval (X 0) P₁ by
        dsimp only [E]; simp only [map_mul, map_pow, Polynomial.aeval_X]; ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hr)
        (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

/-- The cusp parametrization `cuspParamHom : cuspCoordRing →ₐ[ℚ] Polynomial ℚ` is injective. -/
theorem cuspParamHom_injective : Function.Injective cuspParamHom := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro y hy
  obtain ⟨q, rfl⟩ := cuspMk_surjective y; obtain ⟨P₀, P₁, hmem⟩ := cusp_normal_form q
  have hcomp (Q : Polynomial ℚ) : aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) Q) =
      Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) Q := by
    induction Q using Polynomial.induction_on' with
    | add _ _ ha hb => simp [map_add, ha, hb]
    | monomial _ _ => simp [Polynomial.aeval_monomial, Polynomial.algebraMap_eq]
  have hev : Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) P₀ +
      Polynomial.X ^ 3 * Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) P₁ = 0 := by
    have h0 := congrArg cuspParamHom (cuspMk_eq_zero_iff.mpr hmem)
    rwa [map_sub, map_sub, map_zero, hy, zero_sub, neg_eq_zero, cuspParamHom_mk, map_add, map_mul,
      aeval_X, Matrix.cons_val_one, hcomp, hcomp] at h0
  have hcoeff (P : Polynomial ℚ) (n : ℕ) :
      (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) P).coeff n =
        if Even n then P.coeff (n / 2) else 0 := by
    simpa [Polynomial.aeval_def, Polynomial.algebraMap_eq] using evalSq_coeff (RingHom.id ℚ) 1 P n
  have hP₀ : P₀ = 0 := by
    ext k
    have hk := congrArg (fun f : Polynomial ℚ ↦ f.coeff (2 * k)) hev
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', hcoeff] at hk
    simp only [show Even (2 * k) from ⟨k, by omega⟩, ↓reduceIte, show 2 * k / 2 = k by omega] at hk
    by_cases h3 : 3 ≤ 2 * k
    · simp only [h3, ↓reduceIte, hcoeff,
        show ¬ Even (2 * k - 3) from by rintro ⟨t, ht⟩; omega] at hk; simpa using hk
    · simpa [h3] using hk
  have hP₁ : P₁ = 0 := by
    ext k
    have hk := congrArg (fun f : Polynomial ℚ ↦ f.coeff (2 * k + 3)) hev
    rw [hP₀, map_zero, zero_add, Polynomial.coeff_X_pow_mul'] at hk
    simpa [hcoeff, show Even (2 * k) from ⟨k, by omega⟩, show 2 * k / 2 = k by omega] using hk
  rw [hP₀, hP₁, map_zero, mul_zero, add_zero, sub_zero] at hmem
  exact cuspMk_eq_zero_iff.mpr hmem

/-- Integral domain instance on `cuspCoordRing`. -/
instance isDomain_cuspCoordRing : IsDomain cuspCoordRing :=
  cuspParamHom_injective.isDomain cuspParamHom.toRingHom

/-- Integral domain instance on `cuspLocalRing`. -/
instance isDomain_cuspLocalRing : IsDomain cuspLocalRing :=
  IsLocalization.isDomain_localization cuspMaxIdeal.primeCompl_le_nonZeroDivisors

/-- `x₁` and `x₂` are nonzero in `cuspLocalRing`, and `x₂ ∈ maximalIdeal cuspLocalRing`. -/
theorem cuspLocalX_spec :
    cuspLocalX1 ≠ 0 ∧ cuspLocalX2 ≠ 0 ∧ cuspLocalX2 ∈ maximalIdeal cuspLocalRing := by
  have hinj := IsLocalization.injective cuspLocalRing cuspMaxIdeal.primeCompl_le_nonZeroDivisors
  refine ⟨fun h0 ↦ pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ)) ?_,
      fun h0 ↦ pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℚ)) ?_, ?_⟩
  · have h := congrArg cuspParamHom
      (hinj (a₁ := cuspX1) (a₂ := 0) (by simpa [cuspLocalX1] using h0))
    change cuspParamHom (cuspMk (X 0)) = cuspParamHom 0 at h
    rw [cuspParamHom_mk, map_zero] at h; simp at h
  · have h := congrArg cuspParamHom
      (hinj (a₁ := cuspX2) (a₂ := 0) (by simpa [cuspLocalX2] using h0))
    change cuspParamHom (cuspMk (X 1)) = cuspParamHom 0 at h
    rw [cuspParamHom_mk, map_zero] at h; simp at h
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal cuspMaxIdeal cuspLocalRing]
    exact Ideal.mem_map_of_mem _ cuspX_mem_cuspMaxIdeal.2

/-- Defining ideal `(a₃² + a₃ + 1, 2a₁a₃a + a₁a - 1)` for the `ex 4` parameter ring. -/
@[expose] noncomputable def ex4ParamIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 1 ^ 2 + X 1 + 1, 2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1}

/-- Concrete parameter ring `ℚ[a₁, a₃, a] / (a₃² + a₃ + 1, 2a₁a₃a + a₁a - 1)` for `ex 4`. -/
@[expose] noncomputable def ex4ParamRing : Type :=
  MvPolynomial (Fin 3) ℚ ⧸ ex4ParamIdeal

/-- Commutative ring structure on `ex4ParamRing`. -/
noncomputable instance instCommRingEx4ParamRing : CommRing ex4ParamRing :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) ℚ ⧸ ex4ParamIdeal))

/-- `ℚ`-algebra structure on `ex4ParamRing`. -/
noncomputable instance instAlgebraRatEx4ParamRing : Algebra ℚ ex4ParamRing :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 3) ℚ ⧸ ex4ParamIdeal))

/-- The parameter ring `ex4ParamRing` is nontrivial. -/
theorem ex4ParamRing_nontrivial : Nontrivial ex4ParamRing := by
  let a0 : omegaField := -(2 * omegaRoot + 1) * algebraMap ℚ omegaField (1 / 3)
  let g : ex4ParamRing →ₐ[ℚ] omegaField :=
    Ideal.Quotient.liftₐ ex4ParamIdeal (aeval ![1, omegaRoot, a0]) <| by
      change ex4ParamIdeal ≤ RingHom.ker (aeval ![1, omegaRoot, a0]).toRingHom
      rw [ex4ParamIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩ <;> rw [SetLike.mem_coe, RingHom.mem_ker]
      · change aeval ![1, omegaRoot, a0] (X 1 ^ 2 + X 1 + 1) = 0
        simpa using omegaRoot_sq
      · have h3 : algebraMap ℚ omegaField (1 / 3) * 3 = 1 := by
          rw [← map_ofNat (algebraMap ℚ omegaField) 3, ← map_mul]; norm_num
        change aeval ![1, omegaRoot, a0] (2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1) = 0
        rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul, map_one, map_ofNat,
          aeval_X, aeval_X, aeval_X,
          show (![1, omegaRoot, a0] : Fin 3 → omegaField) 0 = 1 from rfl,
          show (![1, omegaRoot, a0] : Fin 3 → omegaField) 1 = omegaRoot from rfl,
          show (![1, omegaRoot, a0] : Fin 3 → omegaField) 2 = a0 from rfl]
        dsimp only [a0]
        linear_combination -(4 * algebraMap ℚ omegaField (1 / 3)) * omegaRoot_sq + h3
  exact ⟨⟨1, 0, fun h ↦
    (one_ne_zero : (1 : omegaField) ≠ 0) (by simpa [map_one, map_zero] using congrArg g h)⟩⟩

/-- Evaluation map `A[Y₁, Y₂, Y₃] →ₐ[A] A'` sending `(Y₁, Y₂, Y₃) ↦ (a₁x₂, a₁a₃x₂, y₃)`. -/
noncomputable def ex4Eval {A' : Type*} [CommRing A'] [Algebra cuspLocalRing A']
    (a₁ a₃ y₃ : A') : MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] A' :=
  aeval ![a₁ * algebraMap cuspLocalRing A' cuspLocalX2,
    a₁ * a₃ * algebraMap cuspLocalRing A' cuspLocalX2, y₃]

/-- Coordinate evaluation of `ex4Eval` on `X 0, X 1, X 2`. -/
theorem ex4Eval_X {A' : Type*} [CommRing A'] [Algebra cuspLocalRing A']
    (a₁ a₃ y₃ : A') (i : Fin 3) :
    ex4Eval a₁ a₃ y₃ (X i) =
      ![a₁ * algebraMap cuspLocalRing A' cuspLocalX2,
        a₁ * a₃ * algebraMap cuspLocalRing A' cuspLocalX2, y₃] i := by
  simp [ex4Eval]

/-- `ex4Eval` kills `Y₁³ - Y₂³` and `Y₁² + Y₁Y₂ + Y₂²` when `a₃² + a₃ + 1 = 0` (`main.tex:299`). -/
theorem ex4_eval_vanishes {A' : Type*} [CommRing A'] [Algebra cuspLocalRing A']
    {a₁ a₃ : A'} (ha₃ : a₃ ^ 2 + a₃ + 1 = 0) (y₃ : A') :
    ex4Eval a₁ a₃ y₃ (X 0 ^ 3 - X 1 ^ 3) = 0 ∧
      ex4Eval a₁ a₃ y₃ (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) = 0 := by
  simp only [ex4Eval, map_sub, map_add, map_mul, map_pow, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linear_combination (a₁ * algebraMap cuspLocalRing A' cuspLocalX2) ^ 3 * (1 - a₃) * ha₃,
    by linear_combination (a₁ * algebraMap cuspLocalRing A' cuspLocalX2) ^ 2 * ha₃⟩

/-- Smooth intermediate ideal `(T² + T + 1, Z(2T + 1) - 1)` for `ex 4` (`main.tex:293`). -/
noncomputable def ex4SmoothModelIdeal (A : Type*) [CommRing A] : Ideal (MvPolynomial (Fin 4) A) :=
  Ideal.span {X 0 ^ 2 + X 0 + 1, X 3 * (2 * X 0 + 1) - 1}

/-- The intermediate algebra `B''_{2T+1} ≃ₐ[A] A[T, Y₁, Y₃, Z] / (T² + T + 1, Z(2T + 1) - 1)` is
`Algebra.IsStandardSmooth A` via `isStandardSmooth_of_single_minor` (`main.tex:293`). -/
theorem ex4_smoothModel_isStandardSmooth (A : Type*) [CommRing A] :
    let I₀ : Ideal (MvPolynomial (Fin 3) A) := Ideal.span {X 0 ^ 2 + X 0 + 1}
    Algebra.IsStandardSmooth A (Localization.Away (Ideal.Quotient.mk I₀ (2 * X 0 + 1))) := by
  intro I₀
  let B₀ := MvPolynomial (Fin 3) A ⧸ I₀; let I₁ := ex4SmoothModelIdeal A
  let B₁ := MvPolynomial (Fin 4) A ⧸ I₁
  let f : Fin 2 → I₁ := ![⟨X 0 ^ 2 + X 0 + 1, Ideal.subset_span (Or.inl rfl)⟩,
    ⟨X 3 * (2 * X 0 + 1) - 1, Ideal.subset_span (Or.inr rfl)⟩]
  let σ : Fin 2 ↪ Fin 4 := ⟨![0, 3], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hσ0 : σ 0 = 0 := rfl; have hσ1 : σ 1 = 3 := rfl
  have hN : (1 : MvPolynomial (Fin 4) A) ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I₁ := by
    rw [Submodule.mem_colon]; intro p hp; rw [one_smul]
    have hsp : Ideal.span (Set.range fun i ↦ (f i).1) = I₁ := le_antisymm
      (Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ (f i).2)
      (Ideal.span_le.mpr <| Set.insert_subset_iff.mpr
        ⟨Ideal.subset_span ⟨0, rfl⟩, Set.singleton_subset_iff.mpr <| Ideal.subset_span ⟨1, rfl⟩⟩)
    rw [hsp]; exact hp
  have hrel1 : Ideal.Quotient.mk I₁ (X 3 * (2 * X 0 + 1)) = 1 :=
    sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.subset_span (Or.inr rfl))
  have hu : IsUnit (Ideal.Quotient.mk I₁
      (Matrix.det (Matrix.of fun i j : Fin 2 ↦ pderiv (σ j) (f i).1) * 1)) := by
    have hpd2 (k : Fin 4) : pderiv k (2 : MvPolynomial (Fin 4) A) = 0 := by
      rw [← map_ofNat C 2, pderiv_C]
    have hdet : Matrix.det (Matrix.of fun i j : Fin 2 ↦ pderiv (σ j) (f i).1) =
        (2 * X 0 + 1) ^ 2 := by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, hσ0, hσ1, f]
      simp [pderiv_X, nsmul_eq_mul, hpd2]; ring
    rw [hdet, mul_one, map_pow]
    exact IsUnit.pow 2 (IsUnit.of_mul_eq_one _ (by rw [← map_mul, mul_comm]; exact hrel1))
  have _ : Algebra.IsStandardSmooth A B₁ := isStandardSmooth_of_single_minor f σ hN hu
  let t : B₀ := Ideal.Quotient.mk I₀ (2 * X 0 + 1)
  let ψ : MvPolynomial (Fin 4) A →ₐ[A] Localization.Away t :=
    aeval ![algebraMap B₀ (Localization.Away t) (Ideal.Quotient.mk I₀ (X 0)),
      algebraMap B₀ (Localization.Away t) (Ideal.Quotient.mk I₀ (X 1)),
      algebraMap B₀ (Localization.Away t) (Ideal.Quotient.mk I₀ (X 2)),
      IsLocalization.Away.invSelf t]
  have hψ_ren (p : MvPolynomial (Fin 3) A) :
      ψ (rename Fin.castSucc p) = algebraMap B₀ (Localization.Away t) (Ideal.Quotient.mk I₀ p) := by
    induction p using MvPolynomial.induction_on with
    | C _ => rw [rename_C, aeval_C, IsScalarTower.algebraMap_apply A B₀ (Localization.Away t)]; rfl
    | add _ _ ha hb => simp [map_add, ha, hb]
    | mul_X _ k ha => fin_cases k <;> simp [ψ, ha]
  have hψ_ker : I₁ ≤ RingHom.ker ψ.toRingHom := by
    change Ideal.span {X 0 ^ 2 + X 0 + 1, X 3 * (2 * X 0 + 1) - 1} ≤ _
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩ <;> rw [SetLike.mem_coe, RingHom.mem_ker]
    · change ψ (X 0 ^ 2 + X 0 + 1) = 0
      have hx0 : ψ (X 0) = algebraMap B₀ _ (Ideal.Quotient.mk I₀ (X 0)) := by simp [ψ]
      rw [map_add, map_add, map_pow, map_one, hx0,
        ← map_one (algebraMap B₀ (Localization.Away t)), ← map_pow, ← map_add, ← map_add,
        ← map_one (Ideal.Quotient.mk I₀), ← map_pow, ← map_add, ← map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    · change ψ (X 3 * (2 * X 0 + 1) - 1) = 0
      have h2x0 : ψ (2 * X 0 + 1) = algebraMap B₀ (Localization.Away t) t := by
        have hx0 : ψ (X 0) = algebraMap B₀ _ (Ideal.Quotient.mk I₀ (X 0)) := by simp [ψ]
        rw [map_add, map_mul, map_ofNat, map_one, hx0]
        simp [t, map_add, map_mul, map_ofNat, map_one]
      rw [map_sub, map_one, map_mul, show ψ (X 3) = IsLocalization.Away.invSelf t by simp [ψ],
        h2x0, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  let Φ : B₁ →ₐ[A] Localization.Away t := Ideal.Quotient.liftₐ I₁ ψ hψ_ker
  let ρ₀ : B₀ →ₐ[A] B₁ := Ideal.Quotient.liftₐ I₀
    ((Ideal.Quotient.mkₐ A I₁).comp (rename Fin.castSucc)) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
      change Ideal.Quotient.mk I₁ (rename Fin.castSucc ((X 0 ^ 2 + X 0 + 1) * q)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, map_mul,
        show rename (Fin.castSucc : Fin 3 → Fin 4) (X 0 ^ 2 + X 0 + 1) = X 0 ^ 2 + X 0 + 1 by simp]
      exact I₁.mul_mem_right _ (Ideal.subset_span (Or.inl rfl))
  have hρ₀t : ρ₀ t = Ideal.Quotient.mk I₁ (2 * X 0 + 1) := by
    change Ideal.Quotient.mk I₁ (rename Fin.castSucc (2 * X 0 + 1)) = _; simp [map_ofNat]
  have hρ₀_unit : IsUnit (ρ₀ t) := IsUnit.of_mul_eq_one (Ideal.Quotient.mk I₁ (X 3))
    (by rw [hρ₀t, ← map_mul, mul_comm]; exact hrel1)
  let Ψ : Localization.Away t →ₐ[A] B₁ := IsLocalization.Away.liftAlgHom t hρ₀_unit
  have hΦ (q : MvPolynomial (Fin 4) A) : Φ (Ideal.Quotient.mk I₁ q) = ψ q := rfl
  have hΨ (b₀ : B₀) : Ψ (algebraMap B₀ (Localization.Away t) b₀) = ρ₀ b₀ := by
    dsimp only [Ψ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
  have hρ₀_ren (p : MvPolynomial (Fin 3) A) :
      ρ₀ (Ideal.Quotient.mk I₀ p) = Ideal.Quotient.mk I₁ (rename Fin.castSucc p) := rfl
  refine Algebra.IsStandardSmooth.of_algEquiv (AlgEquiv.ofAlgHom Φ Ψ
    (AlgHom.ext fun x ↦ RingHom.congr_fun (IsLocalization.ringHom_ext (.powers t) <|
      RingHom.ext fun b ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        change Φ (Ψ (algebraMap B₀ (Localization.Away t) (Ideal.Quotient.mk I₀ p))) = _
        rw [hΨ]
        exact hψ_ren p) x)
    (AlgHom.ext fun x ↦ by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine AlgHom.congr_fun (show (Ψ.comp Φ).comp (Ideal.Quotient.mkₐ A I₁) =
        Ideal.Quotient.mkₐ A I₁ from algHom_ext fun k ↦ ?_) q
      have h012 (i : Fin 3) : Ψ (Φ (Ideal.Quotient.mk I₁ (X i.castSucc))) =
          Ideal.Quotient.mk I₁ (X i.castSucc) := by
        have hΦi : Φ (Ideal.Quotient.mk I₁ (X i.castSucc)) =
            algebraMap B₀ (Localization.Away t) (Ideal.Quotient.mk I₀ (X i)) := by
          rw [hΦ]; fin_cases i <;> simp [ψ]
        rw [hΦi, hΨ, hρ₀_ren, rename_X]
      fin_cases k
      exacts [h012 0, h012 1, h012 2, hρ₀_unit.mul_left_cancel (by
        change ρ₀ t * Ψ (Φ (Ideal.Quotient.mk I₁ (X 3))) = ρ₀ t * Ideal.Quotient.mk I₁ (X 3)
        rw [hΦ, show ψ (X 3) = IsLocalization.Away.invSelf t by simp [ψ]]
        nth_rw 1 [← hΨ t]
        rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, hρ₀t, ← map_mul, mul_comm,
          hrel1])]))

/-- The evaluation `ex4Eval` factors through `B''_{2T+1}` (`main.tex:293`). -/
theorem ex4_eval_factors_smoothModel {A' : Type*} [CommRing A'] [Algebra cuspLocalRing A']
    {a₁ a₃ : A'} (ha₃ : a₃ ^ 2 + a₃ + 1 = 0) (hu : IsUnit (2 * a₁ * a₃ + a₁)) (y₃ : A') :
    let I₀ : Ideal (MvPolynomial (Fin 3) cuspLocalRing) := Ideal.span {X 0 ^ 2 + X 0 + 1}
    let t : MvPolynomial (Fin 3) cuspLocalRing ⧸ I₀ := Ideal.Quotient.mk I₀ (2 * X 0 + 1)
    ∃ (α : MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] Localization.Away t)
      (β : Localization.Away t →ₐ[cuspLocalRing] A'),
      α (X 0 ^ 3 - X 1 ^ 3) = 0 ∧ β.comp α = ex4Eval a₁ a₃ y₃ := by
  intro I₀ t
  have h2a3 : IsUnit (2 * a₃ + 1) :=
    (IsUnit.mul_iff.mp ((show a₁ * (2 * a₃ + 1) = 2 * a₁ * a₃ + a₁ by ring) ▸ hu)).2
  let ι : (MvPolynomial (Fin 3) cuspLocalRing ⧸ I₀) →ₐ[cuspLocalRing] Localization.Away t :=
    IsScalarTower.toAlgHom cuspLocalRing (MvPolynomial (Fin 3) cuspLocalRing ⧸ I₀)
      (Localization.Away t)
  let j : MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] Localization.Away t :=
    aeval ![ι (Ideal.Quotient.mk I₀ (X 1)), ι (Ideal.Quotient.mk I₀ (X 0 * X 1)),
      ι (Ideal.Quotient.mk I₀ (X 2))]
  let π₀ : MvPolynomial (Fin 3) cuspLocalRing ⧸ I₀ →ₐ[cuspLocalRing] A' :=
    Ideal.Quotient.liftₐ I₀ (aeval ![a₃, a₁ * algebraMap _ A' cuspLocalX2, y₃]) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; simp [ha₃]
  have hπ₀t : IsUnit (π₀ t) := by
    change IsUnit (aeval ![a₃, a₁ * algebraMap _ A' cuspLocalX2, y₃] (2 * X 0 + 1))
    simpa [map_ofNat] using h2a3
  let β : Localization.Away t →ₐ[cuspLocalRing] A' := IsLocalization.Away.liftAlgHom t hπ₀t
  refine ⟨j, β, ?_, algHom_ext fun i ↦ ?_⟩
  · have hcube : Ideal.Quotient.mk I₀ (X 1 ^ 3 - (X 0 * X 1) ^ 3) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨X 1 ^ 3 * (1 - X 0), by ring⟩
    calc j (X 0 ^ 3 - X 1 ^ 3)
        = ι (Ideal.Quotient.mk I₀ (X 1)) ^ 3 - ι (Ideal.Quotient.mk I₀ (X 0 * X 1)) ^ 3 := by
          simp [j]
      _ = ι (Ideal.Quotient.mk I₀ (X 1 ^ 3 - (X 0 * X 1) ^ 3)) := by
          simp only [← map_pow, ← map_sub]
      _ = 0 := by rw [hcube, map_zero]
  · have hβ (p : MvPolynomial (Fin 3) cuspLocalRing) :
        β (ι (Ideal.Quotient.mk I₀ p)) = π₀ (Ideal.Quotient.mk I₀ p) := by
      change (IsLocalization.Away.liftAlgHom t hπ₀t)
        (algebraMap _ (Localization.Away t) (Ideal.Quotient.mk I₀ p)) = _
      rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
    have hπ₀ (p : MvPolynomial (Fin 3) cuspLocalRing) :
        π₀ (Ideal.Quotient.mk I₀ p) = aeval ![a₃, a₁ * algebraMap _ A' cuspLocalX2, y₃] p := rfl
    fin_cases i
    · simp [j, hβ, hπ₀, ex4Eval]
    · simp [j, hβ, hπ₀, ex4Eval]; ring
    · simp [j, hβ, hπ₀, ex4Eval]

/-- In `ex 4` (`f = Y₁² + Y₁Y₂ + Y₂²`), `P' = Y₁ + 2Y₂` satisfies `v(P')*(2a₁a₃+a₁)⁻¹ = x₂`
and `x₂² ≡ P'² Y₄²` in `B₁ = B[Y₄]/(-x₂ + P'Y₄)` (`main.tex:302-304`). -/
theorem ex4_minor_extracts_x2 {A' : Type*} [CommRing A'] [Algebra cuspLocalRing A']
    {a₁ a₃ : A'} (hu : IsUnit (2 * a₁ * a₃ + a₁)) (y₃ : A') :
    let f : MvPolynomial (Fin 3) cuspLocalRing := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2
    let P' := pderiv (1 : Fin 3) f
    let I₁ : Ideal (MvPolynomial (Fin 4) cuspLocalRing) :=
      Ideal.span {rename Fin.castSucc f, -C cuspLocalX2 + rename Fin.castSucc P' * X 3}
    P' = X 0 + 2 * X 1 ∧
      ex4Eval a₁ a₃ y₃ P' * (↑(hu.unit⁻¹) : A') = algebraMap cuspLocalRing A' cuspLocalX2 ∧
      Ideal.Quotient.mk I₁ (C (cuspLocalX2 ^ 2)) =
        Ideal.Quotient.mk I₁ (rename Fin.castSucc P' ^ 2 * X 3 ^ 2) := by
  intro f P' I₁
  have hP' : P' = X 0 + 2 * X 1 := by simp [P', f, pderiv_X]
  refine ⟨hP', ?_, ?_⟩
  · have hev : ex4Eval a₁ a₃ y₃ (X 0 + 2 * X 1) =
        (2 * a₁ * a₃ + a₁) * algebraMap cuspLocalRing A' cuspLocalX2 := by simp [ex4Eval]; ring
    rw [hP', hev, mul_right_comm, IsUnit.mul_val_inv, one_mul]
  · have hq := mk_sq_eq_of_neg_add_mem (Ideal.subset_span (Or.inr rfl) :
      -C cuspLocalX2 + rename Fin.castSucc P' * X 3 ∈ I₁)
    rw [← map_pow] at hq; exact hq

/-- In `ex 4'` (`f = Y₁³ - Y₂³`, `M = 3Y₂²`), `v(3Y₂²)*(3a₁²a₃²)⁻¹ = x₂²` and
`x₂⁴ ≡ M² Y₄²` in `B₁ = B[Y₄]/(-x₂² + M Y₄)` (`main.tex:309-311`). -/
theorem ex4'_minor_extracts_x2_sq {A' : Type*} [CommRing A'] [Algebra cuspLocalRing A']
    [Algebra ℚ A'] {a₁ a₃ : A'} (ha₃ : a₃ ^ 2 + a₃ + 1 = 0) (hu : IsUnit (2 * a₁ * a₃ + a₁))
    (y₃ : A') :
    let f : MvPolynomial (Fin 3) cuspLocalRing := X 0 ^ 3 - X 1 ^ 3
    let M : MvPolynomial (Fin 3) cuspLocalRing := -pderiv (1 : Fin 3) f
    let I₁ : Ideal (MvPolynomial (Fin 4) cuspLocalRing) :=
      Ideal.span {rename Fin.castSucc f, -C (cuspLocalX2 ^ 2) + rename Fin.castSucc M * X 3}
    ∃ huM : IsUnit (3 * a₁ ^ 2 * a₃ ^ 2 : A'), M = 3 * X 1 ^ 2 ∧
      ex4Eval a₁ a₃ y₃ M * (↑(huM.unit⁻¹) : A') = algebraMap cuspLocalRing A' (cuspLocalX2 ^ 2) ∧
      Ideal.Quotient.mk I₁ (C (cuspLocalX2 ^ 4)) =
        Ideal.Quotient.mk I₁ (rename Fin.castSucc M ^ 2 * X 3 ^ 2) := by
  intro f M I₁
  have hM : M = 3 * X 1 ^ 2 := by simp [M, f, pderiv_X]
  have ha₁ : IsUnit a₁ :=
    (IsUnit.mul_iff.mp ((show a₁ * (2 * a₃ + 1) = 2 * a₁ * a₃ + a₁ by ring) ▸ hu)).1
  have ha₃u : IsUnit a₃ := IsUnit.of_mul_eq_one (-a₃ - 1) (by linear_combination -ha₃)
  have h3 : IsUnit (3 : A') := by
    simpa only [map_ofNat] using (algebraMap ℚ A').isUnit_map (show IsUnit (3 : ℚ) from by norm_num)
  refine ⟨(h3.mul (ha₁.pow 2)).mul (ha₃u.pow 2), hM, ?_, ?_⟩
  · have hev : ex4Eval a₁ a₃ y₃ (3 * X 1 ^ 2) =
        (3 * a₁ ^ 2 * a₃ ^ 2) * algebraMap cuspLocalRing A' (cuspLocalX2 ^ 2) := by
      simp [ex4Eval]; ring
    rw [hM, hev, mul_right_comm, IsUnit.mul_val_inv, one_mul]
  · have hq := mk_sq_eq_of_neg_add_mem (Ideal.subset_span (Or.inr rfl) :
      -C (cuspLocalX2 ^ 2) + rename Fin.castSucc M * X 3 ∈ I₁)
    rw [← map_pow, ← pow_mul] at hq; exact hq

end CuspAndEx4

section CohenMacaulayRegular

/-- For a Cohen–Macaulay Noetherian local ring `A`, any ideal `J` not contained in any minimal
prime of `A` contains a non-zero-divisor (`main.tex:318`). -/
theorem cohenMacaulay_exists_regular_mem_of_not_le_minimalPrimes
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hCM : Module.IsCohenMacaulay A A) {J : Ideal A}
    (hJ : ∀ p ∈ minimalPrimes A, ¬ J ≤ p) : ∃ d ∈ J, d ∈ nonZeroDivisors A := by
  classical
  have hassoc : associatedPrimes A A = minimalPrimes A := by
    rw [hCM.associatedPrimes_eq_minimalPrimes, show Module.annihilator A A = ⊥ from by
      ext a; exact ⟨fun h ↦ by simpa using Module.mem_annihilator.mp h 1,
        fun h ↦ Module.mem_annihilator.mpr fun _ ↦ by simp [Ideal.mem_bot.mp h]⟩]
  by_contra! hall
  have hsub : (J : Set A) ⊆ ⋃ p ∈ associatedPrimes A A, (p : Set A) := by
    rw [biUnion_associatedPrimes_eq_compl_regular A A]; intro r hr hreg
    exact hall r hr (mem_nonZeroDivisors_iff.mpr ⟨fun x hx ↦ hreg (by simpa [smul_eq_mul] using hx),
      fun x hx ↦ hreg (by simpa [smul_eq_mul, mul_comm] using hx)⟩)
  obtain ⟨Ia, _⟩ := associatedPrimes.nonempty A A
  obtain ⟨p, hp, hJp⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite A A) Ia Ia
    (fun _ h _ _ ↦ IsAssociatedPrime.isPrime h)).mp hsub
  exact hJ p (hassoc ▸ hp) hJp

/-- In a 1-dim Cohen–Macaulay Noetherian local ring `A`, `maximalIdeal A` contains a
non-zero-divisor (`main.tex:318`). -/
theorem dim_one_cohenMacaulay_exists_regular_mem_maximalIdeal
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hCM : Module.IsCohenMacaulay A A) (hdim : ringKrullDim A = 1) :
    ∃ d ∈ maximalIdeal A, d ∈ nonZeroDivisors A := by
  refine cohenMacaulay_exists_regular_mem_of_not_le_minimalPrimes hCM fun p hp hle ↦ ?_
  have hpm : p = maximalIdeal A :=
    ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le hp.isPrime.ne_top hle).symm
  have hle0 : ringKrullDim A ≤ 0 := Ring.krullDimLE_iff.mp <|
    Ring.krullDimLE_zero_iff.mpr fun q hq ↦
      (le_antisymm (IsLocalRing.le_maximalIdeal hq.ne_top)
        (hpm ▸ hp.2 ⟨hq, bot_le⟩ (hpm ▸ IsLocalRing.le_maximalIdeal hq.ne_top))) ▸
        IsLocalRing.maximalIdeal.isMaximal A
  rw [hdim] at hle0; exact absurd hle0 (by decide)

end CohenMacaulayRegular

section Ex7

/-- Defining ideal `(x₂³ - x₃², x₁³ - x₃²)` for `ex 7` (`main.tex:321`). -/
@[expose] noncomputable def ex7RelIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 1 ^ 3 - X 2 ^ 2, X 0 ^ 3 - X 2 ^ 2}

/-- Coordinate ring `ℚ[x₁, x₂, x₃] / (x₂³ - x₃², x₁³ - x₃²)` for `ex 7` (`main.tex:321`). -/
@[expose] noncomputable def ex7CoordRing : Type := MvPolynomial (Fin 3) ℚ ⧸ ex7RelIdeal

/-- Commutative ring structure on `ex7CoordRing`. -/
noncomputable instance instCommRingEx7CoordRing : CommRing ex7CoordRing :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) ℚ ⧸ ex7RelIdeal))

/-- `ℚ`-algebra structure on `ex7CoordRing`. -/
noncomputable instance instAlgebraRatEx7CoordRing : Algebra ℚ ex7CoordRing :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 3) ℚ ⧸ ex7RelIdeal))

private noncomputable def ex7Mk : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ex7CoordRing :=
  Ideal.Quotient.mkₐ ℚ ex7RelIdeal

private lemma ex7Mk_surjective : Function.Surjective ex7Mk :=
  Ideal.Quotient.mk_surjective

private lemma ex7Mk_eq_zero_iff {p : MvPolynomial (Fin 3) ℚ} : ex7Mk p = 0 ↔ p ∈ ex7RelIdeal :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Evaluation at `(0, 0, 0)` on `ex7CoordRing`. -/
@[expose] noncomputable def ex7EvalZeroHom : ex7CoordRing →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ ex7RelIdeal (aeval (0 : Fin 3 → ℚ)) fun p hp ↦
    Submodule.span_induction (by rintro q (rfl | rfl) <;> simp) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp_all) (fun r _ _ ha ↦ by simp_all) hp

private lemma ex7EvalZeroHom_mk (p : MvPolynomial (Fin 3) ℚ) :
    ex7EvalZeroHom (ex7Mk p) = aeval (0 : Fin 3 → ℚ) p := rfl

/-- Maximal ideal `(x₁, x₂, x₃)` of `ex7CoordRing`. -/
@[expose] noncomputable def ex7MaxIdeal : Ideal ex7CoordRing :=
  RingHom.ker ex7EvalZeroHom.toRingHom

/-- `ex7MaxIdeal` is a maximal ideal of `ex7CoordRing`. -/
instance ex7MaxIdeal_isMaximal : ex7MaxIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨ex7Mk (C c), by
      change ex7EvalZeroHom (ex7Mk (C c)) = c
      rw [ex7EvalZeroHom_mk]; simp⟩

/-- Localized ring `A = (ℚ[x₁, x₂, x₃]/(x₂³ - x₃², x₁³ - x₃²))_{(x₁, x₂, x₃)}` (`main.tex:321`). -/
@[expose] noncomputable def ex7LocalRing : Type := Localization.AtPrime ex7MaxIdeal

/-- Commutative ring structure on `ex7LocalRing`. -/
noncomputable instance instCommRingEx7LocalRing : CommRing ex7LocalRing :=
  inferInstanceAs (CommRing (Localization.AtPrime ex7MaxIdeal))

/-- Canonical `ex7CoordRing`-algebra structure on `ex7LocalRing`. -/
noncomputable instance instAlgebraEx7CoordLocal :
    Algebra ex7CoordRing ex7LocalRing :=
  inferInstanceAs (Algebra ex7CoordRing (Localization.AtPrime ex7MaxIdeal))

/-- Canonical `ℚ`-algebra structure on `ex7LocalRing`. -/
noncomputable instance instAlgebraRatEx7Local : Algebra ℚ ex7LocalRing :=
  inferInstanceAs (Algebra ℚ (Localization.AtPrime ex7MaxIdeal))

/-- Scalar tower `ℚ → ex7CoordRing → ex7LocalRing`. -/
instance instIsScalarTowerRatEx7Local : IsScalarTower ℚ ex7CoordRing ex7LocalRing :=
  inferInstanceAs (IsScalarTower ℚ ex7CoordRing (Localization.AtPrime ex7MaxIdeal))

/-- Localization-at-prime instance for `ex7LocalRing`. -/
instance instIsLocalizationEx7Local : IsLocalization.AtPrime ex7LocalRing ex7MaxIdeal :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime ex7MaxIdeal) ex7MaxIdeal)

/-- Local ring instance on `ex7LocalRing`. -/
instance instIsLocalRingEx7Local : IsLocalRing ex7LocalRing :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime ex7MaxIdeal))

/-- Coordinate generator `xᵢ` in `ex7CoordRing`. -/
@[expose] noncomputable def ex7X (i : Fin 3) : ex7CoordRing :=
  Ideal.Quotient.mk ex7RelIdeal (X i)

/-- Coordinate relations `x₁³ = x₃²` and `x₂³ = x₃²` in `ex7CoordRing` (`main.tex:321`). -/
theorem ex7X_cube_eq : ex7X 0 ^ 3 = ex7X 2 ^ 2 ∧ ex7X 1 ^ 3 = ex7X 2 ^ 2 := by
  refine ⟨?_, ?_⟩ <;> exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr <|
    Ideal.subset_span (by simp) : ex7X _ ^ 3 - ex7X 2 ^ 2 = 0)

/-- The six kernel polynomials `ker[1..6]` in `ex7CoordRing[Y₁, Y₂, Y₃]` (`main.tex:333-338`). -/
@[expose] noncomputable def ex7Ker : Fin 6 → MvPolynomial (Fin 3) ex7CoordRing
  | 0 => C (ex7X 1) * X 0 - C (ex7X 0) * X 1
  | 1 => X 0 ^ 3 - X 1 ^ 3
  | 2 => C (ex7X 0) * X 0 ^ 2 - C (ex7X 1) * X 1 ^ 2
  | 3 => C (ex7X 0 ^ 2) * X 0 - C (ex7X 1 ^ 2) * X 1
  | 4 => C (ex7X 0 * ex7X 1 ^ 2) * X 1 - C (ex7X 2 ^ 2) * X 0
  | 5 => C (ex7X 0 ^ 2 * ex7X 1) * X 1 ^ 2 - C (ex7X 2 ^ 2) * X 0 ^ 2

/-- All six kernel polynomials `ex7Ker 0..5` vanish under `(Y₁, Y₂, Y₃) ↦ (a₃x₁, a₃x₂, y₃)`. -/
theorem ex7Ker_eval_eq_zero {A' : Type*} [CommRing A'] [Algebra ex7CoordRing A']
    (a₃ y₃ : A') (i : Fin 6) :
    aeval ![a₃ * algebraMap ex7CoordRing A' (ex7X 0),
      a₃ * algebraMap ex7CoordRing A' (ex7X 1), y₃] (ex7Ker i) = 0 := by
  have hx0 :
      algebraMap ex7CoordRing A' (ex7X 0) ^ 3 = algebraMap ex7CoordRing A' (ex7X 2) ^ 2 := by
    rw [← map_pow, ← map_pow, ex7X_cube_eq.1]
  have hx1 :
      algebraMap ex7CoordRing A' (ex7X 1) ^ 3 = algebraMap ex7CoordRing A' (ex7X 2) ^ 2 := by
    rw [← map_pow, ← map_pow, ex7X_cube_eq.2]
  fin_cases i <;> dsimp only [ex7Ker] <;>
    simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · ring
  · linear_combination a₃ ^ 3 * (hx0 - hx1)
  · linear_combination a₃ ^ 2 * (hx0 - hx1)
  · linear_combination a₃ * (hx0 - hx1)
  · linear_combination a₃ * algebraMap ex7CoordRing A' (ex7X 0) * hx1
  · linear_combination a₃ ^ 2 * algebraMap ex7CoordRing A' (ex7X 0) ^ 2 * hx1

/-- `-x₃² ∈ ((x₂Y₁ - x₁Y₂) : (ker[1..6]))` and `M * N = x₁x₃²` (`main.tex:340`). -/
theorem ex7_neg_x3_sq_mem_colon :
    -C (ex7X 2 ^ 2) ∈ (Ideal.span {ex7Ker 0}).colon (Ideal.span (Set.range ex7Ker)) ∧
      pderiv (1 : Fin 3) (ex7Ker 0) * (-C (ex7X 2 ^ 2)) = C (ex7X 0 * ex7X 2 ^ 2) := by
  refine ⟨Submodule.mem_colon.mpr fun p hp ↦ ?_, by simp [ex7Ker, pderiv_X, map_mul]⟩
  refine Submodule.span_induction (fun _ ⟨i, h⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by
      simp only [smul_eq_mul] at ha hb ⊢; rw [mul_add]; exact Ideal.add_mem _ ha hb)
    (fun r _ _ ha ↦ by
      simp only [smul_eq_mul] at ha ⊢; rw [mul_left_comm]; exact Ideal.mul_mem_left _ r ha) hp
  subst h; rw [smul_eq_mul, Ideal.mem_span_singleton]
  have hx0 : (C (ex7X 0) : MvPolynomial (Fin 3) ex7CoordRing) ^ 3 = C (ex7X 2) ^ 2 := by
    rw [← map_pow, ← map_pow, ex7X_cube_eq.1]
  have hx1 : (C (ex7X 1) : MvPolynomial (Fin 3) ex7CoordRing) ^ 3 = C (ex7X 2) ^ 2 := by
    rw [← map_pow, ← map_pow, ex7X_cube_eq.2]
  fin_cases i <;> dsimp only [ex7Ker]
  · exact ⟨-C (ex7X 2 ^ 2), by simp only [map_pow]; ring⟩
  · exact ⟨-(C (ex7X 1 ^ 2) * X 0 ^ 2 + C (ex7X 0 * ex7X 1) * X 0 * X 1 +
        C (ex7X 0 ^ 2) * X 1 ^ 2), by
      simp only [map_mul, map_pow]; linear_combination X 0 ^ 3 * hx1 - X 1 ^ 3 * hx0⟩
  · exact ⟨-(C (ex7X 0 * ex7X 1) * (C (ex7X 1) * X 0 + C (ex7X 0) * X 1)), by
      simp only [map_mul, map_pow]; linear_combination
        X 0 ^ 2 * C (ex7X 0) * hx1 - X 1 ^ 2 * C (ex7X 1) * hx0⟩
  · exact ⟨-C (ex7X 0 ^ 2 * ex7X 1 ^ 2), by
      simp only [map_mul, map_pow]; linear_combination
        X 0 * C (ex7X 0) ^ 2 * hx1 - X 1 * C (ex7X 1) ^ 2 * hx0⟩
  · exact ⟨C (ex7X 1 ^ 2 * ex7X 2 ^ 2), by
      simp only [map_mul, map_pow]; linear_combination -X 0 * C (ex7X 2) ^ 2 * hx1⟩
  · exact ⟨C (ex7X 1 * ex7X 2 ^ 2) * (C (ex7X 1) * X 0 + C (ex7X 0) * X 1), by
      simp only [map_mul, map_pow]; linear_combination -X 0 ^ 2 * C (ex7X 2) ^ 2 * hx1⟩

/-- `{1, ω, ω²}` are `ℚ`-linearly independent inside `omegaField` (`a + b + c = 0` and
`a + b ω + c ω² = 0` imply `a = b = c = 0`). -/
theorem ex7_basis_indep {a b c : ℚ} (h1 : a + b + c = 0)
    (h2 : algebraMap ℚ omegaField a + algebraMap ℚ omegaField b * omegaRoot +
      algebraMap ℚ omegaField c * omegaRoot ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let P : Polynomial ℚ := Polynomial.C (a - c) + Polynomial.C (b - c) * Polynomial.X
  have hdvd : Polynomial.X ^ 2 + Polynomial.X + 1 ∣ P := by
    rw [← Ideal.mem_span_singleton]
    change P ∈ omegaIdeal
    rw [← omegaMkₐ_eq_zero_iff]
    change omegaMkₐ (Polynomial.C (a - c) + Polynomial.C (b - c) * Polynomial.X) = 0
    rw [map_add, map_mul, omegaMkₐ_C, omegaMkₐ_C, omegaMkₐ_X]
    simp only [map_sub]; linear_combination h2 - algebraMap ℚ omegaField c * omegaRoot_sq
  have hP0 : P = 0 := by_contra fun hne ↦ by
    have := Polynomial.natDegree_le_of_dvd hdvd hne
    have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
    have : P.natDegree ≤ 1 := by dsimp [P]; compute_degree!
    omega
  have hac : a = c := sub_eq_zero.mp (by simpa [P] using congrArg (·.coeff 0) hP0)
  have hbc : b = c := sub_eq_zero.mp (by simpa [P] using congrArg (·.coeff 1) hP0)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- First branch parametrization `ex7CoordRing →ₐ[ℚ] Polynomial ℚ` sending `(x₁, x₂, x₃)` to
`(T², T², T³)`. -/
noncomputable def ex7Branch1 : ex7CoordRing →ₐ[ℚ] Polynomial ℚ :=
  Ideal.Quotient.liftₐ ex7RelIdeal (aeval ![Polynomial.X ^ 2, Polynomial.X ^ 2, Polynomial.X ^ 3])
    fun p hp ↦ Submodule.span_induction (by rintro q (rfl | rfl) <;> simp <;> ring)
      (by simp) (fun _ _ _ _ ha hb ↦ by simp_all) (fun r _ _ ha ↦ by simp_all) hp

/-- Second branch parametrization `ex7CoordRing →ₐ[ℚ] Polynomial omegaField` sending
`(x₁, x₂, x₃)` to `(T², ω T², T³)`. -/
noncomputable def ex7Branch2 : ex7CoordRing →ₐ[ℚ] Polynomial omegaField :=
  Ideal.Quotient.liftₐ ex7RelIdeal
    (aeval ![Polynomial.X ^ 2, Polynomial.C omegaRoot * Polynomial.X ^ 2, Polynomial.X ^ 3])
    fun p hp ↦ Submodule.span_induction (by
      rintro q (rfl | rfl)
      · have hω3 : omegaRoot ^ 3 = 1 := calc
          omegaRoot ^ 3 = omegaRoot ^ 3 - (omegaRoot - 1) * (omegaRoot ^ 2 + omegaRoot + 1) := by
            rw [omegaRoot_sq, mul_zero, sub_zero]
          _ = 1 := by ring
        simp [mul_pow, ← Polynomial.C_pow, hω3]; ring
      · simp; ring) (by simp) (fun _ _ _ _ ha hb ↦ by simp_all) (fun r _ _ ha ↦ by simp_all) hp

private lemma ex7Branch1_mk (p : MvPolynomial (Fin 3) ℚ) :
    ex7Branch1 (ex7Mk p) = aeval ![Polynomial.X ^ 2, Polynomial.X ^ 2, Polynomial.X ^ 3] p := rfl

private lemma ex7Branch2_mk (p : MvPolynomial (Fin 3) ℚ) :
    ex7Branch2 (ex7Mk p) =
      aeval ![Polynomial.X ^ 2, Polynomial.C omegaRoot * Polynomial.X ^ 2, Polynomial.X ^ 3] p :=
  rfl

/-- Evaluation of `ex7Branch1` on the coordinate generators `x₁, x₂, x₃`. -/
theorem ex7Branch1_X (i : Fin 3) :
    ex7Branch1 (ex7X i) = ![Polynomial.X ^ 2, Polynomial.X ^ 2, Polynomial.X ^ 3] i := by
  change ex7Branch1 (ex7Mk (X i)) = _; simp [ex7Branch1_mk]

/-- Evaluation of `ex7Branch2` on the coordinate generators `x₁, x₂, x₃`. -/
theorem ex7Branch2_X (i : Fin 3) : ex7Branch2 (ex7X i) =
    ![Polynomial.X ^ 2, Polynomial.C omegaRoot * Polynomial.X ^ 2, Polynomial.X ^ 3] i := by
  change ex7Branch2 (ex7Mk (X i)) = _; simp [ex7Branch2_mk]

/-- Canonical `ℚ`-algebra embedding `cuspCoordRing →ₐ[ℚ] ex7CoordRing` sending `(x₁, x₂)` of
`cuspCoordRing` to `(ex7X 0, ex7X 2)`. -/
noncomputable def ex7FromCusp : cuspCoordRing →ₐ[ℚ] ex7CoordRing :=
  Ideal.Quotient.liftₐ cuspRelIdeal (aeval ![ex7X 0, ex7X 2]) fun p hp ↦ by
    rw [cuspRelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    simp [ex7X_cube_eq.1]

/-- `ex7FromCusp` maps `cuspX1 ↦ ex7X 0` and `cuspX2 ↦ ex7X 2`. -/
theorem ex7FromCusp_X : ex7FromCusp cuspX1 = ex7X 0 ∧ ex7FromCusp cuspX2 = ex7X 2 := by
  have h0 : ex7FromCusp (Ideal.Quotient.mk cuspRelIdeal (X 0) : cuspCoordRing) =
      aeval ![ex7X 0, ex7X 2] (X 0) := rfl
  have h1 : ex7FromCusp (Ideal.Quotient.mk cuspRelIdeal (X 1) : cuspCoordRing) =
      aeval ![ex7X 0, ex7X 2] (X 1) := rfl
  exact ⟨by simpa [cuspX1] using h0, by simpa [cuspX2] using h1⟩

/-- Composition of `ex7Branch1` with `ex7FromCusp` equals `cuspParamHom`. -/
theorem ex7Branch1_ex7FromCusp (c : cuspCoordRing) :
    ex7Branch1 (ex7FromCusp c) = cuspParamHom c := by
  obtain ⟨p, rfl⟩ := cuspMk_surjective c
  refine AlgHom.congr_fun (show (ex7Branch1.comp ex7FromCusp).comp cuspMk =
      cuspParamHom.comp cuspMk from MvPolynomial.algHom_ext fun k ↦ ?_) p
  fin_cases k
  · change ex7Branch1 (ex7FromCusp cuspX1) = cuspParamHom (cuspMk (X 0))
    rw [ex7FromCusp_X.1, ex7Branch1_X 0, cuspParamHom_mk]; simp
  · change ex7Branch1 (ex7FromCusp cuspX2) = cuspParamHom (cuspMk (X 1))
    rw [ex7FromCusp_X.2, ex7Branch1_X 2, cuspParamHom_mk]; simp

/-- Composition of `ex7Branch2` with `ex7FromCusp` equals `cuspParamHom` mapped to `omegaField`. -/
theorem ex7Branch2_ex7FromCusp (c : cuspCoordRing) :
    ex7Branch2 (ex7FromCusp c) = (cuspParamHom c).map (algebraMap ℚ omegaField) := by
  obtain ⟨p, rfl⟩ := cuspMk_surjective c
  refine AlgHom.congr_fun (show (ex7Branch2.comp ex7FromCusp).comp cuspMk =
      ((Polynomial.mapAlgHom (Algebra.ofId ℚ omegaField)).comp cuspParamHom).comp cuspMk from
      MvPolynomial.algHom_ext fun k ↦ ?_) p
  fin_cases k
  · change ex7Branch2 (ex7FromCusp cuspX1) =
      Polynomial.map (algebraMap ℚ omegaField) (cuspParamHom (cuspMk (X 0)))
    rw [ex7FromCusp_X.1, ex7Branch2_X 0, cuspParamHom_mk]; simp
  · change ex7Branch2 (ex7FromCusp cuspX2) =
      Polynomial.map (algebraMap ℚ omegaField) (cuspParamHom (cuspMk (X 1)))
    rw [ex7FromCusp_X.2, ex7Branch2_X 2, cuspParamHom_mk]; simp

private lemma ex7_cusp_reduce (p : MvPolynomial (Fin 3) ℚ) :
    ∃ a b c : MvPolynomial (Fin 2) ℚ,
      p - (aeval ![X 0, X 2] a + X 1 * aeval ![X 0, X 2] b +
        X 1 ^ 2 * aeval ![X 0, X 2] c) ∈ ex7RelIdeal := by
  let E (a b c : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 3) ℚ :=
    aeval ![X 0, X 2] a + X 1 * aeval ![X 0, X 2] b + X 1 ^ 2 * aeval ![X 0, X 2] c
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, 0, by simp⟩
  | add r s hp hq =>
    obtain ⟨a₁, b₁, c₁, h₁⟩ := hp; obtain ⟨a₂, b₂, c₂, h₂⟩ := hq
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
    rw [show (r + s) - E (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) =
        (r - E a₁ b₁ c₁) + (s - E a₂ b₂ c₂) by
      dsimp only [E]; simp only [map_add]; ring]
    exact Ideal.add_mem _ h₁ h₂
  | mul_X r k hp =>
    obtain ⟨a, b, c, hp⟩ := hp; fin_cases k
    · refine ⟨X 0 * a, X 0 * b, X 0 * c, ?_⟩
      change r * X 0 - E (X 0 * a) (X 0 * b) (X 0 * c) ∈ ex7RelIdeal
      rw [show r * X 0 - E (X 0 * a) (X 0 * b) (X 0 * c) = X 0 * (r - E a b c) by
        dsimp only [E]; simp only [map_mul, aeval_X, Matrix.cons_val_zero]; ring]
      exact Ideal.mul_mem_left _ _ hp
    · refine ⟨X 1 ^ 2 * c, a, b, ?_⟩
      change r * X 1 - E (X 1 ^ 2 * c) a b ∈ ex7RelIdeal
      rw [show r * X 1 - E (X 1 ^ 2 * c) a b = X 1 * (r - E a b c) + (X 1 ^ 3 - X 2 ^ 2) *
          aeval ![X 0, X 2] c by
        dsimp only [E]
        simp only [map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp)
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl)))
    · refine ⟨X 1 * a, X 1 * b, X 1 * c, ?_⟩
      change r * X 2 - E (X 1 * a) (X 1 * b) (X 1 * c) ∈ ex7RelIdeal
      rw [show r * X 2 - E (X 1 * a) (X 1 * b) (X 1 * c) = X 2 * (r - E a b c) by
        dsimp only [E]
        simp only [map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
      exact Ideal.mul_mem_left _ _ hp

/-- Normal-form decomposition of every element of `ex7CoordRing` as
`a + x₂ b + x₂² c` over `cuspCoordRing`. -/
theorem ex7CoordRing_decomp (x : ex7CoordRing) :
    ∃ a b c : cuspCoordRing,
      x = ex7FromCusp a + ex7X 1 * ex7FromCusp b + ex7X 1 ^ 2 * ex7FromCusp c := by
  obtain ⟨p, rfl⟩ := ex7Mk_surjective x
  obtain ⟨a, b, c, hmem⟩ := ex7_cusp_reduce p
  have hmk : ∀ q : MvPolynomial (Fin 2) ℚ, ex7Mk (aeval ![X 0, X 2] q) = ex7FromCusp (cuspMk q) :=
    AlgHom.congr_fun (show ex7Mk.comp (aeval ![X 0, X 2]) = ex7FromCusp.comp cuspMk from
      MvPolynomial.algHom_ext fun k ↦ by
        fin_cases k
        · rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
          exact ex7FromCusp_X.1.symm
        · rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
          exact ex7FromCusp_X.2.symm)
  have hzero := ex7Mk_eq_zero_iff.mpr hmem
  rw [map_sub, sub_eq_zero] at hzero
  refine ⟨cuspMk a, cuspMk b, cuspMk c, ?_⟩
  rw [hzero]; simp only [map_add, map_mul, map_pow, hmk]; rfl

/-- An element of `ex7CoordRing` vanishing on both branches `ex7Branch1` and `ex7Branch2`
equals zero. -/
theorem ex7_branches_injective {x : ex7CoordRing}
    (h1 : ex7Branch1 x = 0) (h2 : ex7Branch2 x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := ex7Mk_surjective x; obtain ⟨a, b, c, hmem⟩ := ex7_cusp_reduce p
  let emb : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := aeval ![X 0, X 2]
  let F (q : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] q
  let br1 : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ := ex7Branch1.comp ex7Mk
  let br2 : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial omegaField := ex7Branch2.comp ex7Mk
  have hemb₁ (q) : br1 (emb q) = F q :=
    AlgHom.congr_fun
      (show br1.comp emb = aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] from
        algHom_ext fun i ↦ by fin_cases i <;> simp [br1, emb, ex7Branch1_mk]) q
  have hemb₂ (q) : br2 (emb q) = (F q).map (algebraMap ℚ omegaField) :=
    AlgHom.congr_fun
      (show br2.comp emb =
          (Polynomial.mapAlgHom (Algebra.ofId ℚ omegaField)).comp
            (aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]) from
        algHom_ext fun i ↦ by
          fin_cases i <;> simp [br2, emb, ex7Branch2_mk, Polynomial.coe_mapAlgHom]) q
  have hzero₁ : F a + Polynomial.X ^ 2 * F b + Polynomial.X ^ 4 * F c = 0 := by
    have h0 : br1 (p - (emb a + X 1 * emb b + X 1 ^ 2 * emb c)) = 0 :=
      congrArg ex7Branch1 (ex7Mk_eq_zero_iff.mpr hmem)
    have hp1 : br1 p = 0 := h1
    rw [map_sub, hp1, zero_sub, neg_eq_zero, map_add, map_add, map_mul, map_mul, map_pow] at h0
    have hX1 : br1 (X 1) = Polynomial.X ^ 2 := by simp [br1, ex7Branch1_mk]
    rw [hX1, hemb₁, hemb₁, hemb₁] at h0
    simpa [show (Polynomial.X ^ 2 : Polynomial ℚ) ^ 2 = Polynomial.X ^ 4 by ring] using h0
  have hzero₂ : (F a).map (algebraMap ℚ omegaField) +
      Polynomial.C omegaRoot * (Polynomial.X ^ 2 * F b).map (algebraMap ℚ omegaField) +
      Polynomial.C (omegaRoot ^ 2) *
        (Polynomial.X ^ 4 * F c).map (algebraMap ℚ omegaField) = 0 := by
    have h0 : br2 (p - (emb a + X 1 * emb b + X 1 ^ 2 * emb c)) = 0 :=
      congrArg ex7Branch2 (ex7Mk_eq_zero_iff.mpr hmem)
    have hp2 : br2 p = 0 := h2
    rw [map_sub, hp2, zero_sub, neg_eq_zero, map_add, map_add, map_mul, map_mul, map_pow] at h0
    have hX1 : br2 (X 1) = Polynomial.C omegaRoot * Polynomial.X ^ 2 := by
      simp [br2, ex7Branch2_mk]
    rw [hX1, hemb₂, hemb₂, hemb₂] at h0
    rw [← h0]; simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, mul_pow,
      ← Polynomial.C_pow]; ring
  have hpt (d : ℕ) : (F a).coeff d = 0 ∧ (Polynomial.X ^ 2 * F b).coeff d = 0 ∧
      (Polynomial.X ^ 4 * F c).coeff d = 0 := ex7_basis_indep
    (by simpa [Polynomial.coeff_add] using congrArg (fun f : Polynomial ℚ ↦ f.coeff d) hzero₁)
    (by have hd := congrArg (fun f : Polynomial omegaField ↦ f.coeff d) hzero₂
        simpa only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_C_mul,
          Polynomial.coeff_map, mul_comm omegaRoot, mul_comm (omegaRoot ^ 2)] using hd)
  have hker (q) (hq : F q = 0) : emb q ∈ ex7RelIdeal := by
    have hq_c := cuspMk_eq_zero_iff.mp <| cuspParamHom_injective (by
      rw [cuspParamHom_mk]; exact hq)
    rw [cuspRelIdeal, Ideal.mem_span_singleton] at hq_c; obtain ⟨w, rfl⟩ := hq_c
    simp only [emb, map_mul, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ex7RelIdeal.mul_mem_right _ (Ideal.subset_span (Or.inr rfl))
  have hsum : emb a + X 1 * emb b + X 1 ^ 2 * emb c ∈ ex7RelIdeal :=
    ex7RelIdeal.add_mem
      (ex7RelIdeal.add_mem (hker a (by ext d; exact (hpt d).1))
        (ex7RelIdeal.mul_mem_left _ (hker b (by ext d; simpa using (hpt (d + 2)).2.1))))
      (ex7RelIdeal.mul_mem_left _ (hker c (by ext d; simpa using (hpt (d + 4)).2.2)))
  exact ex7Mk_eq_zero_iff.mpr (by simpa [emb] using ex7RelIdeal.add_mem hmem hsum)

/-- In `ex7CoordRing`, `x₁ - x₂` is a nonzero zero-divisor annihilated by nonzero
`x₁² + x₁x₂ + x₂²` (`main.tex:340`). -/
theorem ex7_x1_sub_x2_zeroDivisor :
    ex7X 0 - ex7X 1 ≠ 0 ∧ ex7X 0 ^ 2 + ex7X 0 * ex7X 1 + ex7X 1 ^ 2 ≠ 0 ∧
      (ex7X 0 - ex7X 1) * (ex7X 0 ^ 2 + ex7X 0 * ex7X 1 + ex7X 1 ^ 2) = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · have hc := congrArg (fun f : Polynomial omegaField ↦ f.coeff 2)
      (by have h := congrArg ex7Branch2 h0; rwa [map_sub, map_zero, ex7Branch2_X 0,
        ex7Branch2_X 1] at h : Polynomial.X ^ 2 - Polynomial.C omegaRoot * Polynomial.X ^ 2 = 0)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C_mul,
      mul_one, Polynomial.coeff_zero] at hc
    have hω1 : omegaRoot = 1 := (sub_eq_zero.mp hc).symm
    have h3 : (3 : omegaField) = 0 := by
      have h := omegaRoot_sq; rw [hω1] at h; linear_combination h
    have h3q : (3 : ℚ) = 0 := (algebraMap ℚ omegaField).injective (by simp [h3])
    norm_num at h3q
  · have hb1 : (3 : Polynomial ℚ) * Polynomial.X ^ 4 = 0 := by
      have h := congrArg ex7Branch1 h0
      rw [map_add, map_add, map_mul, map_pow, map_pow, map_zero, ex7Branch1_X 0,
        ex7Branch1_X 1] at h; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linear_combination h
    norm_num at hb1
  · calc (ex7X 0 - ex7X 1) * (ex7X 0 ^ 2 + ex7X 0 * ex7X 1 + ex7X 1 ^ 2)
        = ex7X 0 ^ 3 - ex7X 1 ^ 3 := by ring
      _ = 0 := by rw [ex7X_cube_eq.1, ex7X_cube_eq.2, sub_self]

private lemma ex7_reg_of_branches_ne_zero {d : ex7CoordRing}
    (hb1 : ex7Branch1 d ≠ 0) (hb2 : ex7Branch2 d ≠ 0) : d ∈ nonZeroDivisors ex7CoordRing :=
  mem_nonZeroDivisors_iff.mpr
    ⟨fun _ hy ↦ ex7_branches_injective
        ((mul_eq_zero.mp (by rw [← map_mul, hy, map_zero])).resolve_left hb1)
        ((mul_eq_zero.mp (by rw [← map_mul, hy, map_zero])).resolve_left hb2),
      fun _ hy ↦ ex7_branches_injective
        ((mul_eq_zero.mp (by rw [← map_mul, hy, map_zero])).resolve_right hb1)
        ((mul_eq_zero.mp (by rw [← map_mul, hy, map_zero])).resolve_right hb2)⟩

/-- Elements outside `ex7MaxIdeal` are non-zero-divisors in `ex7CoordRing`. -/
theorem ex7MaxIdeal_primeCompl_le_nonZeroDivisors :
    ex7MaxIdeal.primeCompl ≤ nonZeroDivisors ex7CoordRing := fun s hs ↦ by
  have hs' : ex7EvalZeroHom s ≠ 0 := hs
  obtain ⟨p, rfl⟩ := ex7Mk_surjective s
  have hcz {K : Type} [CommRing K] [Algebra ℚ K] (g : Fin 3 → Polynomial K)
      (hg : ∀ i, Polynomial.eval 0 (g i) = 0) (q : MvPolynomial (Fin 3) ℚ) :
      (aeval g q : Polynomial K).coeff 0 = algebraMap ℚ K (aeval 0 q) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    induction q using MvPolynomial.induction_on with
    | C _ =>
      simp only [aeval_C, IsScalarTower.algebraMap_apply ℚ K (Polynomial K),
        Polynomial.algebraMap_eq, Polynomial.eval_C, Algebra.algebraMap_self, RingHom.id_apply]
    | add _ _ ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
    | mul_X _ i _ =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hg i, mul_zero, Pi.zero_apply, map_zero]
  have hc1 := hcz (K := ℚ) ![Polynomial.X ^ 2, Polynomial.X ^ 2, Polynomial.X ^ 3]
    (fun i ↦ by fin_cases i <;> dsimp <;> simp) p
  have hc2 := hcz (K := omegaField)
    ![Polynomial.X ^ 2, Polynomial.C omegaRoot * Polynomial.X ^ 2, Polynomial.X ^ 3]
    (fun i ↦ by fin_cases i <;> dsimp <;> simp) p
  exact ex7_reg_of_branches_ne_zero
    (fun h ↦ hs' <| by
      rw [ex7EvalZeroHom_mk]; rw [ex7Branch1_mk] at h
      simpa [h] using hc1.symm)
    (fun h ↦ hs' <| (algebraMap ℚ omegaField).injective <| by
      rw [ex7EvalZeroHom_mk, map_zero]; rw [ex7Branch2_mk] at h
      simpa [h] using hc2.symm)

/-- In `A = ex7LocalRing`, `x₁ - x₂` is a nonzero zero-divisor annihilated by nonzero
`x₁² + x₁x₂ + x₂²` (`main.tex:340`). -/
theorem ex7_x1_sub_x2_zeroDivisor_local :
    let x₁ := algebraMap ex7CoordRing ex7LocalRing (ex7X 0)
    let x₂ := algebraMap ex7CoordRing ex7LocalRing (ex7X 1)
    x₁ - x₂ ≠ 0 ∧ x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 ≠ 0 ∧
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) = 0 ∧
      x₁ - x₂ ∉ nonZeroDivisors ex7LocalRing := by
  have hinj := IsLocalization.injective ex7LocalRing ex7MaxIdeal_primeCompl_le_nonZeroDivisors
  have hzd := ex7_x1_sub_x2_zeroDivisor
  have hne1 : algebraMap ex7CoordRing ex7LocalRing (ex7X 0 - ex7X 1) ≠ 0 := fun h0 ↦
    hzd.1 (hinj (by simpa using h0))
  have hne2 : algebraMap ex7CoordRing ex7LocalRing
      (ex7X 0 ^ 2 + ex7X 0 * ex7X 1 + ex7X 1 ^ 2) ≠ 0 := fun h0 ↦
    hzd.2.1 (hinj (by simpa using h0))
  have hmul : algebraMap ex7CoordRing ex7LocalRing (ex7X 0 - ex7X 1) *
      algebraMap ex7CoordRing ex7LocalRing (ex7X 0 ^ 2 + ex7X 0 * ex7X 1 + ex7X 1 ^ 2) = 0 := by
    rw [← map_mul, hzd.2.2, map_zero]
  refine ⟨by simpa only [map_sub] using hne1,
    by simpa only [map_add, map_mul, map_pow] using hne2,
    by simpa only [map_sub, map_add, map_mul, map_pow] using hmul, fun hreg ↦ ?_⟩
  refine absurd ?_ (by simpa only [map_add, map_mul, map_pow] using hne2)
  exact (mem_nonZeroDivisors_iff.mp hreg).1 _
    (by simpa only [map_sub, map_add, map_mul, map_pow] using hmul)

/-- In `ex7CoordRing` and `ex7LocalRing`, `x₁ * x₃²` is a non-zero-divisor (`main.tex:340`). -/
theorem ex7_x1_mul_x3_sq_regular :
    ex7X 0 * ex7X 2 ^ 2 ∈ nonZeroDivisors ex7CoordRing ∧
      algebraMap ex7CoordRing ex7LocalRing (ex7X 0 * ex7X 2 ^ 2) ∈
        nonZeroDivisors ex7LocalRing := by
  have hcoord : ex7X 0 * ex7X 2 ^ 2 ∈ nonZeroDivisors ex7CoordRing :=
    ex7_reg_of_branches_ne_zero (by simp [ex7Branch1_X]) (by simp [ex7Branch2_X])
  have hinj := IsLocalization.injective ex7LocalRing ex7MaxIdeal_primeCompl_le_nonZeroDivisors
  have hreg_mul (z : ex7LocalRing) (hz : algebraMap ex7CoordRing ex7LocalRing
      (ex7X 0 * ex7X 2 ^ 2) * z = 0) : z = 0 := by
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective ex7MaxIdeal.primeCompl z
    have hm1 := congrArg (· * algebraMap ex7CoordRing ex7LocalRing (m : ex7CoordRing)) hz
    simp only [zero_mul, mul_assoc, mul_comm (IsLocalization.mk' ex7LocalRing r m),
      IsLocalization.mk'_spec', ← map_mul] at hm1
    have hm2 : algebraMap ex7CoordRing ex7LocalRing ((ex7X 0 * ex7X 2 ^ 2) * r) = 0 := by
      rwa [mul_assoc]
    simp [(mem_nonZeroDivisors_iff.mp hcoord).1 r (hinj (by simpa using hm2))]
  exact ⟨hcoord, mem_nonZeroDivisors_iff.mpr
    ⟨hreg_mul, fun z hz ↦ hreg_mul z (by rw [mul_comm, hz])⟩⟩

end Ex7

section Remark8AndExc

/-- In any local ring `(A', m')`, if `a ∈ m'` and `a ^ c ∈ (u) + (a ^ (2 * c))` with `1 ≤ c`,
then `a ^ c ∈ (u)` (`main.tex:346`). -/
theorem mem_span_singleton_of_mem_sup_pow_two_mul
    {A' : Type*} [CommRing A'] [IsLocalRing A'] {a u : A'} (ha : a ∈ maximalIdeal A')
    {c : ℕ} (hc : 1 ≤ c) (hmem : a ^ c ∈ Ideal.span {u} + Ideal.span {a ^ (2 * c)}) :
    a ^ c ∈ Ideal.span {u} := by
  obtain ⟨_, hx, _, hy, hxy⟩ := Submodule.mem_sup.mp (hmem : a ^ c ∈ _ ⊔ _)
  rw [Ideal.mem_span_singleton] at hx hy; obtain ⟨q, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hy
  have hac := (maximalIdeal A').pow_mem_of_mem ha c (Nat.pos_of_ne_zero (by omega))
  obtain ⟨w, hw⟩ : IsUnit (1 - r * a ^ c) := by
    rw [← IsLocalRing.notMem_maximalIdeal]; intro hm
    exact (IsLocalRing.maximalIdeal.isMaximal A').ne_top ((Ideal.eq_top_iff_one _).mpr <|
      (show (1 : A') = (1 - r * a ^ c) + r * a ^ c by ring) ▸
        (maximalIdeal A').add_mem hm ((maximalIdeal A').mul_mem_left r hac))
  have hmul : ↑w * a ^ c = u * q := calc
    ↑w * a ^ c = (1 - r * a ^ c) * a ^ c := by rw [hw]
    _ = a ^ c - r * a ^ (2 * c) := by rw [sub_mul, one_mul, two_mul, pow_add]; ring
    _ = u * q := by rw [← hxy]; ring
  refine Ideal.mem_span_singleton.mpr ⟨q * ↑w⁻¹, ?_⟩
  calc
    a ^ c = (↑w⁻¹ : A') * (↑w * a ^ c) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = u * (q * ↑w⁻¹) := by rw [hmul]; ring

/-- Formal power series cusp ring `K⟦x₁, x₂⟧ / (x₁³ - x₂²)` (`main.tex:350`). -/
abbrev cuspPowerSeriesRing (K : Type*) [CommRing K] : Type _ :=
  MvPowerSeries (Fin 2) K ⧸
    Ideal.span {(MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2 : MvPowerSeries (Fin 2) K)}

private noncomputable def cuspToPowerSeriesBase (K : Type*) [Field K] [CharZero K] :
    cuspCoordRing →+* cuspPowerSeriesRing K :=
  let I : Ideal (MvPowerSeries (Fin 2) K) :=
    Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2}
  let toPS : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) K :=
    eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ K)) MvPowerSeries.X
  Ideal.Quotient.lift cuspRelIdeal ((Ideal.Quotient.mk I).comp toPS) fun p hp ↦ by
    rw [cuspRelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    change Ideal.Quotient.mk I (toPS ((X 0 ^ 3 - X 1 ^ 2) * q)) = 0
    rw [map_mul, map_sub, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X',
      Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right _ (Ideal.subset_span rfl)

/-- `cuspPowerSeriesRing K` is a `cuspLocalRing`-algebra for any characteristic-zero field `K`. -/
noncomputable def cuspLocalToPowerSeries (K : Type*) [Field K] [CharZero K] :
    cuspLocalRing →+* cuspPowerSeriesRing K :=
  IsLocalization.lift (M := cuspMaxIdeal.primeCompl) (g := cuspToPowerSeriesBase K)
    fun ⟨s, hs⟩ ↦ by
      let I : Ideal (MvPowerSeries (Fin 2) K) :=
        Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2}
      let toPS : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) K :=
        eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ K)) MvPowerSeries.X
      obtain ⟨p, rfl⟩ := cuspMk_surjective s
      have hp0 : aeval (0 : Fin 2 → ℚ) p ≠ 0 := fun h0 ↦
        hs (by change cuspEvalZeroHom (cuspMk p) = 0; rw [cuspEvalZeroHom_mk, h0])
      have hcc (q : MvPolynomial (Fin 2) ℚ) :
          MvPowerSeries.constantCoeff (toPS q) = algebraMap ℚ K (aeval (0 : Fin 2 → ℚ) q) := by
        induction q using MvPolynomial.induction_on with
        | C _ => simp [toPS]
        | add _ _ ha hb => simp [map_add, ha, hb]
        | mul_X _ _ _ => simp [toPS, map_mul]
      change IsUnit (Ideal.Quotient.mk I (toPS p))
      exact (Ideal.Quotient.mk I).isUnit_map (MvPowerSeries.isUnit_iff_constantCoeff.mpr <|
        Ne.isUnit (by rw [hcc p]; simpa using (RingHom.injective (algebraMap ℚ K)).ne hp0))

/-- Evaluation of `cuspLocalToPowerSeries K` on elements coming from `cuspCoordRing`. -/
theorem cuspLocalToPowerSeries_algebraMap (K : Type*) [Field K] [CharZero K]
    (p : MvPolynomial (Fin 2) ℚ) :
    cuspLocalToPowerSeries K (algebraMap cuspCoordRing cuspLocalRing
        (Ideal.Quotient.mk cuspRelIdeal p : cuspCoordRing)) =
      Ideal.Quotient.mk (Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2})
        (eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ K)) MvPowerSeries.X p) := by
  let x : cuspCoordRing := Ideal.Quotient.mk cuspRelIdeal p
  change (IsLocalization.lift (M := cuspMaxIdeal.primeCompl)
      (g := cuspToPowerSeriesBase K) _) (algebraMap cuspCoordRing cuspLocalRing x) = _
  rw [IsLocalization.lift_eq]
  rfl

/-- `cuspLocalToPowerSeries K` maps `cuspLocalX1` to the class of `MvPowerSeries.X 0`. -/
theorem cuspLocalToPowerSeries_cuspLocalX1 (K : Type*) [Field K] [CharZero K] :
    cuspLocalToPowerSeries K cuspLocalX1 =
      Ideal.Quotient.mk (Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2})
        (MvPowerSeries.X 0) := by
  simpa [cuspLocalX1, cuspX1] using cuspLocalToPowerSeries_algebraMap K (X 0)

/-- `cuspLocalToPowerSeries K` maps `cuspLocalX2` to the class of `MvPowerSeries.X 1`. -/
theorem cuspLocalToPowerSeries_cuspLocalX2 (K : Type*) [Field K] [CharZero K] :
    cuspLocalToPowerSeries K cuspLocalX2 =
      Ideal.Quotient.mk (Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2})
        (MvPowerSeries.X 1) := by
  simpa [cuspLocalX2, cuspX2] using cuspLocalToPowerSeries_algebraMap K (X 1)

/-- Explicit power-series unit `u = 1 + ∑_{i ≥ 6} a_{i+1} x₂^i` for `exc` (`main.tex:354`). -/
def excUnitSeries {K : Type*} [Ring K] (a : ℕ → K) : MvPowerSeries (Fin 2) K :=
  fun m ↦ if m = 0 then 1 else if m 0 = 0 ∧ 6 ≤ m 1 then a (m 1 + 1) else 0

/-- `excUnitSeries a` is a unit satisfying `x₂⁶ ∣ (excUnitSeries a - 1)`. -/
theorem excUnitSeries_spec {K : Type*} [CommRing K] (a : ℕ → K) :
    IsUnit (excUnitSeries a) ∧
      (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) ^ 6 ∣ (excUnitSeries a - 1) := by
  refine ⟨MvPowerSeries.isUnit_iff_constantCoeff.mpr ?_, ?_⟩
  · change IsUnit (MvPowerSeries.coeff 0 (excUnitSeries a))
    rw [MvPowerSeries.coeff_apply]; simp [excUnitSeries]
  · rw [MvPowerSeries.X_pow_dvd_iff]; intro m hm
    rw [map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_apply]
    by_cases hm0 : m = 0
    · subst hm0; simp [excUnitSeries]
    · simp [excUnitSeries, hm0,
        show ¬ (m 0 = 0 ∧ 6 ≤ m 1) from fun ⟨_, h⟩ ↦ absurd h (not_le_of_gt hm)]

/-- Evaluation and extraction for `exc` in `A' = K⟦x₁, x₂⟧/(x₁³ - x₂²)` (`main.tex:350-361`). -/
theorem exc_eval_and_extraction {K : Type*} [Field K] [CharZero K]
    (a₁ a₃ : K) (ha₃ : a₃ ^ 2 + a₃ + 1 = 0) (hu : IsUnit (2 * a₁ * a₃ + a₁))
    (a : ℕ → K) (y₃ : cuspPowerSeriesRing K) :
    let I : Ideal (MvPowerSeries (Fin 2) K) :=
      Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2}
    let uBar : cuspPowerSeriesRing K := Ideal.Quotient.mk I (excUnitSeries a)
    let x₂ : cuspPowerSeriesRing K := cuspLocalToPowerSeries K cuspLocalX2
    let v : MvPolynomial (Fin 3) cuspLocalRing →+* cuspPowerSeriesRing K :=
      eval₂Hom (cuspLocalToPowerSeries K)
        ![algebraMap K _ a₁ * x₂ * uBar, algebraMap K _ (a₁ * a₃) * x₂ * uBar, y₃]
    v (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) = 0 ∧
      ∃ z : cuspPowerSeriesRing K, IsUnit z ∧ v (X 0 + 2 * X 1) * z = x₂ ∧
        z - algebraMap K _ (↑(hu.unit⁻¹) : K) ∈ Ideal.span {x₂ ^ 6} := by
  intro I uBar x₂ v
  let A' := cuspPowerSeriesRing K; let f : K →+* A' := algebraMap K A'
  have hx₂_eq : x₂ = Ideal.Quotient.mk I (MvPowerSeries.X 1) :=
    cuspLocalToPowerSeries_cuspLocalX2 K
  have hu_ser := excUnitSeries_spec a
  have huBar : IsUnit uBar := (Ideal.Quotient.mk I).isUnit_map hu_ser.1
  have hu₁ : IsUnit (f (2 * a₁ * a₃ + a₁)) := f.isUnit_map hu
  have hc : f a₃ ^ 2 + f a₃ + 1 = 0 := by simpa [f] using congrArg f ha₃
  refine ⟨?_, ↑(huBar.unit⁻¹) * ↑(hu₁.unit⁻¹), huBar.unit⁻¹.isUnit.mul hu₁.unit⁻¹.isUnit, ?_, ?_⟩
  · simp only [v, map_add, map_mul, map_pow, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (f a₁ * x₂ * uBar) ^ 2 * hc
  · have hvP : v (X 0 + 2 * X 1) = x₂ * uBar * f (2 * a₁ * a₃ + a₁) := by
      simp [v, f, map_add, map_mul, map_ofNat]; ring
    rw [hvP]; calc x₂ * uBar * f (2 * a₁ * a₃ + a₁) * (↑(huBar.unit⁻¹) * ↑(hu₁.unit⁻¹))
        = x₂ * (uBar * ↑(huBar.unit⁻¹)) * (f (2 * a₁ * a₃ + a₁) * ↑(hu₁.unit⁻¹)) := by ring
      _ = x₂ := by simp [IsUnit.mul_val_inv]
  · obtain ⟨w, hw⟩ := hu_ser.2
    have hdiff : uBar - 1 = x₂ ^ 6 * Ideal.Quotient.mk I w := by
      rw [hx₂_eq, ← map_pow, ← map_mul, ← map_one (Ideal.Quotient.mk I), ← map_sub, hw]
    have hinv : (↑(hu₁.unit⁻¹) : A') = f (↑(hu.unit⁻¹) : K) :=
      hu₁.mul_left_cancel (by rw [IsUnit.mul_val_inv, ← map_mul, IsUnit.mul_val_inv, map_one])
    have h1 : (↑(huBar.unit⁻¹) : A') * ↑(hu₁.unit⁻¹) - f (↑(hu.unit⁻¹) : K) =
        (-(↑(huBar.unit⁻¹) : A') * (uBar - 1)) * ↑(hu₁.unit⁻¹) := by
      rw [hinv]; linear_combination (f (↑(hu.unit⁻¹) : K)) * (IsUnit.val_inv_mul huBar)
    rw [h1, hdiff, Ideal.mem_span_singleton]
    exact ⟨-(↑(huBar.unit⁻¹) : A') * Ideal.Quotient.mk I w * ↑(hu₁.unit⁻¹), by ring⟩

end Remark8AndExc

end Papers.arxiv_1508_05511
