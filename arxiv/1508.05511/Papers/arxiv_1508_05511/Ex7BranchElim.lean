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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_1508_05511.Ex7Target
public import Papers.arxiv_1508_05511.Examples

import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Branch Elimination for Example 8 (`arXiv:1508.05511` `v1`)

Constructs the generic power-series branch specialization maps from `ex7TargetRing` into
`PowerSeries (FractionRing (ℚ(ω)[U₁, U₃]))` and proves that every homogeneous component of the
`Y₃`-coefficients of any element of `Ker ex7V` vanishes on both branches `ex7Branch1` and
`ex7Branch2` (`main.tex:324-339`):

* `ex7BranchC`: branch parametrization `ex7CoordRing →ₐ[ℚ] Polynomial omegaField` for `c³ = 1`.
* `ex7ExtractY3`: rewrites a polynomial in `ex7CoordRing[Y₁, Y₂, Y₃]` as a polynomial in `Y₃`.
* `ex7_branch_homog_vanish`: shows that if `q₀ ∈ Ker ex7V`, every homogeneous piece in `(Y₁, Y₂)`
  of every `Y₃^k`-coefficient of `q₀` vanishes under both `ex7BranchC 1` and `ex7BranchC omegaRoot`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Ex7BranchElimSection

private lemma poly_coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private noncomputable def ex7KOmega : Type := FractionRing (MvPolynomial (Fin 2) omegaField)

private noncomputable instance instFieldEx7KOmega : Field ex7KOmega :=
  inferInstanceAs (Field (FractionRing (MvPolynomial (Fin 2) omegaField)))

private noncomputable instance instAlgebraMvEx7KOmega :
    Algebra (MvPolynomial (Fin 2) omegaField) ex7KOmega :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) omegaField)
    (FractionRing (MvPolynomial (Fin 2) omegaField)))

private noncomputable instance instIsFracEx7KOmega :
    IsFractionRing (MvPolynomial (Fin 2) omegaField) ex7KOmega :=
  inferInstanceAs (IsFractionRing (MvPolynomial (Fin 2) omegaField)
    (FractionRing (MvPolynomial (Fin 2) omegaField)))

private noncomputable instance instAlgebraOmegaEx7KOmega : Algebra omegaField ex7KOmega :=
  inferInstanceAs (Algebra omegaField (FractionRing (MvPolynomial (Fin 2) omegaField)))

private noncomputable instance instAlgebraRatEx7KOmega : Algebra ℚ ex7KOmega :=
  inferInstanceAs (Algebra ℚ (FractionRing (MvPolynomial (Fin 2) omegaField)))

private noncomputable instance instTowerOmegaEx7KOmega :
    IsScalarTower omegaField (MvPolynomial (Fin 2) omegaField) ex7KOmega :=
  inferInstanceAs (IsScalarTower omegaField (MvPolynomial (Fin 2) omegaField)
    (FractionRing (MvPolynomial (Fin 2) omegaField)))

private noncomputable instance instTowerRatOmegaEx7KOmega :
    IsScalarTower ℚ omegaField ex7KOmega :=
  inferInstanceAs (IsScalarTower ℚ omegaField (FractionRing (MvPolynomial (Fin 2) omegaField)))

private noncomputable instance instTowerRatMvEx7KOmega :
    IsScalarTower ℚ (MvPolynomial (Fin 2) omegaField) ex7KOmega :=
  inferInstanceAs (IsScalarTower ℚ (MvPolynomial (Fin 2) omegaField)
    (FractionRing (MvPolynomial (Fin 2) omegaField)))

private lemma mv_fin2_monomial_eq {R : Type*} [CommSemiring R] (d : Fin 2 →₀ ℕ) (r : R) :
    monomial d r = C r * X 0 ^ d 0 * X 1 ^ d 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]

private lemma mv_fin1_monomial_eq {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    monomial (Finsupp.single (0 : Fin 1) n) r = C r * X 0 ^ n := by
  rw [monomial_eq, Finsupp.prod_fintype (Finsupp.single (0 : Fin 1) n)
    (fun i k ↦ (X i : MvPolynomial (Fin 1) R) ^ k) (fun _ ↦ pow_zero _), Fin.prod_univ_one]
  simp

private noncomputable def ex7U1 : ex7KOmega :=
  algebraMap (MvPolynomial (Fin 2) omegaField) ex7KOmega (X 0)

private noncomputable def ex7U3 : ex7KOmega :=
  algebraMap (MvPolynomial (Fin 2) omegaField) ex7KOmega (X 1)

private lemma ex7U1_ne_zero : ex7U1 ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero 0))

private noncomputable def ex7BasePsi0 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ex7KOmega :=
  aeval ![ex7U1, ex7U3 ^ 2 * ex7U1⁻¹]

private lemma ex7BasePsi0_injective : Function.Injective ex7BasePsi0 := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  let D := p.totalDegree
  let key (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 (D + d 0 - d 1) + Finsupp.single 1 (2 * d 1)
  let sumP : MvPolynomial (Fin 2) ℚ := ∑ d ∈ p.support, monomial (key d) (p.coeff d)
  have hsum : algebraMap (MvPolynomial (Fin 2) omegaField) ex7KOmega
      (MvPolynomial.map (algebraMap ℚ omegaField) sumP) =
      ex7U1 ^ D * ex7BasePsi0 p := by
    have hterm (d : Fin 2 →₀ ℕ) (hd : d ∈ p.support) :
        algebraMap (MvPolynomial (Fin 2) omegaField) ex7KOmega
            (MvPolynomial.map (algebraMap ℚ omegaField) (monomial (key d) (p.coeff d))) =
          ex7U1 ^ D * ex7BasePsi0 (monomial d (p.coeff d)) := by
      have hd1 : d 1 ≤ D := by
        have hle : d.sum (fun _ m ↦ m) ≤ D := le_totalDegree hd
        have hsum2 : d.sum (fun _ m ↦ m) = d 0 + d 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        omega
      rw [map_monomial, mv_fin2_monomial_eq, map_mul, map_mul, map_pow, map_pow,
        show (key d) 0 = D + d 0 - d 1 by simp [key],
        show (key d) 1 = 2 * d 1 by simp [key],
        ← algebraMap_eq (R := omegaField),
        ← IsScalarTower.algebraMap_apply omegaField (MvPolynomial (Fin 2) omegaField) ex7KOmega,
        ← IsScalarTower.algebraMap_apply ℚ omegaField ex7KOmega]
      change algebraMap ℚ ex7KOmega (p.coeff d) * ex7U1 ^ (D + d 0 - d 1) * ex7U3 ^ (2 * d 1) = _
      have hrhs : ex7BasePsi0 (monomial d (p.coeff d)) = algebraMap ℚ ex7KOmega (p.coeff d) *
          ex7U1 ^ d 0 * (ex7U3 ^ 2 * ex7U1⁻¹) ^ d 1 := by
        rw [mv_fin2_monomial_eq, map_mul, map_mul, map_pow, map_pow]
        simp [ex7BasePsi0]
      rw [hrhs]
      have hmul_eq : ex7U1 ^ (D + d 0 - d 1) * ex7U1 ^ d 1 = ex7U1 ^ (D + d 0) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow_inv : (ex7U3 ^ 2 * ex7U1⁻¹) ^ d 1 * ex7U1 ^ d 1 = ex7U3 ^ (2 * d 1) := by
        rw [← mul_pow, mul_assoc, inv_mul_cancel₀ ex7U1_ne_zero, mul_one, ← pow_mul, mul_comm]
      calc algebraMap ℚ ex7KOmega (p.coeff d) * ex7U1 ^ (D + d 0 - d 1) * ex7U3 ^ (2 * d 1)
          = algebraMap ℚ ex7KOmega (p.coeff d) * ex7U1 ^ (D + d 0 - d 1) *
              ((ex7U3 ^ 2 * ex7U1⁻¹) ^ d 1 * ex7U1 ^ d 1) := by rw [hpow_inv]
        _ = algebraMap ℚ ex7KOmega (p.coeff d) * (ex7U1 ^ (D + d 0 - d 1) * ex7U1 ^ d 1) *
              (ex7U3 ^ 2 * ex7U1⁻¹) ^ d 1 := by ring
        _ = ex7U1 ^ D * (algebraMap ℚ ex7KOmega (p.coeff d) * ex7U1 ^ d 0 *
              (ex7U3 ^ 2 * ex7U1⁻¹) ^ d 1) := by
            rw [hmul_eq, pow_add]; ring
    dsimp only [sumP]; rw [map_sum, map_sum]
    conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd ↦ hterm d hd
  have hsum0 : sumP = 0 := by
    have hk0 : algebraMap (MvPolynomial (Fin 2) omegaField) ex7KOmega
        (MvPolynomial.map (algebraMap ℚ omegaField) sumP) = 0 := by
      rw [hsum, hp, mul_zero]
    have hm0 : MvPolynomial.map (algebraMap ℚ omegaField) sumP = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 2) omegaField) ex7KOmega (by simpa using hk0)
    exact MvPolynomial.map_injective (algebraMap ℚ omegaField)
      (algebraMap ℚ omegaField).injective (by simpa using hm0)
  ext d; simp only [AddMonoidAlgebra.coeff_zero]
  by_cases hd : d ∈ p.support
  · have hcoeff_sum : sumP.coeff (key d) = p.coeff d := by
      dsimp only [sumP]
      rw [coeff_sum, Finset.sum_eq_single d]
      · simp
      · intro b hb hne
        rw [coeff_monomial, ite_eq_right]
        intro hkey
        have h1 : 2 * b 1 = 2 * d 1 := by
          simpa [key] using congrFun (congrArg DFunLike.coe hkey) 1
        have hb1 : b 1 ≤ D := by
          have hle : b.sum (fun _ m ↦ m) ≤ D := le_totalDegree hb
          have hsum2 : b.sum (fun _ m ↦ m) = b 0 + b 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          omega
        have hd1 : d 1 ≤ D := by
          have hle : d.sum (fun _ m ↦ m) ≤ D := le_totalDegree hd
          have hsum2 : d.sum (fun _ m ↦ m) = d 0 + d 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          omega
        have h0 : D + b 0 - b 1 = D + d 0 - d 1 := by
          simpa [key] using congrFun (congrArg DFunLike.coe hkey) 0
        have hb0d0 : b 0 = d 0 := by omega
        have hb1d1 : b 1 = d 1 := by omega
        exact hne (Finsupp.ext fun i ↦ by fin_cases i <;> [exact hb0d0; exact hb1d1])
      · intro hnd; exact absurd hd hnd
    rw [← hcoeff_sum, hsum0]; simp
  · exact notMem_support_iff.mp hd

private lemma ex7BaseUnit :
    ∀ y : nonZeroDivisors (MvPolynomial (Fin 2) ℚ), IsUnit (ex7BasePsi0.toRingHom y) := by
  rintro ⟨a, ha⟩
  exact IsUnit.mk0 (ex7BasePsi0 a) fun h0 ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    (ex7BasePsi0_injective (h0.trans (map_zero ex7BasePsi0).symm))

private noncomputable def ex7BaseToKOmega : ex4BaseField →ₐ[ℚ] ex7KOmega :=
  let g_ring : ex4BaseField →+* ex7KOmega :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) ex7BaseUnit
  { g_ring with
    commutes' := fun q ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) ex4BaseField q]
      dsimp only [g_ring]
      exact (IsLocalization.lift_eq ex7BaseUnit
        (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) q)).trans (ex7BasePsi0.commutes q) }

private lemma ex7BaseToKOmega_gens :
    ex7BaseToKOmega (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) = ex7U1 ∧
      ex7BaseToKOmega (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1)) =
        ex7U3 ^ 2 * ex7U1⁻¹ := by
  have h1 : ∀ p : MvPolynomial (Fin 2) ℚ,
      ex7BaseToKOmega (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField p) =
        ex7BasePsi0 p := fun p ↦ by
    change IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
      ex7BaseUnit (algebraMap _ ex4BaseField p) = _
    exact IsLocalization.lift_eq ex7BaseUnit p
  exact ⟨by simpa [ex7BasePsi0] using h1 (X 0), by simpa [ex7BasePsi0] using h1 (X 1)⟩

private noncomputable def ex7ToKOmega : ex7Field →ₐ[ℚ] ex7KOmega :=
  let lift_base : Polynomial ex4BaseField →+* ex7KOmega :=
    Polynomial.eval₂RingHom ex7BaseToKOmega.toRingHom ex7U3
  let r_hom : ex7Field →+* ex7KOmega := Ideal.Quotient.lift ex7FieldIdeal lift_base fun p hp ↦ by
    have hfi : ex7FieldIdeal = Ideal.span (Singleton.singleton (Polynomial.X ^ 2 -
        Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0 * X 1)))) := rfl
    rw [hfi, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    change lift_base ((Polynomial.X ^ 2 - Polynomial.C
        (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0 * X 1))) * q) = 0
    rw [map_mul, map_sub, map_pow]
    have hx : lift_base Polynomial.X = ex7U3 := by simp [lift_base]
    have hc : lift_base (Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField
        (X 0 * X 1))) = ex7U3 ^ 2 := by
      simp only [lift_base, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
        ex7BaseToKOmega_gens.1, ex7BaseToKOmega_gens.2]
      rw [mul_comm ex7U1, mul_assoc, inv_mul_cancel₀ ex7U1_ne_zero, mul_one]
    rw [hx, hc, sub_self, zero_mul]
  { r_hom with
    commutes' := fun q ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ ex4BaseField ex7Field q]
      change r_hom (Ideal.Quotient.mk ex7FieldIdeal
          (Polynomial.C (algebraMap ℚ ex4BaseField q))) = _
      change lift_base (Polynomial.C (algebraMap ℚ ex4BaseField q)) = _
      simp [lift_base] }

private lemma ex7ToKOmega_base (z : ex4BaseField) :
    ex7ToKOmega (algebraMap ex4BaseField ex7Field z) = ex7BaseToKOmega z := by
  change Ideal.Quotient.lift ex7FieldIdeal _ _
      (Ideal.Quotient.mk ex7FieldIdeal (Polynomial.C z)) = _
  rw [Ideal.Quotient.lift_mk]; simp

private lemma ex7ToKOmega_gens :
    ex7ToKOmega ex7a1 = ex7U1 ∧ ex7ToKOmega ex7a2 = ex7U3 ^ 2 * ex7U1⁻¹ ∧
      ex7ToKOmega ex7a3 = ex7U3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex7a1_def, ex7ToKOmega_base]; exact ex7BaseToKOmega_gens.1
  · rw [ex7a2_def, ex7ToKOmega_base]; exact ex7BaseToKOmega_gens.2
  · rw [ex7a3_def]
    change Ideal.Quotient.lift ex7FieldIdeal _ _ (Ideal.Quotient.mk ex7FieldIdeal Polynomial.X) = _
    rw [Ideal.Quotient.lift_mk]; simp




/-- Generic branch homomorphism `ex7CoordRing →ₐ[ℚ] Polynomial omegaField` for `c ^ 3 = 1`. -/
@[expose] noncomputable def ex7BranchC (c : omegaField) (hc : c ^ 3 = 1) :
    ex7CoordRing →ₐ[ℚ] Polynomial omegaField :=
  let ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial omegaField :=
    aeval ![Polynomial.X ^ 2, Polynomial.C c * Polynomial.X ^ 2, Polynomial.X ^ 3]
  Ideal.Quotient.liftₐ ex7RelIdeal ψ fun p hp ↦ by
    change p ∈ RingHom.ker ψ.toRingHom
    refine (Ideal.span_le.mpr ?_) hp
    rintro q (rfl | rfl)
    · change ψ (X 1 ^ 3 - X 2 ^ 2) = 0
      dsimp [ψ]; simp only [map_sub, map_pow, aeval_X]; dsimp
      rw [mul_pow, ← Polynomial.C_pow, hc, Polynomial.C_1, one_mul, ← pow_mul, ← pow_mul,
        sub_self]
    · change ψ (X 0 ^ 3 - X 2 ^ 2) = 0
      dsimp [ψ]; simp only [map_sub, map_pow, aeval_X]; dsimp
      rw [← pow_mul, ← pow_mul, sub_self]

/-- Action of `ex7BranchC` on the coordinate generators `ex7X i`. -/
theorem ex7BranchC_X (c : omegaField) (hc : c ^ 3 = 1) (i : Fin 3) :
    ex7BranchC c hc (ex7X i) =
      ![Polynomial.X ^ 2, Polynomial.C c * Polynomial.X ^ 2, Polynomial.X ^ 3] i := by
  change aeval ![Polynomial.X ^ 2, Polynomial.C c * Polynomial.X ^ 2, Polynomial.X ^ 3]
    (X i) = _
  simp

/-- Specialization `ex7BranchC 1` agrees with `ex7Branch1` followed by scalar extension to
`omegaField`. -/
theorem ex7BranchC_one (x : ex7CoordRing) :
    ex7BranchC 1 (one_pow 3) x = (ex7Branch1 x).map (algebraMap ℚ omegaField) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex7RelIdeal) x
  refine AlgHom.congr_fun (show (ex7BranchC 1 (one_pow 3)).comp (Ideal.Quotient.mkₐ ℚ ex7RelIdeal) =
      ((Polynomial.mapAlgHom (Algebra.ofId ℚ omegaField)).comp ex7Branch1).comp
        (Ideal.Quotient.mkₐ ℚ ex7RelIdeal) from MvPolynomial.algHom_ext fun i ↦ ?_) p
  fin_cases i
  · change ex7BranchC 1 (one_pow 3) (ex7X 0) =
      Polynomial.map (algebraMap ℚ omegaField) (ex7Branch1 (ex7X 0))
    rw [ex7BranchC_X, ex7Branch1_X]; simp
  · change ex7BranchC 1 (one_pow 3) (ex7X 1) =
      Polynomial.map (algebraMap ℚ omegaField) (ex7Branch1 (ex7X 1))
    rw [ex7BranchC_X, ex7Branch1_X]; simp
  · change ex7BranchC 1 (one_pow 3) (ex7X 2) =
      Polynomial.map (algebraMap ℚ omegaField) (ex7Branch1 (ex7X 2))
    rw [ex7BranchC_X, ex7Branch1_X]; simp

/-- Specialization `ex7BranchC omegaRoot` equals `ex7Branch2`. -/
theorem ex7BranchC_omegaRoot (x : ex7CoordRing) :
    ex7BranchC omegaRoot (by linear_combination (omegaRoot - 1) * omegaRoot_sq) x =
      ex7Branch2 x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex7RelIdeal) x
  have hω : omegaRoot ^ 3 = 1 := by linear_combination (omegaRoot - 1) * omegaRoot_sq
  change ex7BranchC omegaRoot hω (Ideal.Quotient.mk ex7RelIdeal p) =
    ex7Branch2 (Ideal.Quotient.mk ex7RelIdeal p)
  refine AlgHom.congr_fun
    (show (ex7BranchC omegaRoot hω).comp (Ideal.Quotient.mkₐ ℚ ex7RelIdeal) =
        ex7Branch2.comp (Ideal.Quotient.mkₐ ℚ ex7RelIdeal) from
      MvPolynomial.algHom_ext fun i ↦ ?_) p
  fin_cases i
  · change ex7BranchC omegaRoot hω (ex7X 0) = ex7Branch2 (ex7X 0)
    rw [ex7BranchC_X, ex7Branch2_X]
  · change ex7BranchC omegaRoot hω (ex7X 1) = ex7Branch2 (ex7X 1)
    rw [ex7BranchC_X, ex7Branch2_X]
  · change ex7BranchC omegaRoot hω (ex7X 2) = ex7Branch2 (ex7X 2)
    rw [ex7BranchC_X, ex7Branch2_X]

private lemma mvPoly_fin2_polyOmega_to_PS_inj :
    Function.Injective (eval₂Hom
      ((Polynomial.coeToPowerSeries.ringHom (R := ex7KOmega)).comp
        (Polynomial.mapRingHom (algebraMap omegaField ex7KOmega)))
      ![PowerSeries.C ex7U1, PowerSeries.C ex7U3] :
        MvPolynomial (Fin 2) (Polynomial omegaField) →+* PowerSeries ex7KOmega) := by
  let ι : MvPolynomial (Fin 2) (Polynomial omegaField) →+* PowerSeries ex7KOmega :=
    eval₂Hom ((Polynomial.coeToPowerSeries.ringHom (R := ex7KOmega)).comp
      (Polynomial.mapRingHom (algebraMap omegaField ex7KOmega)))
      ![PowerSeries.C ex7U1, PowerSeries.C ex7U3]
  let φ_base := algebraMap (MvPolynomial (Fin 2) omegaField) ex7KOmega
  have hmono (e : Fin 2 →₀ ℕ) (P : Polynomial omegaField) (n : ℕ) :
      (ι (monomial e P)).coeff n = φ_base (monomial e (P.coeff n)) := by
    have himg : ι (monomial e P) =
        (Polynomial.coeToPowerSeries.ringHom (P.map (algebraMap omegaField ex7KOmega))) *
          PowerSeries.C (ex7U1 ^ e 0 * ex7U3 ^ e 1) := by
      rw [mv_fin2_monomial_eq, map_mul, map_mul, map_pow, map_pow, eval₂Hom_C, eval₂Hom_X',
        eval₂Hom_X']
      change (Polynomial.coeToPowerSeries.ringHom.comp
          (Polynomial.mapRingHom (algebraMap omegaField ex7KOmega))) P *
          PowerSeries.C ex7U1 ^ e 0 * PowerSeries.C ex7U3 ^ e 1 = _
      rw [← map_pow PowerSeries.C, ← map_pow PowerSeries.C, mul_assoc, ← map_mul PowerSeries.C,
        RingHom.comp_apply]
      rfl
    rw [himg, PowerSeries.coeff_mul_C, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe, Polynomial.coeff_map, mv_fin2_monomial_eq, map_mul, map_mul,
      map_pow, map_pow]
    dsimp only [φ_base, ex7U1, ex7U3]
    rw [← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply omegaField (MvPolynomial (Fin 2) omegaField) ex7KOmega]
    ring
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro F hF
  have hcoeff (n : ℕ) :
      φ_base (∑ e ∈ F.support, monomial e ((F.coeff e).coeff n)) = 0 := by
    have hn := congrArg (fun p : PowerSeries ex7KOmega ↦ p.coeff n) hF
    rw [map_zero] at hn
    rw [map_sum]
    conv_lhs =>
      arg 2; ext e; rw [← hmono e (F.coeff e) n]
    have hsum_c : (∑ e ∈ F.support, (PowerSeries.coeff n) (ι (monomial e (F.coeff e)))) =
        (PowerSeries.coeff n) (∑ e ∈ F.support, ι (monomial e (F.coeff e))) :=
      (map_sum (PowerSeries.coeff n) _ F.support).symm
    rw [hsum_c]
    have hFsum : (∑ e ∈ F.support, ι (monomial e (F.coeff e))) = ι F := by
      rw [← map_sum, ← F.as_sum]
    rw [hFsum]; exact hn
  have hzero (n : ℕ) (e : Fin 2 →₀ ℕ) : (F.coeff e).coeff n = 0 := by
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) omegaField) ex7KOmega
    have hsum0 : (∑ d ∈ F.support, monomial d ((F.coeff d).coeff n)) = 0 :=
      hinj (by simpa [φ_base] using hcoeff n)
    have hc := congrArg (fun p : MvPolynomial (Fin 2) omegaField ↦ p.coeff e) hsum0
    rw [coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
    by_cases he : e ∈ F.support
    · rw [Finset.sum_eq_single e _ (fun h ↦ absurd he h)] at hc
      · simpa using hc
      · intro b _ hne; simp [coeff_monomial, hne]
    · simp [notMem_support_iff.mp he]
  ext e n; exact hzero n e

private lemma poly_mv1_u1_elim {R_T : Type*} [CommRing R_T] [IsDomain R_T]
    {P₀ : R_T} (hP₀ : P₀ ≠ 0) (P₁ : R_T) :
    ∀ (D : ℕ) (C_k : ℕ → MvPolynomial (Fin 1) R_T),
      (∑ k ∈ Finset.range (D + 1),
        (rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (C_k k)) *
          X 0 ^ (D - k) * (X 0 ^ 2 * C P₀ + X 1 ^ 2 * C P₁) ^ k = 0) →
      ∀ k ≤ D, C_k k = 0 := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro C_k hsum k hk
    let e₁ : MvPolynomial (Fin 2) R_T ≃+* Polynomial (MvPolynomial (Fin 1) R_T) :=
      (finSuccEquiv R_T 1).toRingEquiv
    have hren1 (p : MvPolynomial (Fin 1) R_T) :
        e₁ (rename (fun _ : Fin 1 ↦ (1 : Fin 2)) p) = Polynomial.C p := by
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [rename_C]; change finSuccEquiv R_T 1 (C a) = _; simp [finSuccEquiv_apply]
      | add a b ha hb => rw [map_add, e₁.map_add, ha, hb, Polynomial.C_add]
      | mul_X p j hp =>
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [map_mul, rename_X, e₁.map_mul, hp]
        have hx1 : e₁ (X 1) = Polynomial.C (X 0) := by
          change finSuccEquiv R_T 1 (X 1) = _; rw [finSuccEquiv_apply, eval₂Hom_X']; rfl
        rw [hx1, Polynomial.C_mul]
    have hx0 : e₁ (X 0) = Polynomial.X := by
      change finSuccEquiv R_T 1 (X 0) = _; simp [finSuccEquiv_apply]
    have hx1 : e₁ (X 1) = Polynomial.C (X 0) := by
      change finSuccEquiv R_T 1 (X 1) = _; rw [finSuccEquiv_apply, eval₂Hom_X']; rfl
    have hfac : e₁ (X 0 ^ 2 * C P₀ + X 1 ^ 2 * C P₁) =
        Polynomial.C (C P₀) * Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 * C P₁) := by
      rw [e₁.map_add, e₁.map_mul, e₁.map_mul, e₁.map_pow, e₁.map_pow, hx0, hx1,
        show e₁ (C P₀) = Polynomial.C (C P₀) by
          change finSuccEquiv R_T 1 (C P₀) = _; simp [finSuccEquiv_apply],
        show e₁ (C P₁) = Polynomial.C (C P₁) by
          change finSuccEquiv R_T 1 (C P₁) = _; simp [finSuccEquiv_apply],
        ← Polynomial.C_pow, ← Polynomial.C_mul]
      ring
    have hdeg_lt (j : ℕ) (hj : j < D) :
        (e₁ (rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (C_k j) *
          X 0 ^ (D - j) * (X 0 ^ 2 * C P₀ + X 1 ^ 2 * C P₁) ^ j)).coeff (2 * D) = 0 := by
      rw [e₁.map_mul, e₁.map_mul, e₁.map_pow, e₁.map_pow, hren1, hx0, hfac]
      let baseP : Polynomial (MvPolynomial (Fin 1) R_T) :=
        Polynomial.C (C P₀) * Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 * C P₁)
      let q : Polynomial (MvPolynomial (Fin 1) R_T) :=
        Polynomial.C (C_k j) * Polynomial.X ^ (D - j) * baseP ^ j
      change q.coeff (2 * D) = 0
      by_cases hq0 : q = 0
      · rw [hq0, Polynomial.coeff_zero]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hd1 : (Polynomial.C (C_k j) * Polynomial.X ^ (D - j)).natDegree ≤ D - j := by
          compute_degree!
        have hlin : baseP.natDegree ≤ 2 := by
          dsimp only [baseP]; compute_degree!
        have hd2 : (baseP ^ j).natDegree ≤ 2 * j :=
          (Polynomial.natDegree_pow_le).trans (by nlinarith)
        have hdegq : q.natDegree < 2 * D := by
          have h1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (C_k j) * Polynomial.X ^ (D - j))
            (q := baseP ^ j)
          exact (h1.trans (Nat.add_le_add hd1 hd2)).trans_lt (by omega)
        exact hdegq
    have hlead : C_k D * C P₀ ^ D = 0 := by
      have hsum_e := congrArg (fun p ↦ (e₁ p).coeff (2 * D)) hsum
      rw [map_zero, Polynomial.coeff_zero, map_sum, poly_coeff_finset_sum,
        Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ hdeg_lt j (Finset.mem_range.mp hj)),
        zero_add] at hsum_e
      rw [e₁.map_mul, e₁.map_mul, e₁.map_pow, e₁.map_pow, hren1, hx0, hfac, Nat.sub_self, pow_zero,
        mul_one] at hsum_e
      let baseP : Polynomial (MvPolynomial (Fin 1) R_T) :=
        Polynomial.C (C P₀) * Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 * C P₁)
      have hdeg2 :
          (Polynomial.C (C P₀) * Polynomial.X ^ 2 :
            Polynomial (MvPolynomial (Fin 1) R_T)).natDegree = 2 :=
        Polynomial.natDegree_C_mul_X_pow 2 (C P₀) (C_ne_zero.mpr hP₀)
      have hdeg : baseP.natDegree = 2 := by
        refine (Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_).trans hdeg2
        rw [Polynomial.natDegree_C, hdeg2]; norm_num
      have hlc1 : baseP.leadingCoeff = C P₀ := by
        rw [Polynomial.leadingCoeff, hdeg]
        dsimp only [baseP]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C]
        simp
      have hne_lc : baseP.leadingCoeff ^ D ≠ 0 := by
        rw [hlc1]; exact pow_ne_zero D (C_ne_zero.mpr hP₀)
      have hdp : (baseP ^ D).natDegree = 2 * D := by
        rw [Polynomial.natDegree_pow' hne_lc, hdeg, mul_comm]
      have hpow_lead : (baseP ^ D).coeff (2 * D) = C P₀ ^ D := by
        rw [← hdp, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow, hlc1]
      have hmul_lead : (Polynomial.C (C_k D) * baseP ^ D).coeff (2 * D) = C_k D * C P₀ ^ D := by
        rw [Polynomial.coeff_C_mul, hpow_lead]
      change (Polynomial.C (C_k D) * baseP ^ D).coeff (2 * D) = 0 at hsum_e
      rw [hmul_lead] at hsum_e
      exact hsum_e
    have hC_D : C_k D = 0 :=
      (mul_eq_zero.mp hlead).resolve_right (pow_ne_zero D (C_ne_zero.mpr hP₀))
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hC_D
    · rcases D with _ | D'
      · omega
      · have hsum' : ∑ j ∈ Finset.range (D' + 1),
            (rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (C_k j)) *
              X 0 ^ (D' - j) * (X 0 ^ 2 * C P₀ + X 1 ^ 2 * C P₁) ^ j = 0 := by
          have hsum_drop := hsum
          rw [Finset.sum_range_succ, hC_D, map_zero, zero_mul, zero_mul, add_zero] at hsum_drop
          have hfac_x0 : (∑ j ∈ Finset.range (D' + 1),
              rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (C_k j) * X 0 ^ (D' + 1 - j) *
                (X 0 ^ 2 * C P₀ + X 1 ^ 2 * C P₁) ^ j) =
              X 0 * ∑ j ∈ Finset.range (D' + 1),
                rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (C_k j) * X 0 ^ (D' - j) *
                  (X 0 ^ 2 * C P₀ + X 1 ^ 2 * C P₁) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjle : j ≤ D' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show D' + 1 - j = (D' - j) + 1 by omega, pow_succ]; ring
          rw [hfac_x0] at hsum_drop
          exact (mul_eq_zero.mp hsum_drop).resolve_left (X_ne_zero 0)
        exact ih D' (Nat.lt_succ_self D') C_k hsum' k (Nat.lt_succ_iff.mp hlt)

/-- Rewrites a polynomial in `ex7CoordRing[Y₁, Y₂, Y₃]` as a univariate polynomial in `Y₃` with
coefficients in `ex7CoordRing[Y₁, Y₂]`. -/
@[expose] noncomputable def ex7ExtractY3 (q₀ : MvPolynomial (Fin 3) ex7CoordRing) :
    Polynomial (MvPolynomial (Fin 2) ex7CoordRing) :=
  let e₂ := (renameEquiv ex7CoordRing (Equiv.swap (0 : Fin 3) 2)).toRingEquiv.trans
    (finSuccEquiv ex7CoordRing 2).toRingEquiv
  Polynomial.mapRingHom (renameEquiv ex7CoordRing (Equiv.swap (0 : Fin 2) 1)).toRingHom (e₂ q₀)

/-- Expansion of `q₀` in powers of `X 2` (`Y₃`) over `ex7CoordRing[Y₁, Y₂]`. -/
theorem ex7ExtractY3_eval (q₀ : MvPolynomial (Fin 3) ex7CoordRing) :
    q₀ = ∑ k ∈ (ex7ExtractY3 q₀).support,
      aeval ![X 0, X 1] ((ex7ExtractY3 q₀).coeff k) * X 2 ^ k := by
  let R := ex7CoordRing
  have hf_hom : (Polynomial.eval₂RingHom
      (aeval ![X 0, X 1] : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R).toRingHom
        (X 2)).comp
      ((Polynomial.mapRingHom (renameEquiv R (Equiv.swap (0 : Fin 2) 1)).toRingHom).comp
        ((finSuccEquiv R 2).toRingHom.comp (renameEquiv R (Equiv.swap (0 : Fin 3) 2)).toRingHom)) =
      RingHom.id (MvPolynomial (Fin 3) R) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      change Polynomial.eval₂ _ (X 2) (Polynomial.map _ (finSuccEquiv R 2
        (renameEquiv R _ (C r)))) = C r
      simp [finSuccEquiv_apply]
    · fin_cases i
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change Polynomial.eval₂ _ (X 2)
          (Polynomial.map (renameEquiv R (Equiv.swap (0 : Fin 2) 1)).toRingHom
            (finSuccEquiv R 2 (rename (Equiv.swap (0 : Fin 3) 2) (X 0)))) = X 0
        rw [rename_X, show Equiv.swap (0 : Fin 3) 2 0 = Fin.succ 1 by decide, finSuccEquiv_X_succ]
        simp [rename_X]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change Polynomial.eval₂ _ (X 2)
          (Polynomial.map (renameEquiv R (Equiv.swap (0 : Fin 2) 1)).toRingHom
            (finSuccEquiv R 2 (rename (Equiv.swap (0 : Fin 3) 2) (X 1)))) = X 1
        rw [rename_X, show Equiv.swap (0 : Fin 3) 2 1 = Fin.succ 0 by decide, finSuccEquiv_X_succ]
        simp [rename_X]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change Polynomial.eval₂ _ (X 2)
          (Polynomial.map (renameEquiv R (Equiv.swap (0 : Fin 2) 1)).toRingHom
            (finSuccEquiv R 2 (rename (Equiv.swap (0 : Fin 3) 2) (X 2)))) = X 2
        rw [rename_X, show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide, finSuccEquiv_X_zero]
        simp
  have h1 := RingHom.congr_fun hf_hom q₀
  simp only [RingHom.comp_apply, RingHom.id_apply, RingEquiv.toRingHom_eq_coe] at h1
  conv_lhs => rw [← h1]
  change Polynomial.eval₂ (aeval ![X 0, X 1]).toRingHom (X 2) (ex7ExtractY3 q₀) = _
  rw [Polynomial.eval₂_eq_sum]
  rfl

/-- Every homogeneous component in `(Y₁, Y₂)` of every `Y₃^k`-coefficient of a kernel element `q₀`
vanishes under the branch specialization `ex7BranchC c hc` for any cube root of unity `c`. -/
theorem ex7_branch_homog_vanish {c : omegaField} (hc : c ^ 3 = 1)
    (q₀ : MvPolynomial (Fin 3) ex7CoordRing)
    (hv : ex7V (Ideal.Quotient.mk ex7BRelIdeal
      (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) q₀)) = 0)
    (k m : ℕ) :
    let H := ((ex7ExtractY3 q₀).coeff k).homogeneousComponent m
    ex7BranchC c hc (eval ![ex7X 0, ex7X 1] H) = 0 := by
  intro H
  let K_T := PowerSeries ex7KOmega
  let x₁_T : K_T := PowerSeries.X ^ 2
  let x₂_T : K_T := PowerSeries.C (algebraMap omegaField ex7KOmega c) * PowerSeries.X ^ 2
  let x₃_T : K_T := PowerSeries.X ^ 3
  let hsub : MvPowerSeries.HasSubst ![x₁_T, x₂_T, x₃_T] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i
      · change PowerSeries.constantCoeff x₁_T = 0; simp [x₁_T]
      · change PowerSeries.constantCoeff x₂_T = 0; simp [x₂_T]
      · change PowerSeries.constantCoeff x₃_T = 0; simp [x₃_T]
  let φ_ps : MvPowerSeries (Fin 3) ex7Field →+* K_T :=
    (MvPowerSeries.substAlgHom hsub).toRingHom.comp
      (MvPowerSeries.map ex7ToKOmega.toRingHom)
  have hφ_ps_C (a : ex7Field) : φ_ps (MvPowerSeries.C a) = PowerSeries.C (ex7ToKOmega a) := by
    dsimp only [φ_ps]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.map_C]
    change MvPowerSeries.substAlgHom hsub (algebraMap ex7KOmega _ (ex7ToKOmega a)) = _
    rw [AlgHom.commutes]; rfl
  have hφ_ps_X (i : Fin 3) :
      φ_ps (MvPowerSeries.X i) = ![x₁_T, x₂_T, x₃_T] i := by
    dsimp only [φ_ps]
    rw [RingHom.comp_apply, MvPowerSeries.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPowerSeries.substAlgHom_X]
  have hφ_ker : ex7TargetIdeal ≤ RingHom.ker φ_ps := by
    have hti : ex7TargetIdeal = Ideal.span {MvPowerSeries.X 1 ^ 3 - MvPowerSeries.X 2 ^ 2,
        MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 2 ^ 2} := rfl
    rw [hti, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · change φ_ps (MvPowerSeries.X 1 ^ 3 - MvPowerSeries.X 2 ^ 2) = 0
      rw [map_sub, map_pow, map_pow, hφ_ps_X 1, hφ_ps_X 2]
      dsimp [x₂_T, x₃_T]
      rw [mul_pow, ← map_pow PowerSeries.C, ← map_pow, hc, map_one,
        map_one PowerSeries.C, one_mul, ← pow_mul, ← pow_mul, sub_self]
    · change φ_ps (MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 2 ^ 2) = 0
      rw [map_sub, map_pow, map_pow, hφ_ps_X 0, hφ_ps_X 2]
      dsimp [x₁_T, x₃_T]; rw [← pow_mul, ← pow_mul, sub_self]
  let branchPS : ex7TargetRing →+* K_T := Ideal.Quotient.lift ex7TargetIdeal φ_ps hφ_ker
  have hbr_x (i : Fin 3) :
      branchPS (algebraMap ex7LocalRing ex7TargetRing
          (algebraMap ex7CoordRing ex7LocalRing (ex7X i))) =
        ![x₁_T, x₂_T, x₃_T] i := by
    rw [ex7LocalToTarget_x i]; exact hφ_ps_X i
  have hbr_C (r : ℚ) :
      branchPS (algebraMap ex7LocalRing ex7TargetRing
          (algebraMap ex7CoordRing ex7LocalRing (algebraMap ℚ ex7CoordRing r))) =
        PowerSeries.C (algebraMap ℚ ex7KOmega r) := by
    have hq_num : (r.den : ℚ) * r = r.num := by
      conv_lhs => rhs; rw [← Rat.num_div_den r]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
    have hq_inj : Function.Injective (algebraMap ℚ ex7KOmega) := by
      have h1 : algebraMap ℚ ex7KOmega =
          (algebraMap (MvPolynomial (Fin 2) omegaField) ex7KOmega).comp
            ((algebraMap omegaField (MvPolynomial (Fin 2) omegaField)).comp
              (algebraMap ℚ omegaField)) :=
        RingHom.ext fun q ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply,
            ← IsScalarTower.algebraMap_apply omegaField (MvPolynomial (Fin 2) omegaField) ex7KOmega,
            ← IsScalarTower.algebraMap_apply ℚ omegaField ex7KOmega]
      rw [h1]
      exact (IsFractionRing.injective (MvPolynomial (Fin 2) omegaField) ex7KOmega).comp
        ((MvPolynomial.C_injective (R := omegaField) (σ := Fin 2)).comp
          (algebraMap ℚ omegaField).injective)
    have hden_ne : (r.den : ex7KOmega) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ ex7KOmega)]
      exact fun h0 ↦ r.den_nz (Nat.cast_eq_zero.mp (hq_inj (h0.trans (map_zero _).symm)))
    have hinv : PowerSeries.C ((r.den : ex7KOmega)⁻¹) * PowerSeries.C (r.den : ex7KOmega) = 1 := by
      rw [← map_mul PowerSeries.C, inv_mul_cancel₀ hden_ne, map_one PowerSeries.C]
    have hden_eq : PowerSeries.C (r.den : ex7KOmega) *
        branchPS (algebraMap ex7LocalRing ex7TargetRing
          (algebraMap ex7CoordRing ex7LocalRing (algebraMap ℚ ex7CoordRing r))) =
        PowerSeries.C (r.den : ex7KOmega) * PowerSeries.C (algebraMap ℚ ex7KOmega r) := by
      calc PowerSeries.C (r.den : ex7KOmega) *
            branchPS (algebraMap ex7LocalRing ex7TargetRing
              (algebraMap ex7CoordRing ex7LocalRing (algebraMap ℚ ex7CoordRing r)))
          = branchPS (algebraMap ex7LocalRing ex7TargetRing
              (algebraMap ex7CoordRing ex7LocalRing
                (algebraMap ℚ ex7CoordRing ((r.den : ℚ) * r)))) := by
            simp only [map_mul, map_natCast]
        _ = PowerSeries.C (r.den : ex7KOmega) * PowerSeries.C (algebraMap ℚ ex7KOmega r) := by
            rw [← map_natCast (algebraMap ℚ ex7KOmega), ← map_mul PowerSeries.C, ← map_mul,
              hq_num]
            simp only [map_intCast]
    calc branchPS (algebraMap ex7LocalRing ex7TargetRing
          (algebraMap ex7CoordRing ex7LocalRing (algebraMap ℚ ex7CoordRing r)))
        = (PowerSeries.C ((r.den : ex7KOmega)⁻¹) * PowerSeries.C (r.den : ex7KOmega)) *
            branchPS (algebraMap ex7LocalRing ex7TargetRing
              (algebraMap ex7CoordRing ex7LocalRing (algebraMap ℚ ex7CoordRing r))) := by
          rw [hinv, one_mul]
      _ = PowerSeries.C ((r.den : ex7KOmega)⁻¹) * (PowerSeries.C (r.den : ex7KOmega) *
            branchPS (algebraMap ex7LocalRing ex7TargetRing
              (algebraMap ex7CoordRing ex7LocalRing (algebraMap ℚ ex7CoordRing r)))) :=
          mul_assoc _ _ _
      _ = PowerSeries.C ((r.den : ex7KOmega)⁻¹) *
            (PowerSeries.C (r.den : ex7KOmega) * PowerSeries.C (algebraMap ℚ ex7KOmega r)) := by
          rw [hden_eq]
      _ = PowerSeries.C (algebraMap ℚ ex7KOmega r) := by
          rw [← mul_assoc, hinv, one_mul]
  have hmap_coePS (P : Polynomial omegaField) :
      PowerSeries.map (algebraMap omegaField ex7KOmega) P.toPowerSeries =
        Polynomial.coeToPowerSeries.ringHom (P.map (algebraMap omegaField ex7KOmega)) := by
    ext n; simp
  have hbr_alg : ∀ x : ex7CoordRing,
      branchPS (algebraMap ex7LocalRing ex7TargetRing
          (algebraMap ex7CoordRing ex7LocalRing x)) =
        PowerSeries.map (algebraMap omegaField ex7KOmega) (ex7BranchC c hc x).toPowerSeries := by
    let lhs : ex7CoordRing →+* K_T := branchPS.comp
      ((algebraMap ex7LocalRing ex7TargetRing).comp (algebraMap ex7CoordRing ex7LocalRing))
    let rhs : ex7CoordRing →+* K_T :=
      (Polynomial.coeToPowerSeries.ringHom.comp
        (Polynomial.mapRingHom (algebraMap omegaField ex7KOmega))).comp
        (ex7BranchC c hc).toRingHom
    have hlr : lhs = rhs := by
      apply Ideal.Quotient.ringHom_ext
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
      · change branchPS (algebraMap ex7LocalRing ex7TargetRing
            (algebraMap ex7CoordRing ex7LocalRing (algebraMap ℚ ex7CoordRing r))) =
          rhs (algebraMap ℚ ex7CoordRing r)
        rw [hbr_C r]
        dsimp only [rhs]
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes]
        change _ = Polynomial.coeToPowerSeries.ringHom
          (Polynomial.map (algebraMap omegaField ex7KOmega)
            (Polynomial.C (algebraMap ℚ omegaField r)))
        rw [Polynomial.map_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
          ← IsScalarTower.algebraMap_apply ℚ omegaField ex7KOmega]
      · change branchPS (algebraMap ex7LocalRing ex7TargetRing
            (algebraMap ex7CoordRing ex7LocalRing (ex7X i))) = _
        rw [hbr_x i]
        have hbc : (ex7BranchC c hc) (ex7X i) =
            ![Polynomial.X ^ 2, Polynomial.C c * Polynomial.X ^ 2, Polynomial.X ^ 3] i :=
          ex7BranchC_X c hc i
        change _ = Polynomial.coeToPowerSeries.ringHom
          (Polynomial.map (algebraMap omegaField ex7KOmega) ((ex7BranchC c hc) (ex7X i)))
        rw [hbc]; fin_cases i <;> simp [x₁_T, x₂_T, x₃_T]
    intro x
    exact (RingHom.congr_fun hlr x).trans (hmap_coePS _).symm
  let P₀_T : Polynomial omegaField := ∑ i ∈ Finset.range 31,
    Polynomial.C (algebraMap ℚ omegaField (1 / (Nat.factorial i : ℚ))) * Polynomial.X ^ (3 * i)
  let P₁_T : Polynomial omegaField := ∑ i ∈ Finset.Icc 31 50,
    Polynomial.C (algebraMap ℚ omegaField (1 / (Nat.factorial i : ℚ))) * Polynomial.X ^ (3 * i)
  have hP₀_ne : P₀_T ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg (fun p : Polynomial omegaField ↦ p.coeff 0) h0
    dsimp only [P₀_T] at hc0
    rw [poly_coeff_finset_sum, Finset.sum_eq_single 0] at hc0
    · simp at hc0
    · intro b _ hb0; simp [hb0]
    · intro h0'; exact absurd (by simp : 0 ∈ Finset.range 31) h0'
  let ι_S : MvPolynomial (Fin 2) (Polynomial omegaField) →+* K_T :=
    eval₂Hom ((Polynomial.coeToPowerSeries.ringHom (R := ex7KOmega)).comp
      (Polynomial.mapRingHom (algebraMap omegaField ex7KOmega)))
      ![PowerSeries.C ex7U1, PowerSeries.C ex7U3]
  have hι_P (P : Polynomial omegaField) :
      ι_S (C P) = PowerSeries.map (algebraMap omegaField ex7KOmega) P.toPowerSeries := by
    dsimp only [ι_S]
    rw [eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, ← hmap_coePS]
  have hbr_y3 :
      PowerSeries.C ex7U1 * branchPS (ex7Y3Series ex7a1 ex7a2) =
        ι_S (X 0 ^ 2 * C P₀_T + X 1 ^ 2 * C P₁_T) := by
    have ha (a : ex7Field) : branchPS (algebraMap ex7Field ex7TargetRing a) =
        PowerSeries.C (ex7ToKOmega a) := by
      change φ_ps (MvPowerSeries.C a) = _; exact hφ_ps_C a
    have hq (r : ℚ) : branchPS (algebraMap ex7Field ex7TargetRing (algebraMap ℚ ex7Field r)) =
        PowerSeries.C (algebraMap omegaField ex7KOmega (algebraMap ℚ omegaField r)) := by
      rw [ha, ex7ToKOmega.commutes, ← IsScalarTower.algebraMap_apply ℚ omegaField ex7KOmega]
    rw [ex7Y3Series_def, map_add, map_mul, map_mul, ha ex7a1, ha ex7a2, ex7ToKOmega_gens.1,
      ex7ToKOmega_gens.2.1, map_sum, map_sum]
    have hx3_pow (i : ℕ) :
        branchPS (algebraMap ex7LocalRing ex7TargetRing
            (algebraMap ex7CoordRing ex7LocalRing (ex7X 2)) ^ i) =
          PowerSeries.X ^ (3 * i) := by
      rw [map_pow, hbr_x 2]; dsimp [x₃_T]; rw [← pow_mul]
    have hterm_ps (i : ℕ) :
        PowerSeries.C (algebraMap omegaField ex7KOmega
            (algebraMap ℚ omegaField (1 / (Nat.factorial i : ℚ)))) * PowerSeries.X ^ (3 * i) =
          PowerSeries.map (algebraMap omegaField ex7KOmega) (Polynomial.coeToPowerSeries.ringHom
            (Polynomial.C (algebraMap ℚ omegaField (1 / (Nat.factorial i : ℚ))) *
              Polynomial.X ^ (3 * i))) := by
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, PowerSeries.map_C,
        PowerSeries.map_X]
    have hsum0 :
        (∑ i ∈ Finset.range 31, branchPS (algebraMap ex7Field ex7TargetRing
            (algebraMap ℚ ex7Field (1 / (Nat.factorial i : ℚ))) *
            algebraMap ex7LocalRing ex7TargetRing
              (algebraMap ex7CoordRing ex7LocalRing (ex7X 2)) ^ i)) =
          ι_S (C P₀_T) := by
      rw [hι_P]; dsimp only [P₀_T]
      change _ = PowerSeries.map (algebraMap omegaField ex7KOmega)
        (Polynomial.coeToPowerSeries.ringHom (∑ i ∈ Finset.range 31,
          Polynomial.C (algebraMap ℚ omegaField (1 / (Nat.factorial i : ℚ))) *
            Polynomial.X ^ (3 * i)))
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, hq, hx3_pow]; exact hterm_ps i
    have hsum1 :
        (∑ i ∈ Finset.Icc 31 50, branchPS (algebraMap ex7Field ex7TargetRing
            (algebraMap ℚ ex7Field (1 / (Nat.factorial i : ℚ))) *
            algebraMap ex7LocalRing ex7TargetRing
              (algebraMap ex7CoordRing ex7LocalRing (ex7X 2)) ^ i)) =
          ι_S (C P₁_T) := by
      rw [hι_P]; dsimp only [P₁_T]
      change _ = PowerSeries.map (algebraMap omegaField ex7KOmega)
        (Polynomial.coeToPowerSeries.ringHom (∑ i ∈ Finset.Icc 31 50,
          Polynomial.C (algebraMap ℚ omegaField (1 / (Nat.factorial i : ℚ))) *
            Polynomial.X ^ (3 * i)))
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, hq, hx3_pow]; exact hterm_ps i
    have hι_rhs : ι_S (X 0 ^ 2 * C P₀_T + X 1 ^ 2 * C P₁_T) =
        PowerSeries.C ex7U1 ^ 2 * ι_S (C P₀_T) + PowerSeries.C ex7U3 ^ 2 * ι_S (C P₁_T) := by
      simp [ι_S]
    rw [hι_rhs, hsum0, hsum1]
    calc PowerSeries.C ex7U1 * (PowerSeries.C ex7U1 * ι_S (C P₀_T) +
            PowerSeries.C (ex7U3 ^ 2 * ex7U1⁻¹) * ι_S (C P₁_T))
        = PowerSeries.C (ex7U1 ^ 2) * ι_S (C P₀_T) +
            PowerSeries.C (ex7U3 ^ 2 * (ex7U1 * ex7U1⁻¹)) * ι_S (C P₁_T) := by
          simp only [map_mul, map_pow]; ring
      _ = PowerSeries.C ex7U1 ^ 2 * ι_S (C P₀_T) + PowerSeries.C ex7U3 ^ 2 * ι_S (C P₁_T) := by
          rw [mul_inv_cancel₀ ex7U1_ne_zero, mul_one, map_pow, map_pow]
  let Q := ex7ExtractY3 q₀
  let D := Q.natDegree
  let eval_c : MvPolynomial (Fin 2) ex7CoordRing →+* MvPolynomial (Fin 1) (Polynomial omegaField) :=
    eval₂Hom (C.comp (ex7BranchC c hc).toRingHom)
      ![X 0 * C (Polynomial.X ^ 2), X 0 * C (Polynomial.C c * Polynomial.X ^ 2)]
  have heval_c_rel (R : MvPolynomial (Fin 2) ex7CoordRing) :
      ι_S (rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (eval_c R)) =
        branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal (MvPolynomial.map
          (algebraMap ex7CoordRing ex7LocalRing) (aeval ![X 0, X 1] R)))) := by
    let l : MvPolynomial (Fin 2) ex7CoordRing →+* K_T :=
      ι_S.comp ((rename (fun _ : Fin 1 ↦ (1 : Fin 2))).toRingHom.comp eval_c)
    let r_map : MvPolynomial (Fin 2) ex7CoordRing →+* K_T :=
      branchPS.comp (ex7V.toRingHom.comp ((Ideal.Quotient.mk ex7BRelIdeal).comp
        ((MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing)).comp
          (aeval ![X 0, X 1] : MvPolynomial (Fin 2) ex7CoordRing →ₐ[ex7CoordRing] _).toRingHom)))
    refine RingHom.congr_fun (show l = r_map from MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_)
      R
    · have h1 : eval_c (C r) = C (ex7BranchC c hc r) := by simp [eval_c]
      change ι_S ((rename _) (eval_c (C r))) =
        branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal (MvPolynomial.map
          (algebraMap ex7CoordRing ex7LocalRing) (aeval ![X 0, X 1] (C r)))))
      rw [h1, rename_C, hι_P, aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
        ← algebraMap_eq]
      change _ = branchPS (ex7V (algebraMap ex7LocalRing ex7B
        (algebraMap ex7CoordRing ex7LocalRing r)))
      rw [AlgHom.commutes, hbr_alg r]
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · have h1 : eval_c (X 0) = X 0 * C (Polynomial.X ^ 2) := by simp [eval_c]
        change ι_S ((rename _) (eval_c (X 0))) =
          branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal (MvPolynomial.map
            (algebraMap ex7CoordRing ex7LocalRing) (aeval ![X 0, X 1] (X 0)))))
        rw [h1, map_mul (rename _), rename_X, rename_C, map_mul, hι_P,
          show ι_S (X 1) = PowerSeries.C ex7U3 by simp [ι_S]]
        rw [aeval_X]; dsimp only [Matrix.cons_val_zero]
        rw [map_X, ex7V_mk, aeval_X]; dsimp only [Matrix.cons_val_zero]
        rw [map_mul, show branchPS (algebraMap ex7Field ex7TargetRing ex7a3) =
            PowerSeries.C (ex7ToKOmega ex7a3) from hφ_ps_C _, ex7ToKOmega_gens.2.2, hbr_x 0]
        simp [x₁_T]
      · have h1 : eval_c (X 1) = X 0 * C (Polynomial.C c * Polynomial.X ^ 2) := by simp [eval_c]
        change ι_S ((rename _) (eval_c (X 1))) =
          branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal (MvPolynomial.map
            (algebraMap ex7CoordRing ex7LocalRing) (aeval ![X 0, X 1] (X 1)))))
        rw [h1, map_mul (rename _), rename_X, rename_C, map_mul, hι_P,
          show ι_S (X 1) = PowerSeries.C ex7U3 by simp [ι_S]]
        rw [aeval_X]; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [map_X, ex7V_mk, aeval_X]; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [map_mul, show branchPS (algebraMap ex7Field ex7TargetRing ex7a3) =
            PowerSeries.C (ex7ToKOmega ex7a3) from hφ_ps_C _, ex7ToKOmega_gens.2.2, hbr_x 1]
        simp [x₂_T]
  have hv_ps : branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal
      (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) q₀))) = 0 := by
    rw [hv, map_zero]
  have hsum_ps : ι_S (∑ j ∈ Finset.range (D + 1),
      rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (eval_c (Q.coeff j)) *
        X 0 ^ (D - j) * (X 0 ^ 2 * C P₀_T + X 1 ^ 2 * C P₁_T) ^ j) = 0 := by
    have hq₀_eq := ex7ExtractY3_eval q₀
    have hsup : Q.support ⊆ Finset.range (D + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hj))
    have hbr_y3_var : PowerSeries.C ex7U1 * branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal
        (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) (X 2)))) =
        ι_S (X 0 ^ 2 * C P₀_T + X 1 ^ 2 * C P₁_T) := by
      rw [map_X, ex7V_mk, aeval_X]
      dsimp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val]
      exact hbr_y3
    have hq_sum : q₀ = ∑ j ∈ Finset.range (D + 1),
        aeval ![X 0, X 1] (Q.coeff j) * X 2 ^ j := by
      rw [hq₀_eq]
      exact Finset.sum_subset hsup fun j _ hj ↦ by
        rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_mul]
    let Ψ : MvPolynomial (Fin 3) ex7CoordRing →+* K_T :=
      branchPS.comp (ex7V.toRingHom.comp ((Ideal.Quotient.mk ex7BRelIdeal).comp
        (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing))))
    have hmul_zero := congrArg (PowerSeries.C ex7U1 ^ D * ·) hv_ps
    rw [mul_zero] at hmul_zero
    change PowerSeries.C ex7U1 ^ D * Ψ q₀ = 0 at hmul_zero
    rw [← hmul_zero, map_sum, show Ψ q₀ = ∑ j ∈ Finset.range (D + 1),
        Ψ (aeval ![X 0, X 1] (Q.coeff j) * X 2 ^ j) by
      conv_lhs => rw [hq_sum]
      exact map_sum Ψ _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change ι_S (rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (eval_c (Q.coeff j)) *
        X 0 ^ (D - j) * (X 0 ^ 2 * C P₀_T + X 1 ^ 2 * C P₁_T) ^ j) =
      PowerSeries.C ex7U1 ^ D * Ψ (aeval ![X 0, X 1] (Q.coeff j) * X 2 ^ j)
    have hx0_ι : ι_S (X 0) = PowerSeries.C ex7U1 := by simp [ι_S]
    have h1_c : branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal
        (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing)
          (aeval ![X 0, X 1] (Q.coeff j))))) = Ψ (aeval ![X 0, X 1] (Q.coeff j)) := rfl
    have h2_c : branchPS (ex7V (Ideal.Quotient.mk ex7BRelIdeal
        (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) (X 2)))) = Ψ (X 2) := rfl
    rw [map_mul, map_mul, map_pow, map_pow, heval_c_rel, map_mul Ψ, map_pow Ψ, hx0_ι,
      ← hbr_y3_var, mul_pow, h1_c, h2_c]
    have hsplit : PowerSeries.C ex7U1 ^ D =
        PowerSeries.C ex7U1 ^ (D - j) * PowerSeries.C ex7U1 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hsplit]; ring
  have hsum_S : ∑ j ∈ Finset.range (D + 1),
      rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (eval_c (Q.coeff j)) *
        X 0 ^ (D - j) * (X 0 ^ 2 * C P₀_T + X 1 ^ 2 * C P₁_T) ^ j = 0 :=
    mvPoly_fin2_polyOmega_to_PS_inj (hsum_ps.trans (map_zero _).symm)
  have heval_k0 : eval_c (Q.coeff k) = 0 := by
    by_cases hkD : k ≤ D
    · exact poly_mv1_u1_elim hP₀_ne P₁_T D (fun j ↦ eval_c (Q.coeff j)) hsum_S k hkD
    · have hk0 : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hk0, map_zero]
  have hcoeff_m (S : MvPolynomial (Fin 2) ex7CoordRing) :
      (eval_c S).coeff (Finsupp.single 0 m) =
        ex7BranchC c hc (eval ![ex7X 0, ex7X 1] (S.homogeneousComponent m)) := by
    let g_c : MvPolynomial (Fin 2) ex7CoordRing →+* Polynomial omegaField :=
      eval₂Hom (ex7BranchC c hc).toRingHom ![ex7BranchC c hc (ex7X 0), ex7BranchC c hc (ex7X 1)]
    have hg_eq (T : MvPolynomial (Fin 2) ex7CoordRing) :
        g_c T = ex7BranchC c hc (eval ![ex7X 0, ex7X 1] T) := by
      refine RingHom.congr_fun (show g_c = (ex7BranchC c hc).toRingHom.comp
          (eval ![ex7X 0, ex7X 1]) from MvPolynomial.ringHom_ext (fun r ↦ by simp [g_c])
            fun i ↦ by fin_cases i <;> simp [g_c]) T
    rw [← hg_eq]
    have hm_sum : S.homogeneousComponent m =
        ∑ d ∈ S.support with d 0 + d 1 = m, monomial d (S.coeff d) := by
      ext d
      rw [coeff_homogeneousComponent, coeff_sum]
      have hdeg_d : d.degree = d 0 + d 1 := by
        change d.sum (fun _ m ↦ m) = d 0 + d 1
        rw [Finsupp.sum_fintype d _ (fun _ ↦ rfl), Fin.sum_univ_two]
      by_cases hdm : d.degree = m
      · have hdm' : d 0 + d 1 = m := hdeg_d.symm.trans hdm
        simp only [hdm, ↓reduceIte]
        by_cases hd : d ∈ S.support
        · rw [Finset.sum_eq_single d]
          · simp
          · intro b _ hne; simp [coeff_monomial, hne]
          · intro hn; exact absurd (Finset.mem_filter.mpr ⟨hd, hdm'⟩) hn
        · rw [Finset.sum_eq_zero]
          · exact notMem_support_iff.mp hd
          · intro b hb; simp only [coeff_monomial]
            split_ifs with hbd
            · subst hbd; exact absurd (Finset.mem_filter.mp hb).1 hd
            · rfl
      · have hdm' : d 0 + d 1 ≠ m := fun h ↦ hdm (hdeg_d.trans h)
        simp only [hdm, ↓reduceIte]
        symm
        rw [Finset.sum_eq_zero]
        intro b hb; simp only [coeff_monomial]
        split_ifs with hbd
        · subst hbd; exact absurd (Finset.mem_filter.mp hb).2 hdm'
        · rfl
    rw [hm_sum, map_sum]
    conv_lhs => rw [S.as_sum, map_sum, coeff_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hmon_eval : eval_c (monomial d (S.coeff d)) =
        monomial (Finsupp.single 0 (d 0 + d 1)) (g_c (monomial d (S.coeff d))) := by
      have hg_mon : g_c (monomial d (S.coeff d)) = ex7BranchC c hc (S.coeff d) *
          (Polynomial.X ^ 2) ^ d 0 * (Polynomial.C c * Polynomial.X ^ 2) ^ d 1 := by
        rw [mv_fin2_monomial_eq, map_mul, map_mul, map_pow, map_pow]
        simp [g_c, ex7BranchC_X]
      rw [mv_fin1_monomial_eq, hg_mon, mv_fin2_monomial_eq, map_mul, map_mul, map_pow, map_pow,
        show eval_c (C (S.coeff d)) = C (ex7BranchC c hc (S.coeff d)) from by simp [eval_c],
        show eval_c (X 0) = X 0 * C (Polynomial.X ^ 2) from by simp [eval_c],
        show eval_c (X 1) = X 0 * C (Polynomial.C c * Polynomial.X ^ 2) from by simp [eval_c],
        mul_pow, mul_pow, pow_add]
      simp only [map_mul, map_pow]; ring
    rw [hmon_eval, coeff_monomial]
    by_cases hdm : d 0 + d 1 = m
    · simp [hdm]
    · have hneq : Finsupp.single (0 : Fin 1) (d 0 + d 1) ≠ Finsupp.single (0 : Fin 1) m :=
        fun h ↦ hdm (by simpa using congrFun (congrArg DFunLike.coe h) 0)
      simp only [hneq, hdm, ↓reduceIte]
  rw [← hcoeff_m (Q.coeff k), heval_k0]; simp

end Ex7BranchElimSection

end Papers.arxiv_1508_05511
