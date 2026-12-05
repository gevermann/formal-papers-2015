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
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_1508_05511.ExampleKernels
public import Papers.arxiv_1508_05511.Examples

import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Target Ring and Full Morphism for Example 8 (`arXiv:1508.05511` `v1`)

Constructs the coefficient field `K' = ℚ(a₁, a₂)[a₃]/(a₃² - a₁a₂)`, the target formal power series
quotient `A' = K'⟦x₁, x₂, x₃⟧/(x₂³ - x₃², x₁³ - x₃²)`, the degree-50 truncated series `v(Y₃)`,
and the full `ex7LocalRing`-algebra morphism `ex7V : ex7B →ₐ[ex7LocalRing] ex7TargetRing` of
Example 8 (`main.tex:321-328`):

* `ex7Field`, `ex7a1`, `ex7a2`, `ex7a3`: field `K'` with `a₃² = a₁ a₂` and `a₁, a₂`
  algebraically independent over `ℚ`.
* `ex7TargetRing`, `ex7LocalToTarget`, `ex7Y3Series`: target ring `A'` and the truncated
  series `a₁ ∑_{i=0}^{30} x₃^i / i! + a₂ ∑_{i=31}^{50} x₃^i / i!`.
* `ex7B`, `ex7V`: source ring `B = A[Y₁, Y₂, Y₃]/(Y₁³ - Y₂³)` and full morphism `v : B →ₐ[A] A'`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Ex7FieldAndTarget

private lemma ex4BaseField_no_sqrt_a1_a2 (t : ex4BaseField) :
    t ^ 2 ≠ algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0 * X 1) := by
  intro ht
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℚ) t
  have hqm : algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hpq : p ^ 2 = (X 0 * X 1) * q ^ 2 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
      ex4BaseField <| by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hqm)] at ht
    simpa only [map_mul, map_pow] using ht
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hp0 : p ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num)] at hpq
    rcases mul_eq_zero.mp hpq.symm with hxx | hqq
    · have := congrArg (eval ![1, 1]) hxx; norm_num at this
    · exact pow_ne_zero 2 hq0 hqq
  let e := finSuccEquiv ℚ 1
  have he (r : MvPolynomial (Fin 2) ℚ) : r = 0 ↔ e r = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ e.injective (by simpa using h)⟩
  have he_p : e p ≠ 0 := fun h ↦ hp0 ((he p).mpr h)
  have he_q : e q ≠ 0 := fun h ↦ hq0 ((he q).mpr h)
  have he_x : e (X 0 * X 1) = Polynomial.C (X 0) * Polynomial.X := by
    rw [map_mul]
    have hx0 : e (X 0) = Polynomial.X := by simp [e, finSuccEquiv_apply]
    have hx1 : e (X 1) = Polynomial.C (X 0) := by
      change finSuccEquiv ℚ 1 (X 1) = _; rw [finSuccEquiv_apply, eval₂Hom_X']; rfl
    rw [hx0, hx1, mul_comm]
  have he_eq : (e p) ^ 2 = (Polynomial.C (X 0) * Polynomial.X) * (e q) ^ 2 := by
    have h := congrArg e hpq; simpa [he_x] using h
  have hcx : (Polynomial.C (X 0 : MvPolynomial (Fin 1) ℚ) * Polynomial.X) ≠ 0 := by
    intro h0
    have := congrArg (fun f : Polynomial (MvPolynomial (Fin 1) ℚ) ↦ eval ![1] (f.coeff 1)) h0
    simp at this
  have hd := congrArg Polynomial.natDegree he_eq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hcx (pow_ne_zero 2 he_q),
    Polynomial.natDegree_pow, Polynomial.natDegree_C_mul (X_ne_zero 0),
    Polynomial.natDegree_X] at hd
  omega

/-- Ideal `(a₃² - a₁ a₂)` in `ex4BaseField[a₃]` (`main.tex:321`). -/
@[expose] noncomputable def ex7FieldIdeal : Ideal (Polynomial ex4BaseField) :=
  Ideal.span {Polynomial.X ^ 2 -
    Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0 * X 1))}

/-- Maximality of `ex7FieldIdeal` in `ex4BaseField[a₃]`. -/
theorem ex7FieldIdeal_isMaximal : ex7FieldIdeal.IsMaximal := by
  refine PrincipalIdealRing.isMaximal_of_irreducible ?_
  let u := algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0 * X 1)
  have hm : (Polynomial.X ^ 2 - Polynomial.C u).Monic :=
    Polynomial.monic_X_pow_sub_C u (by norm_num)
  have hnd : (Polynomial.X ^ 2 - Polynomial.C u).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C u
  refine by_contra fun hnot ↦ ?_
  obtain ⟨c₁, c₂, hmul, hadd⟩ :=
    (Polynomial.Monic.not_irreducible_iff_exists_add_mul_eq_coeff hm hnd).mp hnot
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hmul hadd
  norm_num at hmul hadd
  rw [eq_neg_of_add_eq_zero_right hadd.symm] at hmul
  exact ex4BaseField_no_sqrt_a1_a2 c₁ (by linear_combination hmul)

/-- Field `K' = ℚ(a₁, a₂)[a₃] / (a₃² - a₁ a₂)` of `ex 7` (`main.tex:321`). -/
@[expose] noncomputable def ex7Field : Type := Polynomial ex4BaseField ⧸ ex7FieldIdeal

/-- Field instance on `ex7Field`. -/
noncomputable instance instFieldEx7Field : Field ex7Field :=
  let _ : ex7FieldIdeal.IsMaximal := ex7FieldIdeal_isMaximal
  Ideal.Quotient.field ex7FieldIdeal

/-- `ex4BaseField`-algebra instance on `ex7Field`. -/
noncomputable instance instAlgebraBaseEx7Field : Algebra ex4BaseField ex7Field :=
  inferInstanceAs (Algebra ex4BaseField (Polynomial ex4BaseField ⧸ ex7FieldIdeal))

/-- Characteristic zero instance on `ex7Field`. -/
instance instCharZeroEx7Field : CharZero ex7Field :=
  (RingHom.charZero_iff (algebraMap ex4BaseField ex7Field).injective).mp inferInstance

/-- Scalar tower `ℚ → ex4BaseField → ex7Field`. -/
instance instIsScalarTowerRatEx7Field : IsScalarTower ℚ ex4BaseField ex7Field :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦
    (RingHom.map_rat_algebraMap (algebraMap ex4BaseField ex7Field) r).symm)

/-- Transcendental parameter `a₁ ∈ ex7Field` (`main.tex:321`). -/
@[expose] noncomputable def ex7a1 : ex7Field :=
  algebraMap ex4BaseField ex7Field (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0))

/-- Transcendental parameter `a₂ ∈ ex7Field` (`main.tex:321`). -/
@[expose] noncomputable def ex7a2 : ex7Field :=
  algebraMap ex4BaseField ex7Field (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1))

/-- Generator `a₃ ∈ ex7Field` satisfying `a₃² = a₁ a₂` (`main.tex:321`). -/
@[expose] noncomputable def ex7a3 : ex7Field :=
  Ideal.Quotient.mk ex7FieldIdeal Polynomial.X

/-- Definitional formula for `ex7a1`. -/
theorem ex7a1_def :
    ex7a1 = algebraMap ex4BaseField ex7Field
      (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) := rfl

/-- Definitional formula for `ex7a2`. -/
theorem ex7a2_def :
    ex7a2 = algebraMap ex4BaseField ex7Field
      (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1)) := rfl

/-- Definitional formula for `ex7a3`. -/
theorem ex7a3_def : ex7a3 = Ideal.Quotient.mk ex7FieldIdeal Polynomial.X := rfl

/-- `ex7a3 ^ 2 = ex7a1 * ex7a2` (`main.tex:321`). -/
theorem ex7a3_sq : ex7a3 ^ 2 = ex7a1 * ex7a2 := by
  let mkF : Polynomial ex4BaseField →ₐ[ex4BaseField] ex7Field :=
    Ideal.Quotient.mkₐ ex4BaseField ex7FieldIdeal
  have h : mkF (Polynomial.X ^ 2 - Polynomial.C
      (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0 * X 1))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes, map_mul, map_mul] at h
  exact sub_eq_zero.mp h

/-- `ex7a1, ex7a2` are algebraically independent over `ℚ` (`main.tex:321`). -/
theorem ex7_a1_a2_algIndep : AlgebraicIndependent ℚ ![ex7a1, ex7a2] := by
  rw [algebraicIndependent_iff_injective_aeval]
  have hcomp : (aeval ![ex7a1, ex7a2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ex7Field).toRingHom =
      (algebraMap ex4BaseField ex7Field).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField) :=
    MvPolynomial.ringHom_ext
      (fun r ↦ by
        simp [IsScalarTower.algebraMap_apply ℚ ex4BaseField ex7Field,
          IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) ex4BaseField])
      (fun i ↦ by fin_cases i <;> simp [ex7a1, ex7a2])
  change Function.Injective
    (aeval ![ex7a1, ex7a2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ex7Field).toRingHom
  rw [hcomp]
  exact (algebraMap ex4BaseField ex7Field).injective.comp
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) ex4BaseField)

/-- Target ideal `(x₂³ - x₃², x₁³ - x₃²)` in `K'⟦x₁, x₂, x₃⟧` (`main.tex:321`). -/
@[expose] noncomputable def ex7TargetIdeal : Ideal (MvPowerSeries (Fin 3) ex7Field) :=
  Ideal.span {MvPowerSeries.X 1 ^ 3 - MvPowerSeries.X 2 ^ 2,
    MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 2 ^ 2}

/-- Target formal power series quotient ring `A' = K'⟦x₁, x₂, x₃⟧ / (x₂³ - x₃², x₁³ - x₃²)`
(`main.tex:321`). -/
@[expose] noncomputable def ex7TargetRing : Type :=
  MvPowerSeries (Fin 3) ex7Field ⧸ ex7TargetIdeal

/-- Commutative ring instance on `ex7TargetRing`. -/
noncomputable instance instCommRingEx7TargetRing : CommRing ex7TargetRing :=
  inferInstanceAs (CommRing (MvPowerSeries (Fin 3) ex7Field ⧸ ex7TargetIdeal))

/-- `ex7Field`-algebra instance on `ex7TargetRing`. -/
noncomputable instance instAlgebraFieldEx7TargetRing : Algebra ex7Field ex7TargetRing :=
  inferInstanceAs (Algebra ex7Field (MvPowerSeries (Fin 3) ex7Field ⧸ ex7TargetIdeal))

private noncomputable def ex7ToPowerSeriesBase : ex7CoordRing →+* ex7TargetRing :=
  let mkT : MvPowerSeries (Fin 3) ex7Field →+* ex7TargetRing := Ideal.Quotient.mk ex7TargetIdeal
  let φ : MvPolynomial (Fin 3) ℚ →+* ex7TargetRing :=
    mkT.comp (eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ ex7Field)) MvPowerSeries.X)
  Ideal.Quotient.lift ex7RelIdeal φ fun p hp ↦ by
    change p ∈ RingHom.ker φ
    refine (Ideal.span_le.mpr ?_) hp
    rintro q (rfl | rfl)
    · change mkT ((eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ ex7Field)) MvPowerSeries.X)
          (X 1 ^ 3 - X 2 ^ 2)) = 0
      rw [map_sub, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
    · change mkT ((eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ ex7Field)) MvPowerSeries.X)
          (X 0 ^ 3 - X 2 ^ 2)) = 0
      rw [map_sub, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))

/-- Canonical ring homomorphism `ex7LocalRing →+* ex7TargetRing` (`main.tex:321`). -/
noncomputable def ex7LocalToTarget : ex7LocalRing →+* ex7TargetRing :=
  IsLocalization.lift (M := ex7MaxIdeal.primeCompl) (g := ex7ToPowerSeriesBase) <| by
    rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex7RelIdeal) y
    have hev0 (q : MvPolynomial (Fin 3) ℚ) :
        ex7EvalZeroHom (Ideal.Quotient.mk ex7RelIdeal q) = constantCoeff q := by
      change aeval (0 : Fin 3 → ℚ) q = constantCoeff q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a k _ => simp [map_mul]
    have hp0 : constantCoeff p ≠ 0 := fun h0 ↦ hy <| by
      change Ideal.Quotient.mk ex7RelIdeal p ∈ ex7MaxIdeal
      change ex7EvalZeroHom (Ideal.Quotient.mk ex7RelIdeal p) = 0
      rw [hev0, h0]
    have hcc (q : MvPolynomial (Fin 3) ℚ) :
        MvPowerSeries.constantCoeff
            (eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ ex7Field)) MvPowerSeries.X q) =
          algebraMap ℚ ex7Field (constantCoeff q) := by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
      | mul_X a k _ =>
        rw [map_mul, map_mul, eval₂Hom_X', MvPowerSeries.constantCoeff_X, mul_zero,
          map_mul, constantCoeff_X, mul_zero, map_zero]
    change IsUnit (Ideal.Quotient.mk ex7TargetIdeal
      (eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ ex7Field)) MvPowerSeries.X p))
    exact (Ideal.Quotient.mk ex7TargetIdeal).isUnit_map <|
      MvPowerSeries.isUnit_iff_constantCoeff.mpr <|
        Ne.isUnit (by rw [hcc p]; simpa using (RingHom.injective (algebraMap ℚ ex7Field)).ne hp0)

/-- `ex7LocalRing`-algebra instance on `ex7TargetRing`. -/
noncomputable instance instAlgebraEx7LocalTargetRing : Algebra ex7LocalRing ex7TargetRing :=
  ex7LocalToTarget.toAlgebra

private lemma ex7LocalToTarget_algebraMap (p : MvPolynomial (Fin 3) ℚ) :
    algebraMap ex7LocalRing ex7TargetRing
        (algebraMap ex7CoordRing ex7LocalRing (Ideal.Quotient.mk ex7RelIdeal p)) =
      Ideal.Quotient.mk ex7TargetIdeal
        (eval₂Hom (MvPowerSeries.C.comp (algebraMap ℚ ex7Field)) MvPowerSeries.X p) := by
  let x : ex7CoordRing := Ideal.Quotient.mk ex7RelIdeal p
  change (IsLocalization.lift (M := ex7MaxIdeal.primeCompl)
      (g := ex7ToPowerSeriesBase) _) (algebraMap ex7CoordRing ex7LocalRing x) = _
  rw [IsLocalization.lift_eq]; rfl

/-- Image of coordinate variable `ex7X i` inside `ex7TargetRing`. -/
theorem ex7LocalToTarget_x (i : Fin 3) :
    algebraMap ex7LocalRing ex7TargetRing
        (algebraMap ex7CoordRing ex7LocalRing (ex7X i)) =
      Ideal.Quotient.mk ex7TargetIdeal (MvPowerSeries.X i) := by
  have hx : ex7X i = Ideal.Quotient.mk ex7RelIdeal (X i) := rfl
  rw [hx, ex7LocalToTarget_algebraMap (X i), eval₂Hom_X']

/-- Degree-50 series `v(Y₃) = a₁ ∑_{i=0}^{30} x₃^i / i! + a₂ ∑_{i=31}^{50} x₃^i / i!`
(`main.tex:327`). -/
@[expose] noncomputable def ex7Y3Series (a₁ a₂ : ex7Field) : ex7TargetRing :=
  let x₃ : ex7TargetRing := algebraMap ex7LocalRing ex7TargetRing
    (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))
  algebraMap ex7Field ex7TargetRing a₁ *
      (∑ i ∈ Finset.range 31,
        algebraMap ex7Field ex7TargetRing (algebraMap ℚ ex7Field (1 / (Nat.factorial i : ℚ))) *
          x₃ ^ i) +
    algebraMap ex7Field ex7TargetRing a₂ *
      (∑ i ∈ Finset.Icc 31 50,
        algebraMap ex7Field ex7TargetRing (algebraMap ℚ ex7Field (1 / (Nat.factorial i : ℚ))) *
          x₃ ^ i)

/-- Explicit formula lemma for `ex7Y3Series`. -/
theorem ex7Y3Series_def (a₁ a₂ : ex7Field) :
    ex7Y3Series a₁ a₂ =
      algebraMap ex7Field ex7TargetRing a₁ *
          (∑ i ∈ Finset.range 31,
            algebraMap ex7Field ex7TargetRing (algebraMap ℚ ex7Field (1 / (Nat.factorial i : ℚ))) *
              (algebraMap ex7LocalRing ex7TargetRing
                (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))) ^ i) +
        algebraMap ex7Field ex7TargetRing a₂ *
          (∑ i ∈ Finset.Icc 31 50,
            algebraMap ex7Field ex7TargetRing (algebraMap ℚ ex7Field (1 / (Nat.factorial i : ℚ))) *
              (algebraMap ex7LocalRing ex7TargetRing
                (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))) ^ i) := rfl

/-- Defining ideal `(Y₁³ - Y₂³)` of `ex7B` (`main.tex:321`). -/
@[expose] noncomputable def ex7BRelIdeal : Ideal (MvPolynomial (Fin 3) ex7LocalRing) :=
  Ideal.span {X 0 ^ 3 - X 1 ^ 3}

/-- Source algebra `B = A[Y₁, Y₂, Y₃] / (Y₁³ - Y₂³)` of `ex 7` (`main.tex:321`). -/
@[expose] noncomputable def ex7B : Type :=
  MvPolynomial (Fin 3) ex7LocalRing ⧸ ex7BRelIdeal

/-- Commutative ring instance on `ex7B`. -/
noncomputable instance instCommRingEx7B : CommRing ex7B :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) ex7LocalRing ⧸ ex7BRelIdeal))

/-- `ex7LocalRing`-algebra instance on `ex7B`. -/
noncomputable instance instAlgebraEx7LocalEx7B : Algebra ex7LocalRing ex7B :=
  inferInstanceAs (Algebra ex7LocalRing (MvPolynomial (Fin 3) ex7LocalRing ⧸ ex7BRelIdeal))

/-- Full `ex 7` morphism `v : B →ₐ[A] A'` including `ex7Y3Series` (`main.tex:324-328`). -/
@[expose] noncomputable def ex7V : ex7B →ₐ[ex7LocalRing] ex7TargetRing :=
  (Ideal.Quotient.liftₐ ex7BRelIdeal
    (aeval ![algebraMap ex7Field ex7TargetRing ex7a3 *
        algebraMap ex7LocalRing ex7TargetRing (algebraMap ex7CoordRing ex7LocalRing (ex7X 0)),
      algebraMap ex7Field ex7TargetRing ex7a3 *
        algebraMap ex7LocalRing ex7TargetRing (algebraMap ex7CoordRing ex7LocalRing (ex7X 1)),
      ex7Y3Series ex7a1 ex7a2]) fun p hp ↦ by
    rw [ex7BRelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    have hcube : (algebraMap ex7LocalRing ex7TargetRing
        (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))) ^ 3 =
        (algebraMap ex7LocalRing ex7TargetRing
          (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))) ^ 3 := by
      rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ex7X_cube_eq.1, ex7X_cube_eq.2]
    change (aeval ![algebraMap ex7Field ex7TargetRing ex7a3 *
        algebraMap ex7LocalRing ex7TargetRing (algebraMap ex7CoordRing ex7LocalRing (ex7X 0)),
      algebraMap ex7Field ex7TargetRing ex7a3 *
        algebraMap ex7LocalRing ex7TargetRing (algebraMap ex7CoordRing ex7LocalRing (ex7X 1)),
      ex7Y3Series ex7a1 ex7a2] ((X 0 ^ 3 - X 1 ^ 3) * q)) = 0
    rw [map_mul, map_sub, map_pow, map_pow, aeval_X, aeval_X]
    dsimp; rw [mul_pow, mul_pow, hcube, sub_self, zero_mul] :
      (MvPolynomial (Fin 3) ex7LocalRing ⧸ ex7BRelIdeal) →ₐ[ex7LocalRing] ex7TargetRing)

/-- Action of `ex7V` on quotient classes in `ex7B`. -/
theorem ex7V_mk (p : MvPolynomial (Fin 3) ex7LocalRing) :
    ex7V (Ideal.Quotient.mk ex7BRelIdeal p) =
      aeval ![algebraMap ex7Field ex7TargetRing ex7a3 *
          algebraMap ex7LocalRing ex7TargetRing (algebraMap ex7CoordRing ex7LocalRing (ex7X 0)),
        algebraMap ex7Field ex7TargetRing ex7a3 *
          algebraMap ex7LocalRing ex7TargetRing (algebraMap ex7CoordRing ex7LocalRing (ex7X 1)),
        ex7Y3Series ex7a1 ex7a2] p := rfl

end Ex7FieldAndTarget

end Papers.arxiv_1508_05511
