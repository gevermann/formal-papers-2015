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
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_1508_05511.Computations
public import Papers.arxiv_1508_05511.Ex10Kernel
public import Papers.arxiv_1508_05511.Ex10Witness
public import Papers.arxiv_1508_05511.Ex7Target
public import Papers.arxiv_1508_05511.Examples
public import Papers.arxiv_1508_05511.Section3Examples

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 3 Worked Smooth Models `C` and `D`: `ex 15` and `ex 16` (`arXiv:1508.05511` `v1`)

Formalizes the Section 3 constructions of `C`, `D`, smoothness over `Ā` and `A`, tensor
identifications `C ≃ₐ[Ā] Ā ⊗[A] D`, polynomial lift approximations `y'`, and `v̄` factorizations
for Example 18 and Example 19 (`main.tex:466-519`), together with a disproof
of the `j = 1..e` geometric-sum formula printed at `main.tex:495`:

* `ex15_factorization` (`main.tex:466-490`).
* `ex16_printed_geom_sum_ne_inv`, `ex16_printed_geom_sum_ne_inv_intended`, `ex16_factorization`,
  `ex16_intended_witness` (`main.tex:493-519`).

## Formalization notes

* `main.tex:495` (Example 19): prints `θ₄⁻² = ∑_{j=1}^e (1 - θ₄²)^j` starting at
  `j = 1`, which evaluates to `θ₄⁻² - 1 ≠ θ₄⁻²` whenever `(1 - θ₄²)^e = 0` in a nontrivial ring
  (such as `Ā₁₆[a₁, a₂, a₃, a₄]`); the valid index range is `j = 0..e-1`
  (`ex16_isUnit_of_isNilpotent_one_sub`).
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial IsLocalRing
open scoped TensorProduct

section Ex15AndEx16

/-- Kernel compatibility helper for lifting an `A`-algebra morphism `B →ₐ[A] A'` to
`Ā[Y] / J̄ →ₐ[Ā] Ā'`. -/
lemma sec3BarLift_ker {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    {I_A : Ideal A} {I' : Ideal A'} [Algebra (A ⧸ I_A) (A' ⧸ I')]
    (halg : ∀ a : A, algebraMap (A ⧸ I_A) (A' ⧸ I') (Ideal.Quotient.mk I_A a) =
      Ideal.Quotient.mk I' (algebraMap A A' a))
    {m : ℕ} (J : Ideal (MvPolynomial (Fin m) A))
    (v : (MvPolynomial (Fin m) A ⧸ J) →ₐ[A] A') :
    let mkĀ := Ideal.Quotient.mk I_A
    let mkĀ' := Ideal.Quotient.mk I'
    ∀ p ∈ J.map (MvPolynomial.map mkĀ),
      (aeval fun j ↦ mkĀ' (v (Ideal.Quotient.mk J (X j))) :
        MvPolynomial (Fin m) (A ⧸ I_A) →ₐ[A ⧸ I_A] (A' ⧸ I')) p = 0 := by
  intro mkĀ mkĀ' p hp
  have hker : J.map (MvPolynomial.map mkĀ) ≤ RingHom.ker
      (aeval (fun j ↦ mkĀ' (v (Ideal.Quotient.mk J (X j)))) :
        MvPolynomial (Fin m) (A ⧸ I_A) →ₐ[A ⧸ I_A] (A' ⧸ I')).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]; intro q hq
    let mkB : MvPolynomial (Fin m) A →+* (MvPolynomial (Fin m) A ⧸ J) := Ideal.Quotient.mk J
    let f₁ : MvPolynomial (Fin m) A →+* (A' ⧸ I') :=
      (aeval (fun j ↦ mkĀ' (v (mkB (X j)))) :
        MvPolynomial (Fin m) (A ⧸ I_A) →ₐ[A ⧸ I_A] (A' ⧸ I')).toRingHom.comp (MvPolynomial.map mkĀ)
    let f₂ : MvPolynomial (Fin m) A →+* (A' ⧸ I') := mkĀ'.comp (v.toRingHom.comp mkB)
    have hring : f₁ = f₂ := MvPolynomial.ringHom_ext
      (fun a ↦ by
        dsimp only [f₁, f₂]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, aeval_C]
        rw [halg a, ← v.commutes a]; rfl)
      fun j ↦ by
        dsimp only [f₁, f₂]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, aeval_X]
    have hq0 : mkB q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
    change f₁ q = 0
    rw [hring]
    change mkĀ' (v (mkB q)) = 0
    rw [hq0, map_zero, map_zero]
  exact hker hp

/-- Section 3 smooth factorization for `ex 15` (`main.tex:466-490`):
`C₁₅ = Ā₁₅[a₁, a₃] ≃ₐ[Ā₁₅] Ā₁₅ ⊗[A] A[a₁, a₃]` (`d³ = x₃⁸`) is standard smooth over `Ā₁₅`
and factors `(ex7V)_bar`. -/
theorem ex15_factorization :
    let x₃ : ex7LocalRing := algebraMap ex7CoordRing ex7LocalRing (ex7X 2)
    let I_A : Ideal ex7LocalRing := Ideal.span {x₃ ^ 8}
    let Ā := ex7LocalRing ⧸ I_A
    let mkĀ : ex7LocalRing →+* Ā := Ideal.Quotient.mk I_A
    let Ā' := ex7TargetRing ⧸ Ideal.span {algebraMap ex7LocalRing ex7TargetRing (x₃ ^ 8)}
    let mkĀ' : ex7TargetRing →+* Ā' :=
      Ideal.Quotient.mk (Ideal.span {algebraMap ex7LocalRing ex7TargetRing (x₃ ^ 8)})
    let φĀ : Ā →+* Ā' := Ideal.Quotient.lift I_A (mkĀ'.comp (algebraMap _ _)) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkĀ' (algebraMap _ _ (x₃ ^ 8 * r)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let _ : Algebra Ā Ā' := φĀ.toAlgebra
    let B_bar := MvPolynomial (Fin 3) Ā ⧸ ex7BRelIdeal.map (MvPolynomial.map mkĀ)
    let D₁₅ := MvPolynomial (Fin 2) ex7LocalRing ⧸ (⊥ : Ideal (MvPolynomial (Fin 2) ex7LocalRing))
    let C₁₅ := MvPolynomial (Fin 2) Ā ⧸
      (⊥ : Ideal (MvPolynomial (Fin 2) ex7LocalRing)).map (MvPolynomial.map mkĀ)
    let v_bar : B_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
      (aeval fun j ↦ mkĀ' (ex7V (Ideal.Quotient.mk ex7BRelIdeal (X j))))
      (sec3BarLift_ker (fun _ ↦ rfl) ex7BRelIdeal ex7V)
    Algebra.IsStandardSmooth ex7LocalRing D₁₅ ∧ Algebra.IsStandardSmooth Ā C₁₅ ∧
      Nonempty (C₁₅ ≃ₐ[Ā] (Ā ⊗[ex7LocalRing] D₁₅)) ∧
      ∃ (f : B_bar →ₐ[Ā] C₁₅) (w_bar : C₁₅ →ₐ[Ā] Ā'), w_bar.comp f = v_bar := by
  intro x₃ I_A Ā mkĀ Ā' mkĀ' φĀ _ B_bar D₁₅ C₁₅ v_bar
  have hD₁₅ : Algebra.IsStandardSmooth ex7LocalRing D₁₅ :=
    Algebra.IsStandardSmooth.of_algEquiv (R := ex7LocalRing)
      (quotientBotAlgEquiv ex7LocalRing).symm
  let w : D₁₅ →ₐ[ex7LocalRing] ex7TargetRing := Ideal.Quotient.liftₐ ⊥
    (aeval ![algebraMap ex7Field ex7TargetRing ex7a1, algebraMap ex7Field ex7TargetRing ex7a3])
    fun p hp ↦ by rw [Ideal.mem_bot.mp hp, map_zero]
  let mkD : MvPolynomial (Fin 2) ex7LocalRing →+* D₁₅ := Ideal.Quotient.mk ⊥
  let x₁D : D₁₅ := algebraMap ex7LocalRing D₁₅ (algebraMap ex7CoordRing ex7LocalRing (ex7X 0))
  let x₂D : D₁₅ := algebraMap ex7LocalRing D₁₅ (algebraMap ex7CoordRing ex7LocalRing (ex7X 1))
  let x₃D : D₁₅ := algebraMap ex7LocalRing D₁₅ x₃
  let y₃D : D₁₅ := mkD (X 0) *
    ∑ i ∈ Finset.range 8, algebraMap ex7LocalRing D₁₅ (algebraMap ℚ ex7LocalRing
      (1 / (Nat.factorial i : ℚ))) * x₃D ^ i
  let y' : Fin 3 → D₁₅ := ![mkD (X 1) * x₁D, mkD (X 1) * x₂D, y₃D]
  have hIy : ∀ p ∈ ex7BRelIdeal, eval y' (MvPolynomial.map (algebraMap ex7LocalRing D₁₅) p) ∈
      Ideal.span {algebraMap ex7LocalRing D₁₅ (x₃ ^ 8)} := by
    intro p hp
    have hri : ex7BRelIdeal = Ideal.span {X 0 ^ 3 - X 1 ^ 3} := rfl
    rw [hri, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    have hcube0 : y' 0 ^ 3 - y' 1 ^ 3 = 0 := by
      simp only [y', Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
        show x₁D ^ 3 = x₂D ^ 3 by
          simp only [x₁D, x₂D, ← map_pow, ex7X_cube_eq.1, ex7X_cube_eq.2]]
      ring
    simp only [map_mul, map_sub, map_pow, MvPolynomial.map_X, eval_X, hcube0, zero_mul,
      Ideal.zero_mem]
  have hvw : ∀ j : Fin 3, ex7V (Ideal.Quotient.mk ex7BRelIdeal (X j)) - w (y' j) ∈
      Ideal.span {algebraMap ex7LocalRing ex7TargetRing (x₃ ^ 8)} := by
    intro j; fin_cases j
    · rw [ex7V_mk]; dsimp only
      have hwy0 : w (y' 0) = algebraMap ex7Field ex7TargetRing ex7a3 *
          algebraMap ex7LocalRing ex7TargetRing
            (algebraMap ex7CoordRing ex7LocalRing (ex7X 0)) := by
        change w (mkD (X 1) * x₁D) = _
        rw [map_mul, show w (mkD (X 1)) = algebraMap ex7Field ex7TargetRing ex7a3 by
            change aeval _ (X 1) = _; simp,
          w.commutes]
      simp [hwy0]
    · rw [ex7V_mk]; dsimp only
      have hwy1 : w (y' 1) = algebraMap ex7Field ex7TargetRing ex7a3 *
          algebraMap ex7LocalRing ex7TargetRing
            (algebraMap ex7CoordRing ex7LocalRing (ex7X 1)) := by
        change w (mkD (X 1) * x₂D) = _
        rw [map_mul, show w (mkD (X 1)) = algebraMap ex7Field ex7TargetRing ex7a3 by
            change aeval _ (X 1) = _; simp,
          w.commutes]
      simp [hwy1]
    · change ex7V (Ideal.Quotient.mk ex7BRelIdeal (X 2)) - w (y' 2) ∈ _
      let c_fac : ℕ → ex7TargetRing := fun i ↦
        algebraMap ex7Field ex7TargetRing (algebraMap ℚ ex7Field (1 / (Nat.factorial i : ℚ)))
      let x₃T : ex7TargetRing := algebraMap ex7LocalRing ex7TargetRing x₃
      have hfac_eq (i : ℕ) :
          algebraMap ex7LocalRing ex7TargetRing (algebraMap ℚ ex7LocalRing
              (1 / (Nat.factorial i : ℚ))) = c_fac i := by
        have hu_fac : IsUnit ((Nat.factorial i : ℕ) : ex7TargetRing) := by
          simpa using (algebraMap ex7Field ex7TargetRing).isUnit_map
            ((algebraMap ℚ ex7Field).isUnit_map
              (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))))
        refine hu_fac.mul_left_cancel ?_
        have hnat : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (f : R →+* ex7TargetRing),
            f (algebraMap ℚ R (Nat.factorial i : ℚ)) =
              ((Nat.factorial i : ℕ) : ex7TargetRing) :=
          fun _ _ _ f ↦ by simp only [map_natCast]
        calc ((Nat.factorial i : ℕ) : ex7TargetRing) *
              algebraMap ex7LocalRing ex7TargetRing (algebraMap ℚ ex7LocalRing
                (1 / (Nat.factorial i : ℚ)))
            = algebraMap ex7LocalRing ex7TargetRing (algebraMap ℚ ex7LocalRing
                ((Nat.factorial i : ℚ) * (1 / (Nat.factorial i : ℚ)))) := by
                rw [← hnat ex7LocalRing (algebraMap _ _), ← map_mul, ← map_mul]
          _ = 1 := by
                rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
                  map_one, map_one]
          _ = algebraMap ex7Field ex7TargetRing (algebraMap ℚ ex7Field
                ((Nat.factorial i : ℚ) * (1 / (Nat.factorial i : ℚ)))) := by
                rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
                  map_one, map_one]
          _ = ((Nat.factorial i : ℕ) : ex7TargetRing) * c_fac i := by
                dsimp only [c_fac]; rw [map_mul, map_mul, hnat ex7Field (algebraMap _ _)]
      have hwy2 : w (y' 2) = algebraMap ex7Field ex7TargetRing ex7a1 *
          ∑ i ∈ Finset.range 8, c_fac i * x₃T ^ i := by
        change w y₃D = _
        dsimp only [y₃D]; rw [map_mul, map_sum]
        congr 1
        · change aeval _ (X 0) = _; simp
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, map_pow, w.commutes, w.commutes, hfac_eq]
      have hsplit : ∑ i ∈ Finset.range 31, c_fac i * x₃T ^ i =
          (∑ i ∈ Finset.range 8, c_fac i * x₃T ^ i) +
            ∑ i ∈ Finset.Ico 8 31, c_fac i * x₃T ^ i := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (fun i ↦ c_fac i * x₃T ^ i) (Nat.zero_le 8)
            (by omega : 8 ≤ 31)]
      have hmem_pow : ∀ {k : ℕ}, 8 ≤ k → x₃T ^ k ∈
          Ideal.span {algebraMap ex7LocalRing ex7TargetRing (x₃ ^ 8)} := by
        intro k hk
        rw [show k = 8 + (k - 8) by omega, pow_add, show x₃T ^ 8 =
            algebraMap ex7LocalRing ex7TargetRing (x₃ ^ 8) from (map_pow _ _ _).symm]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hdiff : ex7V (Ideal.Quotient.mk ex7BRelIdeal (X 2)) - w (y' 2) =
          algebraMap ex7Field ex7TargetRing ex7a1 *
            (∑ i ∈ Finset.Ico 8 31, c_fac i * x₃T ^ i) +
          algebraMap ex7Field ex7TargetRing ex7a2 *
            (∑ i ∈ Finset.Icc 31 50, c_fac i * x₃T ^ i) := by
        rw [ex7V_mk]; simp only [aeval_X, Matrix.cons_val_two, ex7Y3Series_def]
        change _ + _ - _ = _
        rw [hwy2]
        have hx3' : (algebraMap ex7LocalRing ex7TargetRing
            (algebraMap ex7CoordRing ex7LocalRing (ex7X 2))) = x₃T := rfl
        rw [hx3', hsplit, mul_add]; ring
      rw [hdiff]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦
        Ideal.mul_mem_left _ _ (hmem_pow (Finset.mem_Ico.mp hi).1)))
        (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦
          Ideal.mul_mem_left _ _ (hmem_pow (by have := (Finset.mem_Icc.mp hi).1; omega))))
  have hfac := sec3InducedBarFactorization (x₃ ^ 8) ex7BRelIdeal
    (⊥ : Ideal (MvPolynomial (Fin 2) ex7LocalRing)) hD₁₅ ex7V w y' hIy hvw
  exact ⟨hD₁₅, hfac.1, hfac.2.1, hfac.2.2.2⟩

/-- **Disproof of `main.tex:495` (Example 19)**: if `(1 - θ) ^ e = 0` and `θ` is a
unit in a nontrivial commutative ring `R`, the `j = 1..e` geometric sum equals `θ⁻¹ - 1`, so
`θ * (∑ j ∈ Finset.Icc 1 e, (1 - θ) ^ j) = 1 - θ ≠ 1` and
`∑ j ∈ Finset.Icc 1 e, (1 - θ) ^ j ≠ (↑hu.unit⁻¹ : R)`. -/
theorem ex16_printed_geom_sum_ne_inv {R : Type*} [CommRing R] [Nontrivial R] {θ : R} {e : ℕ}
    (he : (1 - θ) ^ e = 0) (hu : IsUnit θ) :
    θ * (∑ j ∈ Finset.Icc 1 e, (1 - θ) ^ j) = 1 - θ ∧
      ∑ j ∈ Finset.Icc 1 e, (1 - θ) ^ j ≠ (↑hu.unit⁻¹ : R) := by
  have hsum : ∑ j ∈ Finset.Icc 1 e, (1 - θ) ^ j =
      (1 - θ) * ∑ j ∈ Finset.range e, (1 - θ) ^ j := by
    rw [show Finset.Icc 1 e = Finset.image Nat.succ (Finset.range e) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ by subst h; omega⟩,
      Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.succ_eq_add_one, pow_succ']
  have hmul : θ * (∑ j ∈ Finset.Icc 1 e, (1 - θ) ^ j) = 1 - θ := by
    rw [hsum, mul_left_comm, ← Fin.sum_univ_eq_sum_range,
      (ex16_isUnit_of_isNilpotent_one_sub he).1, mul_one]
  refine ⟨hmul, fun hEq ↦ ?_⟩
  have h1 : (1 : R) = 1 - θ := by
    calc (1 : R) = θ * (↑hu.unit⁻¹ : R) := hu.mul_val_inv.symm
      _ = θ * ∑ j ∈ Finset.Icc 1 e, (1 - θ) ^ j := by rw [hEq]
      _ = 1 - θ := hmul
  exact hu.ne_zero (by linear_combination h1)

/-- Concrete intended-ring instantiation of `ex16_printed_geom_sum_ne_inv` on
`Ā₁₆[a₁, a₂, a₃, a₄]` (`Ā₁₆ = ex10LocalRing / (x₂¹²)`) with `θ = (1 + a₂ x₂²)²` and `e = 6`
(`main.tex:495`). -/
theorem ex16_printed_geom_sum_ne_inv_intended :
    let Ā₁₆ := ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12}
    let R := MvPolynomial (Fin 4) Ā₁₆
    let x₂_bar : Ā₁₆ := Ideal.Quotient.mk _ ex10LocalX2
    let θ : R := (1 + X 1 * C x₂_bar ^ 2) ^ 2
    ∃ hu : IsUnit θ,
      (1 - θ) ^ 6 = 0 ∧
      θ * (∑ j ∈ Finset.Icc 1 6, (1 - θ) ^ j) = 1 - θ ∧
      ∑ j ∈ Finset.Icc 1 6, (1 - θ) ^ j ≠ (↑hu.unit⁻¹ : R) := by
  intro Ā₁₆ R x₂_bar θ
  have hx12 : x₂_bar ^ 12 = 0 := by
    change (Ideal.Quotient.mk (Ideal.span {ex10LocalX2 ^ 12}) ex10LocalX2) ^ 12 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have he : (1 - θ) ^ 6 = 0 := by
    have hfac : 1 - θ = -(X 1 * (2 + X 1 * C x₂_bar ^ 2)) * C (x₂_bar ^ 2) := by
      simp only [θ, map_pow]; ring
    rw [hfac, mul_pow, ← map_pow C (x₂_bar ^ 2), ← pow_mul, show 2 * 6 = 12 by norm_num, hx12,
      C_0, mul_zero]
  have hu : IsUnit θ := (ex16_isUnit_of_isNilpotent_one_sub he).2
  have hx2m : ex10LocalX2 ∈ maximalIdeal ex10LocalRing := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal ex10MaxIdeal ex10LocalRing]
    refine Ideal.mem_map_of_mem _ ?_
    change ex10EquivCusp (Ideal.Quotient.mk ex10RelIdeal (X 1)) ∈ cuspMaxIdeal
    change Ideal.Quotient.mk cuspRelIdeal (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) (X 1)) ∈
      cuspMaxIdeal
    rw [renameEquiv_apply, rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide]
    exact cuspX_mem_cuspMaxIdeal.1
  have hle : Ideal.span {ex10LocalX2 ^ 12} ≤ maximalIdeal ex10LocalRing :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      rw [show (12 : ℕ) = 1 + 11 by rfl, pow_add, pow_one]
      exact Ideal.mul_mem_right _ _ hx2m))
  let π : Ā₁₆ →+* (ex10LocalRing ⧸ maximalIdeal ex10LocalRing) := Ideal.Quotient.factor hle
  let _ : Field (ex10LocalRing ⧸ maximalIdeal ex10LocalRing) := Ideal.Quotient.field _
  have _ : Nontrivial Ā₁₆ := ⟨⟨1, 0, fun h ↦
    (one_ne_zero : (1 : ex10LocalRing ⧸ maximalIdeal ex10LocalRing) ≠ 0)
      (by simpa [map_one, map_zero] using congrArg π h)⟩⟩
  have _ : Nontrivial R := inferInstance
  exact ⟨hu, he, ex16_printed_geom_sum_ne_inv he hu⟩

private noncomputable def truncDeg11 {R : Type*} [CommRing R] (p : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range 12, Polynomial.C (p.coeff k) * Polynomial.X ^ k

private lemma natDegree_truncDeg11 {R : Type*} [CommRing R] (p : Polynomial R) :
    (truncDeg11 p).natDegree ≤ 11 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hlt : k ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le k).trans hlt)

private lemma x_pow_12_dvd_sub_truncDeg11 {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial.X ^ 12 ∣ p - truncDeg11 p := by
  rw [Polynomial.X_pow_dvd_iff]; intro k hk
  rw [Polynomial.coeff_sub, sub_eq_zero]
  change p.coeff k =
    Polynomial.lcoeff R k (∑ j ∈ Finset.range 12, Polynomial.C (p.coeff j) * Polynomial.X ^ j)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [Ne.symm hbk])
    (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_eq_left rfl]

private lemma eval₂_mem_span_X_pow12 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : S) (q : Polynomial R) (hq : Polynomial.X ^ 12 ∣ q) :
    Polynomial.eval₂RingHom φ x q ∈ Ideal.span {x ^ 12} := by
  obtain ⟨r, rfl⟩ := hq
  rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private lemma eval₂_eq_zero_of_X_pow12_dvd {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {x : S} (hx : x ^ 12 = 0) {q : Polynomial R}
    (hq : Polynomial.X ^ 12 ∣ q) :
    Polynomial.eval₂RingHom φ x q = 0 := by
  obtain ⟨r, rfl⟩ := hq
  rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, hx, zero_mul]

private noncomputable def ex16T3P : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  1 + Polynomial.C (X 0) * Polynomial.X

private noncomputable def ex16T4P : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  1 + Polynomial.C (X 1) * Polynomial.X ^ 2

private noncomputable def ex16Inv3P : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  ∑ j ∈ Finset.range 12,
    (-(Polynomial.C (X 0 : MvPolynomial (Fin 2) ℚ)) * Polynomial.X) ^ j

private noncomputable def ex16Inv4P : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  ∑ j ∈ Finset.range 6, (1 - ex16T4P) ^ j

private noncomputable def ex16Inv4SqP : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  ∑ j ∈ Finset.range 6, (1 - ex16T4P ^ 2) ^ j

private noncomputable def ex16Q14P : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.C (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / 4))

private noncomputable def ex16YPoly : Fin 5 → Polynomial (MvPolynomial (Fin 2) ℚ) :=
  ![truncDeg11 (ex16T3P ^ 3 * ex16Inv4SqP), truncDeg11 (ex16T4P ^ 2 * ex16Inv3P),
    Polynomial.X * ex16T3P, Polynomial.X * ex16T4P,
    truncDeg11 (ex16Q14P * ex16Inv3P * ex16Inv4P)]

private lemma ex16YPoly_natDegree (j : Fin 5) : (ex16YPoly j).natDegree ≤ 11 := by
  fin_cases j
  · exact natDegree_truncDeg11 _
  · exact natDegree_truncDeg11 _
  · change (Polynomial.X * ex16T3P).natDegree ≤ 11
    have h1 : (1 : Polynomial (MvPolynomial (Fin 2) ℚ)).natDegree ≤ 1 := by simp
    have h2 : (Polynomial.C (X 0 : MvPolynomial (Fin 2) ℚ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h3 : ex16T3P.natDegree ≤ 1 := by
      rw [ex16T3P]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add Polynomial.natDegree_X_le h3 |>.trans (by norm_num))
  · change (Polynomial.X * ex16T4P).natDegree ≤ 11
    have h1 : (1 : Polynomial (MvPolynomial (Fin 2) ℚ)).natDegree ≤ 2 := by simp
    have h2 :
        (Polynomial.C (X 1 : MvPolynomial (Fin 2) ℚ) * Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    have h3 : ex16T4P.natDegree ≤ 2 := by
      rw [ex16T4P]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add Polynomial.natDegree_X_le h3 |>.trans (by norm_num))
  · exact natDegree_truncDeg11 _

private lemma ex16T3P_inv : Polynomial.X ^ 12 ∣ ex16T3P * ex16Inv3P - 1 := by
  have h1 := mul_neg_geom_sum
    (-(Polynomial.C (X 0 : MvPolynomial (Fin 2) ℚ)) * Polynomial.X) 12
  rw [show (1 - (-(Polynomial.C (X 0 : MvPolynomial (Fin 2) ℚ)) * Polynomial.X) :
      Polynomial (MvPolynomial (Fin 2) ℚ)) = ex16T3P by simp [ex16T3P]] at h1
  rw [ex16Inv3P, h1, mul_pow,
    show (1 - (-(Polynomial.C (X 0 : MvPolynomial (Fin 2) ℚ))) ^ 12 * Polynomial.X ^ 12 - 1 :
      Polynomial (MvPolynomial (Fin 2) ℚ)) =
      -((-(Polynomial.C (X 0 : MvPolynomial (Fin 2) ℚ))) ^ 12) * Polynomial.X ^ 12 by ring]
  exact dvd_mul_left _ _

private lemma ex16T4P_inv1 : Polynomial.X ^ 12 ∣ ex16T4P * ex16Inv4P - 1 := by
  have h1 := mul_neg_geom_sum (1 - ex16T4P) 6
  rw [show (1 - (1 - ex16T4P) : Polynomial (MvPolynomial (Fin 2) ℚ)) =
    ex16T4P by ring] at h1
  rw [ex16Inv4P, h1]
  have hfac : 1 - ex16T4P =
      (-(Polynomial.C (X 1 : MvPolynomial (Fin 2) ℚ))) * Polynomial.X ^ 2 := by
    rw [ex16T4P]; ring
  rw [hfac, mul_pow, ← pow_mul, show 2 * 6 = 12 by norm_num]
  exact ⟨-((-(Polynomial.C (X 1 : MvPolynomial (Fin 2) ℚ))) ^ 6), by ring⟩

private lemma ex16T4P_inv : Polynomial.X ^ 12 ∣ ex16T4P ^ 2 * ex16Inv4SqP - 1 := by
  have h1 := mul_neg_geom_sum (1 - ex16T4P ^ 2) 6
  rw [show (1 - (1 - ex16T4P ^ 2) : Polynomial (MvPolynomial (Fin 2) ℚ)) =
    ex16T4P ^ 2 by ring] at h1
  rw [ex16Inv4SqP, h1]
  have hfac : 1 - ex16T4P ^ 2 = -(Polynomial.C (X 1 : MvPolynomial (Fin 2) ℚ) *
      (2 + Polynomial.C (X 1 : MvPolynomial (Fin 2) ℚ) * Polynomial.X ^ 2)) *
      Polynomial.X ^ 2 := by
    rw [ex16T4P]; ring
  rw [hfac, mul_pow, ← pow_mul, show 2 * 6 = 12 by norm_num]
  exact ⟨-((-(Polynomial.C (X 1 : MvPolynomial (Fin 2) ℚ) *
    (2 + Polynomial.C (X 1 : MvPolynomial (Fin 2) ℚ) * Polynomial.X ^ 2))) ^ 6), by ring⟩

private lemma ex16_four_mul_q14P :
    (4 : Polynomial (MvPolynomial (Fin 2) ℚ)) * ex16Q14P = 1 := by
  rw [ex16Q14P, show (4 : Polynomial (MvPolynomial (Fin 2) ℚ)) =
      Polynomial.C (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) 4) from
    (map_ofNat ((Polynomial.C : MvPolynomial (Fin 2) ℚ →+* _).comp
      (algebraMap ℚ (MvPolynomial (Fin 2) ℚ))) 4).symm,
    ← Polynomial.C_mul, ← map_mul]
  norm_num

private lemma ex16_f₁₀_ker {C₁₆ : Type} [CommRing C₁₆]
    [Algebra (ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12}) C₁₆]
    (toC0 : MvPolynomial (Fin 2) ℚ →+* C₁₆) :
    let I_A : Ideal ex10LocalRing := Ideal.span {ex10LocalX2 ^ 12}
    let Ā := ex10LocalRing ⧸ I_A
    let mkĀ : ex10LocalRing →+* Ā := Ideal.Quotient.mk I_A
    let toCPoly : Polynomial (MvPolynomial (Fin 2) ℚ) →+* C₁₆ :=
      Polynomial.eval₂RingHom toC0 (algebraMap Ā C₁₆ (mkĀ ex10LocalX2))
    ∀ p ∈ ex10B₁Ideal.map (MvPolynomial.map mkĀ),
      (aeval (fun j ↦ toCPoly (ex16YPoly j)) : MvPolynomial (Fin 5) Ā →ₐ[Ā] C₁₆) p = 0 := by
  intro I_A Ā mkĀ toCPoly
  let f₁₀ : MvPolynomial (Fin 5) Ā →ₐ[Ā] C₁₆ := aeval fun j ↦ toCPoly (ex16YPoly j)
  have hle : ex10B₁Ideal.map (MvPolynomial.map mkĀ) ≤ RingHom.ker f₁₀.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    have hb1 : ex10B₁Ideal = Ideal.span {X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1,
        X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2,
        -C (ex10LocalX2 ^ 2) + (4 * X 2 * X 3) * X 4} := rfl
    rw [hb1, Ideal.span_le]
    let x₂C : C₁₆ := algebraMap Ā C₁₆ (mkĀ ex10LocalX2)
    have hx₂C12 : x₂C ^ 12 = 0 := by
      dsimp only [x₂C]
      rw [← map_pow, ← map_pow,
        show mkĀ (ex10LocalX2 ^ 12) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
        map_zero]
    have ht3 : toCPoly ex16T3P * toCPoly ex16Inv3P = 1 := by
      rw [← sub_eq_zero, ← map_one toCPoly, ← map_mul, ← map_sub]
      exact eval₂_eq_zero_of_X_pow12_dvd toC0 hx₂C12 ex16T3P_inv
    have ht4_1 : toCPoly ex16T4P * toCPoly ex16Inv4P = 1 := by
      rw [← sub_eq_zero, ← map_one toCPoly, ← map_mul, ← map_sub]
      exact eval₂_eq_zero_of_X_pow12_dvd toC0 hx₂C12 ex16T4P_inv1
    have ht4_2 : toCPoly ex16T4P ^ 2 * toCPoly ex16Inv4SqP = 1 := by
      rw [← sub_eq_zero, ← map_one toCPoly, ← map_pow, ← map_mul, ← map_sub]
      exact eval₂_eq_zero_of_X_pow12_dvd toC0 hx₂C12 ex16T4P_inv
    have h4q : (4 : C₁₆) * toCPoly ex16Q14P = 1 := by
      rw [← map_ofNat toCPoly 4, ← map_mul, ex16_four_mul_q14P, map_one]
    have hy0 : toCPoly (ex16YPoly 0) = toCPoly ex16T3P ^ 3 * toCPoly ex16Inv4SqP := by
      rw [eq_comm, ← sub_eq_zero, ← map_pow, ← map_mul, ← map_sub]
      exact eval₂_eq_zero_of_X_pow12_dvd toC0 hx₂C12 (x_pow_12_dvd_sub_truncDeg11 _)
    have hy1 : toCPoly (ex16YPoly 1) = toCPoly ex16T4P ^ 2 * toCPoly ex16Inv3P := by
      rw [eq_comm, ← sub_eq_zero, ← map_pow, ← map_mul, ← map_sub]
      exact eval₂_eq_zero_of_X_pow12_dvd toC0 hx₂C12 (x_pow_12_dvd_sub_truncDeg11 _)
    have hy2 : toCPoly (ex16YPoly 2) = x₂C * toCPoly ex16T3P := by
      change toCPoly (Polynomial.X * ex16T3P) = _
      rw [map_mul, show toCPoly Polynomial.X = x₂C by simp [toCPoly, x₂C]]
    have hy3 : toCPoly (ex16YPoly 3) = x₂C * toCPoly ex16T4P := by
      change toCPoly (Polynomial.X * ex16T4P) = _
      rw [map_mul, show toCPoly Polynomial.X = x₂C by simp [toCPoly, x₂C]]
    have hy4 : toCPoly (ex16YPoly 4) =
        toCPoly ex16Q14P * toCPoly ex16Inv3P * toCPoly ex16Inv4P := by
      rw [eq_comm, ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
      exact eval₂_eq_zero_of_X_pow12_dvd toC0 hx₂C12 (x_pow_12_dvd_sub_truncDeg11 _)
    rintro q (rfl | rfl | rfl)
    · change f₁₀ (MvPolynomial.map mkĀ (X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1)) = 0
      simp only [map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, f₁₀,
        aeval_C, aeval_X, hy0, hy1, hy2]
      calc (x₂C * toCPoly ex16T3P) ^ 2 -
            x₂C ^ 2 * (toCPoly ex16T3P ^ 3 * toCPoly ex16Inv4SqP) *
              (toCPoly ex16T4P ^ 2 * toCPoly ex16Inv3P)
          = x₂C ^ 2 * toCPoly ex16T3P ^ 2 *
              (1 - (toCPoly ex16T3P * toCPoly ex16Inv3P) *
                (toCPoly ex16T4P ^ 2 * toCPoly ex16Inv4SqP)) := by ring
        _ = 0 := by rw [ht3, ht4_2]; ring
    · change f₁₀ (MvPolynomial.map mkĀ (X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2)) = 0
      simp only [map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, f₁₀,
        aeval_C, aeval_X, hy1, hy2, hy3]
      change (x₂C * toCPoly ex16T4P) ^ 2 -
          x₂C * (toCPoly ex16T4P ^ 2 * toCPoly ex16Inv3P) * (x₂C * toCPoly ex16T3P) = 0
      calc (x₂C * toCPoly ex16T4P) ^ 2 -
            x₂C * (toCPoly ex16T4P ^ 2 * toCPoly ex16Inv3P) * (x₂C * toCPoly ex16T3P)
          = x₂C ^ 2 * toCPoly ex16T4P ^ 2 *
              (1 - toCPoly ex16T3P * toCPoly ex16Inv3P) := by ring
        _ = 0 := by rw [ht3]; ring
    · change f₁₀ (MvPolynomial.map mkĀ (-C (ex10LocalX2 ^ 2) + (4 * X 2 * X 3) * X 4)) = 0
      simp only [map_add, map_neg, map_mul, map_pow, map_ofNat, MvPolynomial.map_C,
        MvPolynomial.map_X, f₁₀, aeval_C, aeval_X, hy2, hy3, hy4]
      calc -x₂C ^ 2 + 4 * (x₂C * toCPoly ex16T3P) * (x₂C * toCPoly ex16T4P) *
            (toCPoly ex16Q14P * toCPoly ex16Inv3P * toCPoly ex16Inv4P)
          = x₂C ^ 2 * (-1 + (4 * toCPoly ex16Q14P) *
              (toCPoly ex16T3P * toCPoly ex16Inv3P) *
              (toCPoly ex16T4P * toCPoly ex16Inv4P)) := by ring
        _ = 0 := by rw [h4q, ht3, ht4_1]; ring
  exact fun p hp ↦ hle hp

private lemma ex16_toAPoly_mem_of_X_pow12_dvd
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (toA0 : MvPolynomial (Fin 2) ℚ →+* A') {q : Polynomial (MvPolynomial (Fin 2) ℚ)}
    (hq : Polynomial.X ^ 12 ∣ q) :
    Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) q ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)} := by
  rw [map_pow]
  exact eval₂_mem_span_X_pow12 toA0 (algebraMap ex10LocalRing A' ex10LocalX2) q hq

private lemma ex16_toAPoly_t3p
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A'] (a₁_img a₂_img : A') :
    Polynomial.eval₂RingHom
        (eval₂Hom ((algebraMap ex10LocalRing A').comp (algebraMap ℚ ex10LocalRing))
          ![a₁_img, a₂_img])
        (algebraMap ex10LocalRing A' ex10LocalX2) ex16T3P =
      1 + a₁_img * algebraMap ex10LocalRing A' ex10LocalX2 := by
  rw [ex16T3P]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, eval₂Hom_X',
    Matrix.cons_val_zero]

private lemma ex16_toAPoly_t4p
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A'] (a₁_img a₂_img : A') :
    Polynomial.eval₂RingHom
        (eval₂Hom ((algebraMap ex10LocalRing A').comp (algebraMap ℚ ex10LocalRing))
          ![a₁_img, a₂_img])
        (algebraMap ex10LocalRing A' ex10LocalX2) ex16T4P =
      1 + a₂_img * algebraMap ex10LocalRing A' ex10LocalX2 ^ 2 := by
  rw [ex16T4P]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow,
    eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero]

private lemma ex16_inv3_sub_toAPoly_mem
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (u₃ : A'ˣ) (toA0 : MvPolynomial (Fin 2) ℚ →+* A')
    (hu3A : (u₃ : A') -
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) ex16T3P ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) :
    (↑(u₃⁻¹) : A') -
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) ex16Inv3P ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)} := by
  set J' : Ideal A' := Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}
  set toAPoly := Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2)
  have hid : (↑(u₃⁻¹) : A') - toAPoly ex16Inv3P =
      -(↑(u₃⁻¹) : A') * (((u₃ : A') - toAPoly ex16T3P) * toAPoly ex16Inv3P +
        toAPoly (ex16T3P * ex16Inv3P - 1)) := by
    rw [map_sub, map_mul, map_one]
    calc (↑(u₃⁻¹) : A') - toAPoly ex16Inv3P
        = (↑(u₃⁻¹) : A') * (1 - (u₃ : A') * toAPoly ex16Inv3P) := by
          rw [mul_sub, mul_one, ← mul_assoc, u₃.inv_mul, one_mul]
      _ = -(↑(u₃⁻¹) : A') * (((u₃ : A') - toAPoly ex16T3P) * toAPoly ex16Inv3P +
            (toAPoly ex16T3P * toAPoly ex16Inv3P - 1)) := by ring
  rw [hid]
  exact J'.mul_mem_left _ (J'.add_mem (J'.mul_mem_right _ hu3A)
    (ex16_toAPoly_mem_of_X_pow12_dvd toA0 ex16T3P_inv))

private lemma ex16_inv4sq_sub_toAPoly_mem
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (u₄ : A'ˣ) (toA0 : MvPolynomial (Fin 2) ℚ →+* A')
    (hu4A : (u₄ : A') -
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) ex16T4P ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) :
    (↑(u₄⁻¹) : A') ^ 2 -
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) ex16Inv4SqP ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)} := by
  set J' : Ideal A' := Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}
  set toAPoly := Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2)
  have hid : (↑(u₄⁻¹) : A') ^ 2 - toAPoly ex16Inv4SqP =
      -(↑(u₄⁻¹) : A') ^ 2 *
        ((((u₄ : A') - toAPoly ex16T4P) * ((u₄ : A') + toAPoly ex16T4P)) *
          toAPoly ex16Inv4SqP + toAPoly (ex16T4P ^ 2 * ex16Inv4SqP - 1)) := by
    rw [map_sub, map_mul, map_pow, map_one]
    calc (↑(u₄⁻¹) : A') ^ 2 - toAPoly ex16Inv4SqP
        = (↑(u₄⁻¹) : A') ^ 2 * (1 - (u₄ : A') ^ 2 * toAPoly ex16Inv4SqP) := by
          rw [mul_sub, mul_one, ← mul_assoc, ← mul_pow, u₄.inv_mul, one_pow, one_mul]
      _ = -(↑(u₄⁻¹) : A') ^ 2 *
            ((((u₄ : A') - toAPoly ex16T4P) * ((u₄ : A') + toAPoly ex16T4P)) *
              toAPoly ex16Inv4SqP + (toAPoly ex16T4P ^ 2 * toAPoly ex16Inv4SqP - 1)) := by
          ring
  rw [hid]
  exact J'.mul_mem_left _ (J'.add_mem (J'.mul_mem_right _ (J'.mul_mem_right _ hu4A))
    (ex16_toAPoly_mem_of_X_pow12_dvd toA0 ex16T4P_inv))

private lemma ex16_v1_sub_toAPoly_mem_four
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (u₃ u₄ : A'ˣ) (toA0 : MvPolynomial (Fin 2) ℚ →+* A')
    (hu3A : (u₃ : A') -
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) ex16T3P ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
    (hu4A : (u₄ : A') -
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) ex16T4P ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) :
    ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4)) -
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2) (ex16YPoly 4) ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)} := by
  set J' : Ideal A' := Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}
  set toAPoly := Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2)
  have hy5_prod := ex10V₁_Y5 u₃ u₄
  rw [ex10V₁_mk, aeval_X] at hy5_prod
  set y5A : A' := (↑((Units.map (algebraMap ex10LocalRing A').toMonoidHom
      ex10Local_isUnit_four.unit)⁻¹) : A') * (↑(u₃⁻¹) : A') * (↑(u₄⁻¹) : A')
  change 4 * (u₃ : A') * (u₄ : A') * y5A = 1 at hy5_prod
  have h4q14_A : (4 : A') * toAPoly ex16Q14P = 1 := by
    rw [← map_ofNat toAPoly 4, ← map_mul, ex16_four_mul_q14P, map_one]
  have htrunc : toAPoly (ex16Q14P * ex16Inv3P * ex16Inv4P) -
      toAPoly (ex16YPoly 4) ∈ J' := by
    rw [← map_sub]
    exact ex16_toAPoly_mem_of_X_pow12_dvd toA0 (x_pow_12_dvd_sub_truncDeg11 _)
  have hmain : y5A - toAPoly (ex16Q14P * ex16Inv3P * ex16Inv4P) ∈ J' := by
    have h1 : y5A * (4 * (u₃ : A') * (u₄ : A')) = 1 := by linear_combination hy5_prod
    have h2 : 4 * (u₃ : A') * (u₄ : A') * toAPoly (ex16Q14P * ex16Inv3P * ex16Inv4P) =
        (u₃ : A') * (u₄ : A') * toAPoly ex16Inv3P * toAPoly ex16Inv4P := by
      rw [map_mul, map_mul]
      linear_combination
        ((u₃ : A') * (u₄ : A') * toAPoly ex16Inv3P * toAPoly ex16Inv4P) * h4q14_A
    have h3 : y5A - toAPoly (ex16Q14P * ex16Inv3P * ex16Inv4P) =
        y5A * (-((u₃ : A') - toAPoly ex16T3P) * (u₄ : A') * toAPoly ex16Inv3P *
            toAPoly ex16Inv4P -
          toAPoly ex16T3P * ((u₄ : A') - toAPoly ex16T4P) * toAPoly ex16Inv3P *
            toAPoly ex16Inv4P -
          toAPoly (ex16T3P * ex16Inv3P - 1) * toAPoly (ex16T4P * ex16Inv4P) -
          toAPoly (ex16T4P * ex16Inv4P - 1)) := by
      have hsub : y5A - y5A * ((u₃ : A') * (u₄ : A') * toAPoly ex16Inv3P *
            toAPoly ex16Inv4P) =
          y5A * (-((u₃ : A') - toAPoly ex16T3P) * (u₄ : A') * toAPoly ex16Inv3P *
              toAPoly ex16Inv4P -
            toAPoly ex16T3P * ((u₄ : A') - toAPoly ex16T4P) * toAPoly ex16Inv3P *
              toAPoly ex16Inv4P -
            toAPoly (ex16T3P * ex16Inv3P - 1) * toAPoly (ex16T4P * ex16Inv4P) -
            toAPoly (ex16T4P * ex16Inv4P - 1)) := by
        rw [map_sub, map_sub, map_mul, map_mul, map_one]; ring
      linear_combination hsub + toAPoly (ex16Q14P * ex16Inv3P * ex16Inv4P) * h1 - y5A * h2
    rw [h3]
    exact J'.mul_mem_left _ (J'.sub_mem (J'.sub_mem (J'.sub_mem
        (J'.mul_mem_right _ (J'.mul_mem_right _ (J'.mul_mem_right _ (J'.neg_mem hu3A))))
        (J'.mul_mem_right _ (J'.mul_mem_right _ (J'.mul_mem_left _ hu4A))))
      (J'.mul_mem_right _ (ex16_toAPoly_mem_of_X_pow12_dvd toA0 ex16T3P_inv)))
      (ex16_toAPoly_mem_of_X_pow12_dvd toA0 ex16T4P_inv1))
  rw [ex10V₁_mk, aeval_X]
  change y5A - toAPoly (ex16YPoly 4) ∈ J'
  rw [← sub_add_sub_cancel y5A (toAPoly (ex16Q14P * ex16Inv3P * ex16Inv4P)) (toAPoly (ex16YPoly 4))]
  exact J'.add_mem hmain htrunc

private lemma ex16_v1_sub_toAPoly_mem
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (u₃ u₄ : A'ˣ) (a₁_img a₂_img : A')
    (hu₃_mod : (u₃ : A') - (1 + a₁_img * algebraMap ex10LocalRing A' ex10LocalX2) ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
    (hu₄_mod : (u₄ : A') - (1 + a₂_img * algebraMap ex10LocalRing A' ex10LocalX2 ^ 2) ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
    (j : Fin 5) :
    let toA0 : MvPolynomial (Fin 2) ℚ →+* A' :=
      eval₂Hom ((algebraMap ex10LocalRing A').comp (algebraMap ℚ ex10LocalRing))
        ![a₁_img, a₂_img]
    let toAPoly : Polynomial (MvPolynomial (Fin 2) ℚ) →+* A' :=
      Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2)
    ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X j)) - toAPoly (ex16YPoly j) ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)} := by
  intro toA0 toAPoly
  let J' : Ideal A' := Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}
  have hu3A : (u₃ : A') - toAPoly ex16T3P ∈ J' := by
    rw [ex16_toAPoly_t3p]; exact hu₃_mod
  have hu4A : (u₄ : A') - toAPoly ex16T4P ∈ J' := by
    rw [ex16_toAPoly_t4p]; exact hu₄_mod
  fin_cases j
  · rw [ex10V₁_mk, aeval_X]
    have htrunc : toAPoly (ex16T3P ^ 3 * ex16Inv4SqP) - toAPoly (ex16YPoly 0) ∈ J' := by
      rw [← map_sub]
      exact ex16_toAPoly_mem_of_X_pow12_dvd toA0 (x_pow_12_dvd_sub_truncDeg11 _)
    have hmain :
        (u₃ : A') ^ 3 * (↑(u₄⁻¹) : A') ^ 2 - toAPoly (ex16T3P ^ 3 * ex16Inv4SqP) ∈ J' := by
      rw [show (u₃ : A') ^ 3 * (↑(u₄⁻¹) : A') ^ 2 - toAPoly (ex16T3P ^ 3 * ex16Inv4SqP) =
          ((u₃ : A') - toAPoly ex16T3P) * ((u₃ : A') ^ 2 + (u₃ : A') * toAPoly ex16T3P +
            toAPoly ex16T3P ^ 2) * (↑(u₄⁻¹) : A') ^ 2 +
            toAPoly ex16T3P ^ 3 * ((↑(u₄⁻¹) : A') ^ 2 - toAPoly ex16Inv4SqP) by
        simp only [map_mul, map_pow]; ring]
      exact J'.add_mem (J'.mul_mem_right _ (J'.mul_mem_right _ hu3A))
        (J'.mul_mem_left _ (ex16_inv4sq_sub_toAPoly_mem u₄ toA0 hu4A))
    have hsum := J'.add_mem hmain htrunc
    rw [sub_add_sub_cancel] at hsum
    exact hsum
  · rw [ex10V₁_mk, aeval_X]
    have htrunc : toAPoly (ex16T4P ^ 2 * ex16Inv3P) - toAPoly (ex16YPoly 1) ∈ J' := by
      rw [← map_sub]
      exact ex16_toAPoly_mem_of_X_pow12_dvd toA0 (x_pow_12_dvd_sub_truncDeg11 _)
    have hmain : (u₄ : A') ^ 2 * (↑(u₃⁻¹) : A') - toAPoly (ex16T4P ^ 2 * ex16Inv3P) ∈ J' := by
      rw [show (u₄ : A') ^ 2 * (↑(u₃⁻¹) : A') - toAPoly (ex16T4P ^ 2 * ex16Inv3P) =
          ((u₄ : A') - toAPoly ex16T4P) * ((u₄ : A') + toAPoly ex16T4P) * (↑(u₃⁻¹) : A') +
            toAPoly ex16T4P ^ 2 * ((↑(u₃⁻¹) : A') - toAPoly ex16Inv3P) by
        simp only [map_mul, map_pow]; ring]
      exact J'.add_mem (J'.mul_mem_right _ (J'.mul_mem_right _ hu4A))
        (J'.mul_mem_left _ (ex16_inv3_sub_toAPoly_mem u₃ toA0 hu3A))
    have hsum := J'.add_mem hmain htrunc
    rw [sub_add_sub_cancel] at hsum
    exact hsum
  · rw [ex10V₁_mk, aeval_X]
    change algebraMap ex10LocalRing A' ex10LocalX2 * (u₃ : A') -
      toAPoly (Polynomial.X * ex16T3P) ∈ J'
    rw [map_mul, show toAPoly Polynomial.X = algebraMap ex10LocalRing A' ex10LocalX2 by
      simp [toAPoly], ← mul_sub]
    exact J'.mul_mem_left _ hu3A
  · rw [ex10V₁_mk, aeval_X]
    change algebraMap ex10LocalRing A' ex10LocalX2 * (u₄ : A') -
      toAPoly (Polynomial.X * ex16T4P) ∈ J'
    rw [map_mul, show toAPoly Polynomial.X = algebraMap ex10LocalRing A' ex10LocalX2 by
      simp [toAPoly], ← mul_sub]
    exact J'.mul_mem_left _ hu4A
  · exact ex16_v1_sub_toAPoly_mem_four u₃ u₄ toA0 hu3A hu4A

private lemma ex16_algHom_eval₂_eq
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (a₁_img a₂_img : A')
    [Algebra (ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12})
      (A' ⧸ Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})]
    (halg : ∀ a : ex10LocalRing,
      algebraMap (ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12})
        (A' ⧸ Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
        (Ideal.Quotient.mk _ a) =
        Ideal.Quotient.mk _ (algebraMap ex10LocalRing A' a))
    {C₁₆ : Type} [CommRing C₁₆]
    [Algebra (ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12}) C₁₆]
    (w_bar : C₁₆ →ₐ[ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12}]
      (A' ⧸ Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}))
    (toC0 : MvPolynomial (Fin 2) ℚ →+* C₁₆)
    (hc : ∀ r : ℚ, toC0 (C r) =
      algebraMap (ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12}) C₁₆
        (Ideal.Quotient.mk (Ideal.span {ex10LocalX2 ^ 12}) (algebraMap ℚ ex10LocalRing r)))
    (hx0 : w_bar (toC0 (X 0)) =
      Ideal.Quotient.mk (Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) a₁_img)
    (hx1 : w_bar (toC0 (X 1)) =
      Ideal.Quotient.mk (Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) a₂_img)
    (q : Polynomial (MvPolynomial (Fin 2) ℚ)) :
    w_bar (Polynomial.eval₂RingHom toC0
      (algebraMap (ex10LocalRing ⧸ Ideal.span {ex10LocalX2 ^ 12}) C₁₆
        (Ideal.Quotient.mk (Ideal.span {ex10LocalX2 ^ 12}) ex10LocalX2)) q) =
      Ideal.Quotient.mk (Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
        (Polynomial.eval₂RingHom
          (eval₂Hom ((algebraMap ex10LocalRing A').comp (algebraMap ℚ ex10LocalRing))
            ![a₁_img, a₂_img])
          (algebraMap ex10LocalRing A' ex10LocalX2) q) := by
  let I_A : Ideal ex10LocalRing := Ideal.span {ex10LocalX2 ^ 12}
  let mkĀ : ex10LocalRing →+* (ex10LocalRing ⧸ I_A) := Ideal.Quotient.mk I_A
  let mkĀ' := Ideal.Quotient.mk (Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
  let toA0 : MvPolynomial (Fin 2) ℚ →+* A' :=
    eval₂Hom ((algebraMap ex10LocalRing A').comp (algebraMap ℚ ex10LocalRing)) ![a₁_img, a₂_img]
  have hw_toC0 : w_bar.toRingHom.comp toC0 = mkĀ'.comp toA0 := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun k ↦ ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc, toA0,
        eval₂Hom_C, w_bar.commutes]
      exact halg _
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toA0,
        eval₂Hom_X']
      fin_cases k
      · exact hx0
      · exact hx1
  have hcomp : w_bar.toRingHom.comp
        (Polynomial.eval₂RingHom toC0 (algebraMap _ C₁₆ (mkĀ ex10LocalX2))) =
      mkĀ'.comp (Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2)) := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · refine RingHom.ext fun r ↦ ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact RingHom.congr_fun hw_toC0 r
    · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, w_bar.commutes]
      exact halg _
  exact RingHom.congr_fun hcomp q

private lemma sec3BarRenameLift_ker {A : Type*} [CommRing A] (I_A : Ideal A) {n m : ℕ}
    (σ : Fin n → Fin m) (I : Ideal (MvPolynomial (Fin n) A))
    (J : Ideal (MvPolynomial (Fin m) A)) (hIJ : I ≤ J.comap (rename σ)) :
    let Ā := A ⧸ I_A
    let mkĀ := Ideal.Quotient.mk I_A
    ∀ p ∈ I.map (MvPolynomial.map mkĀ),
      ((Ideal.Quotient.mkₐ Ā (J.map (MvPolynomial.map mkĀ))).comp (rename σ)) p = 0 := by
  intro Ā mkĀ p hp
  have hle : I.map (MvPolynomial.map mkĀ) ≤ RingHom.ker
      ((Ideal.Quotient.mkₐ Ā (J.map (MvPolynomial.map mkĀ))).comp (rename σ)).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]; intro q hq
    change Ideal.Quotient.mk (J.map (MvPolynomial.map mkĀ))
        (rename σ (MvPolynomial.map mkĀ q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hcomm : rename σ (MvPolynomial.map mkĀ q) = MvPolynomial.map mkĀ (rename σ q) := by
      clear hq
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add _ _ ha hb => simp [map_add, ha, hb]
      | mul_X _ j ha => simp [ha]
    rw [hcomm]
    exact Ideal.mem_map_of_mem _ (hIJ hq)
  exact hle hp

private lemma ex10RelIdealB_le_comap_ex10B₁Ideal :
    ex10RelIdealB ≤ ex10B₁Ideal.comap (rename Fin.castSucc) := by
  have hrb : ex10RelIdealB = Ideal.span {X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1,
      X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2} := rfl
  rw [hrb, Ideal.span_le]
  rintro s (rfl | rfl)
  · change rename Fin.castSucc (X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1) ∈ ex10B₁Ideal
    rw [map_sub, map_mul, map_mul, map_pow, rename_X, rename_C, rename_X, rename_X]
    exact Ideal.subset_span (Or.inl rfl)
  · change rename Fin.castSucc (X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2) ∈ ex10B₁Ideal
    rw [map_sub, map_mul, map_mul, map_pow, rename_X, rename_C, rename_X, rename_X]
    exact Ideal.subset_span (Or.inr (Or.inl rfl))

private lemma ex16_v1_eq_bv_X {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (u₃ u₄ : A'ˣ) (j : Fin 4) :
    ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X j.castSucc)) =
      ex10BV u₃ u₄ (Ideal.Quotient.mk ex10RelIdealB (X j)) := by
  rw [ex10V₁_mk, ex10BV_mk]
  fin_cases j <;> simp

/-- Section 3 smooth factorization for `ex 16` (`main.tex:493-519`): constructs polynomial
approximations `y'₁..y'₅` of degree `≤ 11` in `x₂` with coefficients in `ℚ[a₁, a₂]`, proves
`C₁₆ = Ā₁₆[a₁..a₄] ≃ₐ[Ā₁₆] Ā₁₆ ⊗[A] D₁₆` is standard smooth, and factors both `(ex10BV u₃ u₄)_bar`
and `(ex10V₁ u₃ u₄)_bar` through `C₁₆` for any units `u₃, u₄` congruent to `1 + a₁ x₂, 1 + a₂ x₂²`
modulo `x₂¹²`. -/
theorem ex16_factorization
    {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (u₃ u₄ : A'ˣ) (a₁_img a₂_img : A')
    (hu₃_mod : (u₃ : A') - (1 + a₁_img * algebraMap ex10LocalRing A' ex10LocalX2) ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
    (hu₄_mod : (u₄ : A') - (1 + a₂_img * algebraMap ex10LocalRing A' ex10LocalX2 ^ 2) ∈
      Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) :
    let I_A : Ideal ex10LocalRing := Ideal.span {ex10LocalX2 ^ 12}
    let Ā := ex10LocalRing ⧸ I_A
    let mkĀ : ex10LocalRing →+* Ā := Ideal.Quotient.mk I_A
    let Ā' := A' ⧸ Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}
    let mkĀ' : A' →+* Ā' :=
      Ideal.Quotient.mk (Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
    let φĀ : Ā →+* Ā' := Ideal.Quotient.lift I_A (mkĀ'.comp (algebraMap _ _)) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkĀ' (algebraMap _ _ (ex10LocalX2 ^ 12 * r)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let _ : Algebra Ā Ā' := φĀ.toAlgebra
    let B_bar := MvPolynomial (Fin 4) Ā ⧸ ex10RelIdealB.map (MvPolynomial.map mkĀ)
    let B₁_bar := MvPolynomial (Fin 5) Ā ⧸ ex10B₁Ideal.map (MvPolynomial.map mkĀ)
    let D₁₆ := MvPolynomial (Fin 4) ex10LocalRing ⧸
      (⊥ : Ideal (MvPolynomial (Fin 4) ex10LocalRing))
    let C₁₆ := MvPolynomial (Fin 4) Ā ⧸
      (⊥ : Ideal (MvPolynomial (Fin 4) ex10LocalRing)).map (MvPolynomial.map mkĀ)
    let v_bar : B_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
      (aeval fun j ↦ mkĀ' (ex10BV u₃ u₄ (Ideal.Quotient.mk ex10RelIdealB (X j))))
      (sec3BarLift_ker (fun _ ↦ rfl) ex10RelIdealB (ex10BV u₃ u₄))
    let v₁_bar : B₁_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
      (aeval fun j ↦ mkĀ' (ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X j))))
      (sec3BarLift_ker (fun _ ↦ rfl) ex10B₁Ideal (ex10V₁ u₃ u₄))
    let toC0 : MvPolynomial (Fin 2) ℚ →+* C₁₆ :=
      (Ideal.Quotient.mk _).comp
        (eval₂Hom (C.comp (mkĀ.comp (algebraMap ℚ ex10LocalRing))) ![X 0, X 1])
    let toCPoly : Polynomial (MvPolynomial (Fin 2) ℚ) →+* C₁₆ :=
      Polynomial.eval₂RingHom toC0 (algebraMap Ā C₁₆ (mkĀ ex10LocalX2))
    let toA0 : MvPolynomial (Fin 2) ℚ →+* A' :=
      eval₂Hom ((algebraMap ex10LocalRing A').comp (algebraMap ℚ ex10LocalRing))
        ![a₁_img, a₂_img]
    let toAPoly : Polynomial (MvPolynomial (Fin 2) ℚ) →+* A' :=
      Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2)
    Algebra.IsStandardSmooth ex10LocalRing D₁₆ ∧ Algebra.IsStandardSmooth Ā C₁₆ ∧
      Nonempty (C₁₆ ≃ₐ[Ā] (Ā ⊗[ex10LocalRing] D₁₆)) ∧
      ∃ (y_poly : Fin 5 → Polynomial (MvPolynomial (Fin 2) ℚ))
        (f : B_bar →ₐ[Ā] C₁₆) (f₁ : B₁_bar →ₐ[Ā] C₁₆) (w_bar : C₁₆ →ₐ[Ā] Ā'),
        (∀ j : Fin 5, (y_poly j).natDegree ≤ 11) ∧
          (∀ j : Fin 5,
            f₁ (Ideal.Quotient.mk (ex10B₁Ideal.map (MvPolynomial.map mkĀ)) (X j)) =
              toCPoly (y_poly j)) ∧
          (∀ j : Fin 4,
            f (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X j)) =
              toCPoly (y_poly j.castSucc)) ∧
          (∀ j : Fin 5,
            ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X j)) - toAPoly (y_poly j) ∈
              Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) ∧
          w_bar.comp f = v_bar ∧ w_bar.comp f₁ = v₁_bar := by
  intro I_A Ā mkĀ Ā' mkĀ' φĀ _ B_bar B₁_bar D₁₆ C₁₆ v_bar v₁_bar toC0 toCPoly toA0 toAPoly
  have hD₁₆ : Algebra.IsStandardSmooth ex10LocalRing D₁₆ :=
    Algebra.IsStandardSmooth.of_algEquiv (R := ex10LocalRing)
      (quotientBotAlgEquiv ex10LocalRing).symm
  have hC₁₆ : Algebra.IsStandardSmooth Ā C₁₆ :=
    sec3QuotBarEquiv_isStandardSmooth I_A _ hD₁₆
  have hten : Nonempty (C₁₆ ≃ₐ[Ā] (Ā ⊗[ex10LocalRing] D₁₆)) :=
    ⟨sec3QuotBarEquiv I_A _⟩
  let f₁ : B₁_bar →ₐ[Ā] C₁₆ :=
    Ideal.Quotient.liftₐ _ (aeval fun j ↦ toCPoly (ex16YPoly j)) (ex16_f₁₀_ker toC0)
  have hf₁_X : ∀ j : Fin 5,
      f₁ (Ideal.Quotient.mk (ex10B₁Ideal.map (MvPolynomial.map mkĀ)) (X j)) =
        toCPoly (ex16YPoly j) := fun j ↦ by
    change (aeval fun m ↦ toCPoly (ex16YPoly m) : MvPolynomial (Fin 5) Ā →ₐ[Ā] C₁₆) (X j) = _
    simp
  let w₀ : MvPolynomial (Fin 4) Ā →ₐ[Ā] Ā' := aeval ![mkĀ' a₁_img, mkĀ' a₂_img, 0, 0]
  let w_bar : C₁₆ →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _ w₀ fun p hp ↦ by
    rw [Ideal.map_bot, Ideal.mem_bot] at hp; rw [hp, map_zero]
  have hw_bar_poly : ∀ q : Polynomial (MvPolynomial (Fin 2) ℚ),
      w_bar (toCPoly q) = mkĀ' (toAPoly q) :=
    ex16_algHom_eval₂_eq a₁_img a₂_img (fun _ ↦ rfl) w_bar toC0
      (fun r ↦ by dsimp only [toC0]; rw [RingHom.comp_apply, eval₂Hom_C]; rfl)
      (by dsimp only [toC0]; rw [RingHom.comp_apply, eval₂Hom_X']
          change w₀ (X 0) = _; simp [w₀]; rfl)
      (by dsimp only [toC0]; rw [RingHom.comp_apply, eval₂Hom_X']
          change w₀ (X 1) = _; simp [w₀]; rfl)
  have hvw₁_poly : ∀ j : Fin 5,
      ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X j)) - toAPoly (ex16YPoly j) ∈
        Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)} :=
    ex16_v1_sub_toAPoly_mem u₃ u₄ a₁_img a₂_img hu₃_mod hu₄_mod
  have hw₁ : w_bar.comp f₁ = v₁_bar := by
    refine Ideal.Quotient.algHom_ext Ā (MvPolynomial.algHom_ext fun j ↦ ?_)
    change w_bar (f₁ (Ideal.Quotient.mk (ex10B₁Ideal.map (MvPolynomial.map mkĀ)) (X j))) =
      v₁_bar (Ideal.Quotient.mk (ex10B₁Ideal.map (MvPolynomial.map mkĀ)) (X j))
    rw [hf₁_X, hw_bar_poly]
    change mkĀ' (toAPoly (ex16YPoly j)) =
      (aeval fun m ↦ mkĀ' (ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X m))) :
        MvPolynomial (Fin 5) Ā →ₐ[Ā] Ā') (X j)
    rw [aeval_X, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hvw₁_poly j
  let i : B_bar →ₐ[Ā] B₁_bar := Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ Ā _).comp (rename Fin.castSucc))
    (sec3BarRenameLift_ker I_A Fin.castSucc ex10RelIdealB ex10B₁Ideal
      ex10RelIdealB_le_comap_ex10B₁Ideal)
  have hi_X : ∀ j : Fin 4,
      i (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X j)) =
        Ideal.Quotient.mk (ex10B₁Ideal.map (MvPolynomial.map mkĀ)) (X j.castSucc) := fun j ↦ by
    change ((Ideal.Quotient.mkₐ Ā (ex10B₁Ideal.map (MvPolynomial.map mkĀ))).comp
      (rename Fin.castSucc)) (X j) = _
    simp
  have hf_X : ∀ j : Fin 4,
      (f₁.comp i) (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X j)) =
        toCPoly (ex16YPoly j.castSucc) := fun j ↦ by
    change f₁ (i (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X j))) = _
    rw [hi_X j, hf₁_X j.castSucc]
  have hvi : v₁_bar.comp i = v_bar := by
    refine Ideal.Quotient.algHom_ext Ā (MvPolynomial.algHom_ext fun j ↦ ?_)
    have hv1 : ∀ k : Fin 5,
        v₁_bar (Ideal.Quotient.mk (ex10B₁Ideal.map (MvPolynomial.map mkĀ)) (X k)) =
          mkĀ' (ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X k))) := fun k ↦ by
      change (aeval fun m ↦ mkĀ' (ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X m))) :
        MvPolynomial (Fin 5) Ā →ₐ[Ā] Ā') (X k) = _
      rw [aeval_X]
    have hv0 : ∀ k : Fin 4,
        v_bar (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X k)) =
          mkĀ' (ex10BV u₃ u₄ (Ideal.Quotient.mk ex10RelIdealB (X k))) := fun k ↦ by
      change (aeval fun m ↦ mkĀ' (ex10BV u₃ u₄ (Ideal.Quotient.mk ex10RelIdealB (X m))) :
        MvPolynomial (Fin 4) Ā →ₐ[Ā] Ā') (X k) = _
      rw [aeval_X]
    change v₁_bar (i (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X j))) =
      v_bar (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X j))
    rw [hi_X j, hv1, hv0, ex16_v1_eq_bv_X]
  refine ⟨hD₁₆, hC₁₆, hten, ex16YPoly, f₁.comp i, f₁, w_bar,
    ex16YPoly_natDegree, hf₁_X, hf_X, hvw₁_poly, ?_, hw₁⟩
  change (w_bar.comp f₁).comp i = v_bar
  rw [hw₁]
  exact hvi

/-- Concrete intended-domain witness of `ex16_factorization` on
`A' = ℚ(a₁, a₂)⟦x₁, x₂⟧ / (x₁² - x₂³)` (`main.tex:493-519`). -/
theorem ex16_intended_witness :
    let I_A : Ideal ex10LocalRing := Ideal.span {ex10LocalX2 ^ 12}
    let Ā := ex10LocalRing ⧸ I_A
    let mkĀ : ex10LocalRing →+* Ā := Ideal.Quotient.mk I_A
    let B_bar := MvPolynomial (Fin 4) Ā ⧸ ex10RelIdealB.map (MvPolynomial.map mkĀ)
    let B₁_bar := MvPolynomial (Fin 5) Ā ⧸ ex10B₁Ideal.map (MvPolynomial.map mkĀ)
    let D₁₆ := MvPolynomial (Fin 4) ex10LocalRing ⧸
      (⊥ : Ideal (MvPolynomial (Fin 4) ex10LocalRing))
    let C₁₆ := MvPolynomial (Fin 4) Ā ⧸
      (⊥ : Ideal (MvPolynomial (Fin 4) ex10LocalRing)).map (MvPolynomial.map mkĀ)
    Algebra.IsStandardSmooth ex10LocalRing D₁₆ ∧ Algebra.IsStandardSmooth Ā C₁₆ ∧
      Nonempty (C₁₆ ≃ₐ[Ā] (Ā ⊗[ex10LocalRing] D₁₆)) ∧
      let K := ex4BaseField
      let A' := ex10PowerSeriesRing K
      let _ : Algebra ex10LocalRing A' := (ex10LocalToPowerSeries K).toAlgebra
      let I : Ideal (MvPowerSeries (Fin 2) K) :=
        Ideal.span {MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3}
      let x₂ : A' := Ideal.Quotient.mk I (MvPowerSeries.X 1)
      let a₁ : A' := algebraMap K A' (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
      let a₂ : A' := algebraMap K A' (algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
      let Ā' := A' ⧸ Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}
      let mkĀ' : A' →+* Ā' :=
        Ideal.Quotient.mk (Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)})
      let φĀ : Ā →+* Ā' := Ideal.Quotient.lift I_A (mkĀ'.comp (algebraMap _ _)) fun a ha ↦ by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        change mkĀ' (algebraMap _ _ (ex10LocalX2 ^ 12 * r)) = 0
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      let _ : Algebra Ā Ā' := φĀ.toAlgebra
      let toC0 : MvPolynomial (Fin 2) ℚ →+* C₁₆ :=
        (Ideal.Quotient.mk _).comp
          (eval₂Hom (C.comp (mkĀ.comp (algebraMap ℚ ex10LocalRing))) ![X 0, X 1])
      let toCPoly : Polynomial (MvPolynomial (Fin 2) ℚ) →+* C₁₆ :=
        Polynomial.eval₂RingHom toC0 (algebraMap Ā C₁₆ (mkĀ ex10LocalX2))
      let toA0 : MvPolynomial (Fin 2) ℚ →+* A' :=
        eval₂Hom ((algebraMap ex10LocalRing A').comp (algebraMap ℚ ex10LocalRing)) ![a₁, a₂]
      let toAPoly : Polynomial (MvPolynomial (Fin 2) ℚ) →+* A' :=
        Polynomial.eval₂RingHom toA0 (algebraMap ex10LocalRing A' ex10LocalX2)
      ∃ (u₃ u₄ : A'ˣ), (u₃ : A') = 1 + a₁ * x₂ ∧ (u₄ : A') = 1 + a₂ * x₂ ^ 2 ∧
        let v_bar : B_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
          (aeval fun j ↦ mkĀ' (ex10BV u₃ u₄ (Ideal.Quotient.mk ex10RelIdealB (X j))))
          (sec3BarLift_ker (fun _ ↦ rfl) ex10RelIdealB (ex10BV u₃ u₄))
        let v₁_bar : B₁_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
          (aeval fun j ↦ mkĀ' (ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X j))))
          (sec3BarLift_ker (fun _ ↦ rfl) ex10B₁Ideal (ex10V₁ u₃ u₄))
        ∃ (y_poly : Fin 5 → Polynomial (MvPolynomial (Fin 2) ℚ))
          (f : B_bar →ₐ[Ā] C₁₆) (f₁ : B₁_bar →ₐ[Ā] C₁₆) (w_bar : C₁₆ →ₐ[Ā] Ā'),
          (∀ j : Fin 5, (y_poly j).natDegree ≤ 11) ∧
            (∀ j : Fin 5,
              f₁ (Ideal.Quotient.mk (ex10B₁Ideal.map (MvPolynomial.map mkĀ)) (X j)) =
                toCPoly (y_poly j)) ∧
            (∀ j : Fin 4,
              f (Ideal.Quotient.mk (ex10RelIdealB.map (MvPolynomial.map mkĀ)) (X j)) =
                toCPoly (y_poly j.castSucc)) ∧
            (∀ j : Fin 5,
              ex10V₁ u₃ u₄ (Ideal.Quotient.mk ex10B₁Ideal (X j)) - toAPoly (y_poly j) ∈
                Ideal.span {algebraMap ex10LocalRing A' (ex10LocalX2 ^ 12)}) ∧
            w_bar.comp f = v_bar ∧ w_bar.comp f₁ = v₁_bar := by
  intro I_A Ā mkĀ B_bar B₁_bar D₁₆ C₁₆
  have hD₁₆ : Algebra.IsStandardSmooth ex10LocalRing D₁₆ :=
    Algebra.IsStandardSmooth.of_algEquiv (R := ex10LocalRing)
      (quotientBotAlgEquiv ex10LocalRing).symm
  have hC₁₆ : Algebra.IsStandardSmooth Ā C₁₆ :=
    sec3QuotBarEquiv_isStandardSmooth I_A _ hD₁₆
  have hten : Nonempty (C₁₆ ≃ₐ[Ā] (Ā ⊗[ex10LocalRing] D₁₆)) :=
    ⟨sec3QuotBarEquiv I_A _⟩
  refine ⟨hD₁₆, hC₁₆, hten, ?_⟩
  intro K A' _ I x₂ a₁ a₂ Ā' mkĀ' φĀ _ toC0 toCPoly toA0 toAPoly
  obtain ⟨u₃, u₄, hu₃, hu₄, _, _⟩ := ex10_intended_domain_witness
  have hx2eq : algebraMap ex10LocalRing A' ex10LocalX2 = x₂ :=
    (ex10LocalToPowerSeries_x K).2
  obtain ⟨_, _, _, y_poly, f, f₁, w_bar, hdeg, hf₁_X, hf_X, hmod, hw, hw₁⟩ :=
    ex16_factorization u₃ u₄ a₁ a₂
      (by rw [hu₃, hx2eq, sub_self]; exact Ideal.zero_mem _)
      (by rw [hu₄, hx2eq, sub_self]; exact Ideal.zero_mem _)
  exact ⟨u₃, u₄, hu₃, hu₄, y_poly, f, f₁, w_bar, hdeg, hf₁_X, hf_X, hmod, hw, hw₁⟩

end Ex15AndEx16

end Papers.arxiv_1508_05511
