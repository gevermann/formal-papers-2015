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
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Papers.arxiv_1508_05511.Ex7Target
public import Papers.arxiv_1508_05511.Examples

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_1508_05511.Ex7BranchElim

/-!
# Exact Kernel Equality for Example 8 (`arXiv:1508.05511` `v1`)

Completes the proof of `Ker ex7V = Ideal.span {ker[1], ..., ker[6]}` (`main.tex:331-339`)
by reducing each homogeneous component of a `Y₃`-coefficient in `ex7CoordRing[Y₁, Y₂]`
modulo `ex7Ker 0..3` (`ex7_fin2_homog_mem_ker`) and matching against `ex7Ker_eval_eq_zero`:

* `ex7V_ker_eq`: `RingHom.ker ex7V.toRingHom = Ideal.span (Set.range (mk ∘ ex7Ker))`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Ex7KernelProof

private noncomputable def ex7BMkHom : MvPolynomial (Fin 3) ex7LocalRing →+* ex7B where
  toFun := Ideal.Quotient.mk ex7BRelIdeal
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

private noncomputable def ex7MapMkHom : MvPolynomial (Fin 3) ex7CoordRing →+* ex7B :=
  ex7BMkHom.comp (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing))

private lemma cuspParamHom_x1 : cuspParamHom cuspX1 = Polynomial.X ^ 2 := by
  change aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] (X 0) = _
  simp

private noncomputable def ex7KerFin2 (i : Fin 4) : MvPolynomial (Fin 2) ex7CoordRing :=
  ![C (ex7X 1) * X 0 - C (ex7X 0) * X 1,
    X 0 ^ 3 - X 1 ^ 3,
    C (ex7X 0) * X 0 ^ 2 - C (ex7X 1) * X 1 ^ 2,
    C (ex7X 0 ^ 2) * X 0 - C (ex7X 1 ^ 2) * X 1] i

private lemma ex7_deg1_mem_ker (a b : ex7CoordRing)
    (h1 : ex7Branch1 (a * ex7X 0 + b * ex7X 1) = 0)
    (h2 : ex7Branch2 (a * ex7X 0 + b * ex7X 1) = 0) :
    C a * X 0 + C b * X 1 ∈ Ideal.span (Set.range ex7KerFin2) := by
  obtain ⟨a₀, a₁, a₂, rfl⟩ := ex7CoordRing_decomp a
  obtain ⟨b₀, b₁, b₂, rfl⟩ := ex7CoordRing_decomp b
  have hB1 : cuspParamHom (a₀ + a₁ * cuspX1 + a₂ * cuspX1 ^ 2 +
      (b₀ + b₁ * cuspX1 + b₂ * cuspX1 ^ 2)) = 0 := by
    have ht : Polynomial.X ^ 2 * cuspParamHom (a₀ + a₁ * cuspX1 + a₂ * cuspX1 ^ 2 +
        (b₀ + b₁ * cuspX1 + b₂ * cuspX1 ^ 2)) = 0 := by
      have hx1 : ex7Branch1 (ex7X 0) = Polynomial.X ^ 2 := ex7Branch1_X 0
      have hx2 : ex7Branch1 (ex7X 1) = Polynomial.X ^ 2 := ex7Branch1_X 1
      calc Polynomial.X ^ 2 * cuspParamHom (a₀ + a₁ * cuspX1 + a₂ * cuspX1 ^ 2 +
            (b₀ + b₁ * cuspX1 + b₂ * cuspX1 ^ 2))
          = ex7Branch1 ((ex7FromCusp a₀ + ex7X 1 * ex7FromCusp a₁ +
                ex7X 1 ^ 2 * ex7FromCusp a₂) * ex7X 0 +
              (ex7FromCusp b₀ + ex7X 1 * ex7FromCusp b₁ +
                ex7X 1 ^ 2 * ex7FromCusp b₂) * ex7X 1) := by
            simp only [map_add, map_mul, map_pow, ex7Branch1_ex7FromCusp, hx1, hx2,
              cuspParamHom_x1]; ring
        _ = 0 := h1
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 Polynomial.X_ne_zero)
  let P₁ := cuspParamHom (a₀ + b₂ * cuspX1 ^ 2)
  let P₂ := cuspParamHom (b₀ + a₁ * cuspX1)
  let P₃ := cuspParamHom (b₁ * cuspX1 + a₂ * cuspX1 ^ 2)
  have hB2 : Polynomial.map (algebraMap ℚ omegaField) P₁ +
      Polynomial.C omegaRoot * Polynomial.map (algebraMap ℚ omegaField) P₂ +
      Polynomial.C (omegaRoot ^ 2) * Polynomial.map (algebraMap ℚ omegaField) P₃ = 0 := by
    let φ : Polynomial ℚ →+* Polynomial omegaField :=
      Polynomial.mapRingHom (algebraMap ℚ omegaField)
    change φ P₁ + Polynomial.C omegaRoot * φ P₂ + Polynomial.C (omegaRoot ^ 2) * φ P₃ = 0
    have ht : Polynomial.X ^ 2 *
        (φ P₁ + Polynomial.C omegaRoot * φ P₂ + Polynomial.C (omegaRoot ^ 2) * φ P₃) = 0 := by
      have hx1 : ex7Branch2 (ex7X 0) = Polynomial.X ^ 2 := ex7Branch2_X 0
      have hx2 : ex7Branch2 (ex7X 1) = Polynomial.C omegaRoot * Polynomial.X ^ 2 := ex7Branch2_X 1
      have hω3 : omegaRoot ^ 3 = 1 := by linear_combination (omegaRoot - 1) * omegaRoot_sq
      have hcω3 : (Polynomial.C omegaRoot : Polynomial omegaField) ^ 3 = 1 := by
        rw [← Polynomial.C_pow, hω3, Polynomial.C_1]
      have hsum : Polynomial.X ^ 2 *
            (φ P₁ + Polynomial.C omegaRoot * φ P₂ + Polynomial.C (omegaRoot ^ 2) * φ P₃) =
          ex7Branch2 ((ex7FromCusp a₀ + ex7X 1 * ex7FromCusp a₁ +
                ex7X 1 ^ 2 * ex7FromCusp a₂) * ex7X 0 +
              (ex7FromCusp b₀ + ex7X 1 * ex7FromCusp b₁ +
                ex7X 1 ^ 2 * ex7FromCusp b₂) * ex7X 1) := by
        dsimp only [P₁, P₂, P₃]
        simp only [map_add, map_mul, map_pow, ex7Branch2_ex7FromCusp, hx1, hx2, cuspParamHom_x1,
          φ, Polynomial.coe_mapRingHom, Polynomial.map_X]
        ring_nf; rw [hcω3]; ring
      rw [hsum, h2]
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 Polynomial.X_ne_zero)
  have hPsum : P₁ + P₂ + P₃ = 0 := by
    have : P₁ + P₂ + P₃ = cuspParamHom (a₀ + a₁ * cuspX1 + a₂ * cuspX1 ^ 2 +
        (b₀ + b₁ * cuspX1 + b₂ * cuspX1 ^ 2)) := by
      dsimp [P₁, P₂, P₃]; simp only [map_add, map_mul, map_pow]; ring
    rw [this, hB1]
  have hP_zero (n : ℕ) : P₁.coeff n = 0 ∧ P₂.coeff n = 0 ∧ P₃.coeff n = 0 := by
    refine ex7_basis_indep ?_ ?_
    · have hc1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff n) hPsum
      simpa only [Polynomial.coeff_add, Polynomial.coeff_zero] using hc1
    · have hc2 := congrArg (fun p : Polynomial omegaField ↦ p.coeff n) hB2
      simpa only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_zero, mul_comm omegaRoot, mul_comm (omegaRoot ^ 2)] using hc2
  have ha₀ : a₀ = -(b₂ * cuspX1 ^ 2) := sub_eq_zero.mp (cuspParamHom_injective <| by
    have : P₁ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ (hP_zero n).1
    simpa [P₁, map_add, map_mul, map_pow, add_eq_zero_iff_eq_neg] using this)
  have hb₀ : b₀ = -(a₁ * cuspX1) := sub_eq_zero.mp (cuspParamHom_injective <| by
    have : P₂ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ (hP_zero n).2.1
    simpa [P₂, map_add, map_mul, add_eq_zero_iff_eq_neg] using this)
  have hb₁a₂ : (b₁ + a₂ * cuspX1) * cuspX1 = 0 := cuspParamHom_injective <| by
    have : P₃ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ (hP_zero n).2.2
    simpa [P₃, map_add, map_mul, map_pow, add_mul, pow_two, mul_assoc] using this
  have hx1_ne : cuspX1 ≠ 0 := fun h0 ↦
    cuspLocalX_spec.1 (by change algebraMap cuspCoordRing cuspLocalRing cuspX1 = 0; simp [h0])
  have hb₁ : b₁ = -(a₂ * cuspX1) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hb₁a₂).resolve_right hx1_ne)
  have hk0 : ex7KerFin2 0 = C (ex7X 1) * X 0 - C (ex7X 0) * X 1 := rfl
  have hk3 : ex7KerFin2 3 = C (ex7X 0 ^ 2) * X 0 - C (ex7X 1 ^ 2) * X 1 := rfl
  have hsub : C (ex7FromCusp a₀ + ex7X 1 * ex7FromCusp a₁ + ex7X 1 ^ 2 * ex7FromCusp a₂) * X 0 +
      C (ex7FromCusp b₀ + ex7X 1 * ex7FromCusp b₁ + ex7X 1 ^ 2 * ex7FromCusp b₂) * X 1 =
      C (ex7FromCusp a₁ + ex7FromCusp a₂ * ex7X 1) * ex7KerFin2 0 -
        C (ex7FromCusp b₂) * ex7KerFin2 3 := by
    rw [ha₀, hb₀, hb₁, hk0, hk3]
    simp only [map_add, map_neg, map_mul, map_pow, ex7FromCusp_X.1]; ring
  rw [hsub]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨3, rfl⟩))

private lemma ex7_deg2_mem_ker (c₀ c₁ c₂ : ex7CoordRing)
    (h1 : ex7Branch1 (c₀ * ex7X 0 ^ 2 + c₁ * ex7X 0 * ex7X 1 + c₂ * ex7X 1 ^ 2) = 0)
    (h2 : ex7Branch2 (c₀ * ex7X 0 ^ 2 + c₁ * ex7X 0 * ex7X 1 + c₂ * ex7X 1 ^ 2) = 0) :
    C c₀ * X 0 ^ 2 + C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2 ∈ Ideal.span (Set.range ex7KerFin2) := by
  obtain ⟨c₀₀, c₀₁, c₀₂, rfl⟩ := ex7CoordRing_decomp c₀
  obtain ⟨c₁₀, c₁₁, c₁₂, rfl⟩ := ex7CoordRing_decomp c₁
  obtain ⟨c₂₀, c₂₁, c₂₂, rfl⟩ := ex7CoordRing_decomp c₂
  have hB1 : cuspParamHom ((c₀₀ + c₁₂ * cuspX1 ^ 2 + c₂₁ * cuspX1) +
      (c₁₀ + c₀₁ * cuspX1 + c₂₂ * cuspX1 ^ 2) +
      (c₂₀ + c₀₂ * cuspX1 ^ 2 + c₁₁ * cuspX1)) = 0 := by
    have ht : Polynomial.X ^ 4 * cuspParamHom ((c₀₀ + c₁₂ * cuspX1 ^ 2 + c₂₁ * cuspX1) +
        (c₁₀ + c₀₁ * cuspX1 + c₂₂ * cuspX1 ^ 2) +
        (c₂₀ + c₀₂ * cuspX1 ^ 2 + c₁₁ * cuspX1)) = 0 := by
      have hx1 : ex7Branch1 (ex7X 0) = Polynomial.X ^ 2 := ex7Branch1_X 0
      have hx2 : ex7Branch1 (ex7X 1) = Polynomial.X ^ 2 := ex7Branch1_X 1
      calc Polynomial.X ^ 4 * cuspParamHom ((c₀₀ + c₁₂ * cuspX1 ^ 2 + c₂₁ * cuspX1) +
            (c₁₀ + c₀₁ * cuspX1 + c₂₂ * cuspX1 ^ 2) +
            (c₂₀ + c₀₂ * cuspX1 ^ 2 + c₁₁ * cuspX1))
          = ex7Branch1 ((ex7FromCusp c₀₀ + ex7X 1 * ex7FromCusp c₀₁ +
                ex7X 1 ^ 2 * ex7FromCusp c₀₂) * ex7X 0 ^ 2 +
              (ex7FromCusp c₁₀ + ex7X 1 * ex7FromCusp c₁₁ +
                ex7X 1 ^ 2 * ex7FromCusp c₁₂) * ex7X 0 * ex7X 1 +
              (ex7FromCusp c₂₀ + ex7X 1 * ex7FromCusp c₂₁ +
                ex7X 1 ^ 2 * ex7FromCusp c₂₂) * ex7X 1 ^ 2) := by
            simp only [map_add, map_mul, map_pow, ex7Branch1_ex7FromCusp, hx1, hx2,
              cuspParamHom_x1]; ring
        _ = 0 := h1
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 4 Polynomial.X_ne_zero)
  let P₁ := cuspParamHom (c₀₀ + c₁₂ * cuspX1 ^ 2 + c₂₁ * cuspX1)
  let P₂ := cuspParamHom (c₁₀ + c₀₁ * cuspX1 + c₂₂ * cuspX1 ^ 2)
  let P₃ := cuspParamHom (c₂₀ + c₀₂ * cuspX1 ^ 2 + c₁₁ * cuspX1)
  have hB2 : Polynomial.map (algebraMap ℚ omegaField) P₁ +
      Polynomial.C omegaRoot * Polynomial.map (algebraMap ℚ omegaField) P₂ +
      Polynomial.C (omegaRoot ^ 2) * Polynomial.map (algebraMap ℚ omegaField) P₃ = 0 := by
    let φ : Polynomial ℚ →+* Polynomial omegaField :=
      Polynomial.mapRingHom (algebraMap ℚ omegaField)
    change φ P₁ + Polynomial.C omegaRoot * φ P₂ + Polynomial.C (omegaRoot ^ 2) * φ P₃ = 0
    have ht : Polynomial.X ^ 4 *
        (φ P₁ + Polynomial.C omegaRoot * φ P₂ + Polynomial.C (omegaRoot ^ 2) * φ P₃) = 0 := by
      have hx1 : ex7Branch2 (ex7X 0) = Polynomial.X ^ 2 := ex7Branch2_X 0
      have hx2 : ex7Branch2 (ex7X 1) = Polynomial.C omegaRoot * Polynomial.X ^ 2 := ex7Branch2_X 1
      have hω3 : omegaRoot ^ 3 = 1 := by linear_combination (omegaRoot - 1) * omegaRoot_sq
      have hcω3 : (Polynomial.C omegaRoot : Polynomial omegaField) ^ 3 = 1 := by
        rw [← Polynomial.C_pow, hω3, Polynomial.C_1]
      have hcω4 : (Polynomial.C omegaRoot : Polynomial omegaField) ^ 4 =
          Polynomial.C omegaRoot := by
        calc (Polynomial.C omegaRoot : Polynomial omegaField) ^ 4
            = Polynomial.C omegaRoot ^ 3 * Polynomial.C omegaRoot := by ring
          _ = Polynomial.C omegaRoot := by rw [hcω3, one_mul]
      have hsum : Polynomial.X ^ 4 *
            (φ P₁ + Polynomial.C omegaRoot * φ P₂ + Polynomial.C (omegaRoot ^ 2) * φ P₃) =
          ex7Branch2 ((ex7FromCusp c₀₀ + ex7X 1 * ex7FromCusp c₀₁ +
                ex7X 1 ^ 2 * ex7FromCusp c₀₂) * ex7X 0 ^ 2 +
              (ex7FromCusp c₁₀ + ex7X 1 * ex7FromCusp c₁₁ +
                ex7X 1 ^ 2 * ex7FromCusp c₁₂) * ex7X 0 * ex7X 1 +
              (ex7FromCusp c₂₀ + ex7X 1 * ex7FromCusp c₂₁ +
                ex7X 1 ^ 2 * ex7FromCusp c₂₂) * ex7X 1 ^ 2) := by
        dsimp only [P₁, P₂, P₃]
        simp only [map_add, map_mul, map_pow, ex7Branch2_ex7FromCusp, hx1, hx2, cuspParamHom_x1,
          φ, Polynomial.coe_mapRingHom, Polynomial.map_X]
        ring_nf; rw [hcω3, hcω4]; ring
      rw [hsum, h2]
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 4 Polynomial.X_ne_zero)
  have hPsum : P₁ + P₂ + P₃ = 0 := by
    have : P₁ + P₂ + P₃ = cuspParamHom ((c₀₀ + c₁₂ * cuspX1 ^ 2 + c₂₁ * cuspX1) +
        (c₁₀ + c₀₁ * cuspX1 + c₂₂ * cuspX1 ^ 2) +
        (c₂₀ + c₀₂ * cuspX1 ^ 2 + c₁₁ * cuspX1)) := by
      dsimp [P₁, P₂, P₃]; simp only [map_add, map_mul, map_pow]
    rw [this, hB1]
  have hP_zero (n : ℕ) : P₁.coeff n = 0 ∧ P₂.coeff n = 0 ∧ P₃.coeff n = 0 := by
    refine ex7_basis_indep ?_ ?_
    · have hc1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff n) hPsum
      simpa only [Polynomial.coeff_add, Polynomial.coeff_zero] using hc1
    · have hc2 := congrArg (fun p : Polynomial omegaField ↦ p.coeff n) hB2
      simpa only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_zero, mul_comm omegaRoot, mul_comm (omegaRoot ^ 2)] using hc2
  have hc₀₀ : c₀₀ = -(c₁₂ * cuspX1 ^ 2 + c₂₁ * cuspX1) :=
    eq_neg_of_add_eq_zero_left (cuspParamHom_injective <| by
      have : P₁ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ (hP_zero n).1
      simpa [P₁, add_assoc] using this)
  have hc₁₀ : c₁₀ = -(c₀₁ * cuspX1 + c₂₂ * cuspX1 ^ 2) :=
    eq_neg_of_add_eq_zero_left (cuspParamHom_injective <| by
      have : P₂ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ (hP_zero n).2.1
      simpa [P₂, add_assoc] using this)
  have hc₂₀ : c₂₀ = -(c₀₂ * cuspX1 ^ 2 + c₁₁ * cuspX1) :=
    eq_neg_of_add_eq_zero_left (cuspParamHom_injective <| by
      have : P₃ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ (hP_zero n).2.2
      simpa [P₃, add_assoc] using this)
  have hk0 : ex7KerFin2 0 = C (ex7X 1) * X 0 - C (ex7X 0) * X 1 := rfl
  have hk2 : ex7KerFin2 2 = C (ex7X 0) * X 0 ^ 2 - C (ex7X 1) * X 1 ^ 2 := rfl
  have hk3 : ex7KerFin2 3 = C (ex7X 0 ^ 2) * X 0 - C (ex7X 1 ^ 2) * X 1 := rfl
  have hsub :
      C (ex7FromCusp c₀₀ + ex7X 1 * ex7FromCusp c₀₁ + ex7X 1 ^ 2 * ex7FromCusp c₀₂) * X 0 ^ 2 +
      C (ex7FromCusp c₁₀ + ex7X 1 * ex7FromCusp c₁₁ + ex7X 1 ^ 2 * ex7FromCusp c₁₂) * X 0 * X 1 +
      C (ex7FromCusp c₂₀ + ex7X 1 * ex7FromCusp c₂₁ + ex7X 1 ^ 2 * ex7FromCusp c₂₂) * X 1 ^ 2 =
      (C (ex7FromCusp c₀₁) * X 0 + C (ex7FromCusp c₁₁) * X 1 +
          C (ex7FromCusp c₀₂) * (C (ex7X 1) * X 0 + C (ex7X 0) * X 1)) * ex7KerFin2 0 -
        C (ex7FromCusp c₂₁) * ex7KerFin2 2 -
        (C (ex7FromCusp c₁₂) * X 0 + C (ex7FromCusp c₂₂) * X 1) * ex7KerFin2 3 := by
    rw [hc₀₀, hc₁₀, hc₂₀, hk0, hk2, hk3]
    simp only [map_add, map_neg, map_mul, map_pow, ex7FromCusp_X.1]; ring
  rw [hsub]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨3, rfl⟩))

private lemma ex7_fin2_homog_mem_ker (H : MvPolynomial (Fin 2) ex7CoordRing) (m : ℕ)
    (hm : H ∈ homogeneousSubmodule (Fin 2) ex7CoordRing m)
    (h1 : ex7Branch1 (eval ![ex7X 0, ex7X 1] H) = 0)
    (h2 : ex7Branch2 (eval ![ex7X 0, ex7X 1] H) = 0) :
    H ∈ Ideal.span (Set.range ex7KerFin2) := by
  let I₂ := Ideal.span (Set.range ex7KerFin2)
  have hdeg (d : Fin 2 →₀ ℕ) (hsupp : d ∈ H.support) : d 0 + d 1 = m := by
    have hs := hm (Finsupp.mem_support_iff.mp hsupp)
    change Finsupp.weight (1 : Fin 2 → ℕ) d = m at hs
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hs
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hs
  rcases m with _ | _ | m'
  · have hH : H = C (H.coeff 0) := by
      ext d
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hm' : d ∉ H.support := fun hds ↦ hd0 <| by
          have hsum := hdeg d hds
          exact Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
        rw [notMem_support_iff.mp hm', coeff_C, ite_eq_right (fun h ↦ absurd h.symm hd0)]
    rw [hH] at h1 h2 ⊢
    simp only [eval_C] at h1 h2
    rw [ex7_branches_injective h1 h2, map_zero]; exact I₂.zero_mem
  · let a := H.coeff (Finsupp.single 0 1)
    let b := H.coeff (Finsupp.single 1 1)
    have hH : H = C a * X 0 + C b * X 1 := by
      ext d
      have hadd : (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ex7CoordRing).coeff d =
          (C a * X 0 : MvPolynomial (Fin 2) ex7CoordRing).coeff d +
            (C b * X 1 : MvPolynomial (Fin 2) ex7CoordRing).coeff d :=
        map_add (lcoeff ex7CoordRing d) _ _
      rw [hadd, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X]
      by_cases hd0 : d = Finsupp.single 0 1
      · subst hd0; simp [a, Finsupp.ext_iff, show (0 : Fin 2) ≠ 1 by decide]
      · by_cases hd1 : d = Finsupp.single 1 1
        · subst hd1; simp [b, Finsupp.ext_iff, show (0 : Fin 2) ≠ 1 by decide]
        · have hn : d ∉ H.support := fun hds ↦ by
            have hsum := hdeg d hds
            rcases Nat.eq_or_lt_of_le (show d 0 ≤ 1 by omega) with h0 | h0
            · exact hd0 (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)
            · exact hd1 (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)
          rw [notMem_support_iff.mp hn, ite_eq_right (fun h ↦ absurd h.symm hd0),
            ite_eq_right (fun h ↦ absurd h.symm hd1), mul_zero, mul_zero, add_zero]
    rw [hH] at h1 h2 ⊢
    exact ex7_deg1_mem_ker a b
      (by simpa only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one] using h1)
      (by simpa only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one] using h2)
  · have hred : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = m' + 2 →
        ∃ (c : Fin 3 → ex7CoordRing),
          monomial d (H.coeff d) - X 0 ^ m' *
              (C (c 0) * X 0 ^ 2 + C (c 1) * X 0 * X 1 + C (c 2) * X 1 ^ 2) ∈ I₂ := by
      intro d hd
      let k := d 1 / 3
      let r := d 1 % 3
      have hdiv : d 1 = 3 * k + r := (Nat.div_add_mod (d 1) 3).symm
      have hcube_diff : ∀ j : ℕ, X 1 ^ (3 * j) - X 0 ^ (3 * j) ∈ I₂ := fun j ↦ by
        induction j with
        | zero => simp [I₂.zero_mem]
        | succ j ih =>
          have heq : (X 1 ^ (3 * (j + 1)) - X 0 ^ (3 * (j + 1)) :
                MvPolynomial (Fin 2) ex7CoordRing) =
              X 1 ^ 3 * (X 1 ^ (3 * j) - X 0 ^ (3 * j)) -
                X 0 ^ (3 * j) * (X 0 ^ 3 - X 1 ^ 3) := by
            rw [Nat.mul_succ, pow_add, pow_add]; ring
          rw [heq]
          exact I₂.sub_mem (I₂.mul_mem_left _ ih)
            (I₂.mul_mem_left _ (Ideal.subset_span ⟨1, rfl⟩))
      have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      have hmv2 (e : Fin 2 →₀ ℕ) (r : ex7CoordRing) :
          monomial e r = C r * X 0 ^ e 0 * X 1 ^ e 1 := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          mul_assoc]
      rcases hr012 with hr | hr | hr
      · refine ⟨![H.coeff d, 0, 0], ?_⟩
        have hmon : monomial d (H.coeff d) = C (H.coeff d) * X 0 ^ d 0 * X 1 ^ (3 * k) := by
          rw [hmv2, hdiv, hr, add_zero]
        have hpow : X 0 ^ (m' + 2) = (X 0 ^ d 0 * X 0 ^ (3 * k) :
            MvPolynomial (Fin 2) ex7CoordRing) := by
          rw [← pow_add, show d 0 + 3 * k = m' + 2 by omega]
        refine (show (C (H.coeff d) * X 0 ^ d 0 * (X 1 ^ (3 * k) - X 0 ^ (3 * k)) :
              MvPolynomial (Fin 2) ex7CoordRing) =
            monomial d (H.coeff d) - X 0 ^ m' * (C (![H.coeff d, 0, 0] 0) * X 0 ^ 2 +
              C (![H.coeff d, 0, 0] 1) * X 0 * X 1 + C (![H.coeff d, 0, 0] 2) * X 1 ^ 2) by
          rw [hmon, show ![H.coeff d, 0, 0] 0 = H.coeff d from rfl,
            show ![H.coeff d, 0, 0] 1 = 0 from rfl, show ![H.coeff d, 0, 0] 2 = 0 from rfl, C_0]
          calc (C (H.coeff d) * X 0 ^ d 0 * (X 1 ^ (3 * k) - X 0 ^ (3 * k)) :
                MvPolynomial (Fin 2) ex7CoordRing)
              = C (H.coeff d) * X 0 ^ d 0 * X 1 ^ (3 * k) -
                  C (H.coeff d) * (X 0 ^ d 0 * X 0 ^ (3 * k)) := by ring
            _ = C (H.coeff d) * X 0 ^ d 0 * X 1 ^ (3 * k) - C (H.coeff d) * X 0 ^ (m' + 2) := by
                rw [← hpow]
            _ = _ := by rw [pow_add]; ring) ▸ I₂.mul_mem_left _ (hcube_diff k)
      · refine ⟨![0, H.coeff d, 0], ?_⟩
        have hmon : monomial d (H.coeff d) =
            C (H.coeff d) * X 0 ^ d 0 * X 1 ^ (3 * k) * X 1 := by
          rw [hmv2, hdiv, hr, pow_succ]; ring
        have hpow : X 0 ^ (m' + 1) = (X 0 ^ d 0 * X 0 ^ (3 * k) :
            MvPolynomial (Fin 2) ex7CoordRing) := by
          rw [← pow_add, show d 0 + 3 * k = m' + 1 by omega]
        refine (show (C (H.coeff d) * X 0 ^ d 0 * X 1 * (X 1 ^ (3 * k) - X 0 ^ (3 * k)) :
              MvPolynomial (Fin 2) ex7CoordRing) =
            monomial d (H.coeff d) - X 0 ^ m' * (C (![0, H.coeff d, 0] 0) * X 0 ^ 2 +
              C (![0, H.coeff d, 0] 1) * X 0 * X 1 + C (![0, H.coeff d, 0] 2) * X 1 ^ 2) by
          rw [hmon, show ![0, H.coeff d, 0] 0 = 0 from rfl,
            show ![0, H.coeff d, 0] 1 = H.coeff d from rfl,
            show ![0, H.coeff d, 0] 2 = 0 from rfl, C_0]
          calc (C (H.coeff d) * X 0 ^ d 0 * X 1 * (X 1 ^ (3 * k) - X 0 ^ (3 * k)) :
                MvPolynomial (Fin 2) ex7CoordRing)
              = C (H.coeff d) * X 0 ^ d 0 * X 1 ^ (3 * k) * X 1 -
                  C (H.coeff d) * (X 0 ^ d 0 * X 0 ^ (3 * k)) * X 1 := by ring
            _ = C (H.coeff d) * X 0 ^ d 0 * X 1 ^ (3 * k) * X 1 -
                  C (H.coeff d) * X 0 ^ (m' + 1) * X 1 := by rw [← hpow]
            _ = _ := by rw [pow_succ]; ring) ▸ I₂.mul_mem_left _ (hcube_diff k)
      · refine ⟨![0, 0, H.coeff d], ?_⟩
        have hmon : monomial d (H.coeff d) =
            C (H.coeff d) * X 0 ^ d 0 * X 1 ^ (3 * k) * X 1 ^ 2 := by
          rw [hmv2, hdiv, hr, pow_add]; ring
        have hpow : X 0 ^ m' = (X 0 ^ d 0 * X 0 ^ (3 * k) :
            MvPolynomial (Fin 2) ex7CoordRing) := by
          rw [← pow_add, show d 0 + 3 * k = m' by omega]
        refine (show (C (H.coeff d) * X 0 ^ d 0 * X 1 ^ 2 * (X 1 ^ (3 * k) - X 0 ^ (3 * k)) :
              MvPolynomial (Fin 2) ex7CoordRing) =
            monomial d (H.coeff d) - X 0 ^ m' * (C (![0, 0, H.coeff d] 0) * X 0 ^ 2 +
              C (![0, 0, H.coeff d] 1) * X 0 * X 1 + C (![0, 0, H.coeff d] 2) * X 1 ^ 2) by
          rw [hmon, show ![0, 0, H.coeff d] 0 = 0 from rfl,
            show ![0, 0, H.coeff d] 1 = 0 from rfl,
            show ![0, 0, H.coeff d] 2 = H.coeff d from rfl, C_0, hpow]; ring) ▸
          I₂.mul_mem_left _ (hcube_diff k)
    choose c hc using fun d : H.support ↦ hred d.1 (hdeg d.1 d.property)
    let c₀ := ∑ d ∈ H.support.attach, c d 0
    let c₁ := ∑ d ∈ H.support.attach, c d 1
    let c₂ := ∑ d ∈ H.support.attach, c d 2
    have hH_sub : H - X 0 ^ m' * (C c₀ * X 0 ^ 2 + C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2) ∈ I₂ := by
      have heq : H - X 0 ^ m' * (C c₀ * X 0 ^ 2 + C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2) =
          ∑ d ∈ H.support.attach, (monomial d.1 (H.coeff d.1) -
            X 0 ^ m' * (C (c d 0) * X 0 ^ 2 + C (c d 1) * X 0 * X 1 + C (c d 2) * X 1 ^ 2)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_attach H.support (fun d ↦ monomial d (H.coeff d)),
          ← H.as_sum]
        congr 1
        simp only [c₀, c₁, c₂, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.mul_sum _ _ _
      rw [heq]; exact I₂.sum_mem fun d _ ↦ hc d
    have hker_van : ∀ p ∈ I₂,
        ex7Branch1 (eval ![ex7X 0, ex7X 1] p) = 0 ∧
          ex7Branch2 (eval ![ex7X 0, ex7X 1] p) = 0 := fun p hp ↦ by
      rw [Ideal.mem_span_range_iff_exists_fun] at hp
      obtain ⟨g, rfl⟩ := hp
      simp only [map_sum, map_mul]
      have hgen (i : Fin 4) : ex7Branch1 (eval ![ex7X 0, ex7X 1] (ex7KerFin2 i)) = 0 ∧
          ex7Branch2 (eval ![ex7X 0, ex7X 1] (ex7KerFin2 i)) = 0 := by
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi with rfl | rfl | rfl | rfl
        · simp only [ex7KerFin2, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X,
            Matrix.cons_val_one, ex7Branch1_X, ex7Branch2_X]
          exact ⟨by ring, by ring⟩
        · simp [ex7KerFin2, ex7X_cube_eq.1, ex7X_cube_eq.2]
        · have hk2 : ex7KerFin2 2 = C (ex7X 0) * X 0 ^ 2 - C (ex7X 1) * X 1 ^ 2 := rfl
          rw [hk2]
          simp only [map_sub, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, ex7Branch1_X, ex7Branch2_X]
          have hω3 : omegaRoot ^ 3 = 1 := by linear_combination (omegaRoot - 1) * omegaRoot_sq
          have hcω3 : (Polynomial.C omegaRoot : Polynomial omegaField) ^ 3 = 1 := by
            rw [← Polynomial.C_pow, hω3, Polynomial.C_1]
          refine ⟨by ring, ?_⟩
          calc Polynomial.X ^ 2 * (Polynomial.X ^ 2) ^ 2 -
                Polynomial.C omegaRoot * Polynomial.X ^ 2 *
                  (Polynomial.C omegaRoot * Polynomial.X ^ 2) ^ 2
              = (1 - Polynomial.C omegaRoot ^ 3) * Polynomial.X ^ 6 := by ring
            _ = 0 := by rw [hcω3, sub_self, zero_mul]
        · have hk3 : ex7KerFin2 3 = C (ex7X 0 ^ 2) * X 0 - C (ex7X 1 ^ 2) * X 1 := rfl
          rw [hk3]
          simp only [map_sub, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, ex7Branch1_X, ex7Branch2_X]
          have hω3 : omegaRoot ^ 3 = 1 := by linear_combination (omegaRoot - 1) * omegaRoot_sq
          have hcω3 : (Polynomial.C omegaRoot : Polynomial omegaField) ^ 3 = 1 := by
            rw [← Polynomial.C_pow, hω3, Polynomial.C_1]
          refine ⟨by ring, ?_⟩
          calc (Polynomial.X ^ 2) ^ 2 * Polynomial.X ^ 2 -
                (Polynomial.C omegaRoot * Polynomial.X ^ 2) ^ 2 *
                  (Polynomial.C omegaRoot * Polynomial.X ^ 2)
              = (1 - Polynomial.C omegaRoot ^ 3) * Polynomial.X ^ 6 := by ring
            _ = 0 := by rw [hcω3, sub_self, zero_mul]
      refine ⟨Finset.sum_eq_zero fun i _ ↦ by rw [(hgen i).1, mul_zero],
        Finset.sum_eq_zero fun i _ ↦ by rw [(hgen i).2, mul_zero]⟩
    have hdiff_ev := hker_van _ hH_sub
    have hprod1 : ex7Branch1 (ex7X 0) ^ m' *
        ex7Branch1 (c₀ * ex7X 0 ^ 2 + c₁ * ex7X 0 * ex7X 1 + c₂ * ex7X 1 ^ 2) = 0 := by
      have h0 := hdiff_ev.1
      rw [map_sub, map_sub, h1, zero_sub, neg_eq_zero] at h0
      simpa only [map_mul, map_pow, map_add, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one] using h0
    have hprod2 : ex7Branch2 (ex7X 0) ^ m' *
        ex7Branch2 (c₀ * ex7X 0 ^ 2 + c₁ * ex7X 0 * ex7X 1 + c₂ * ex7X 1 ^ 2) = 0 := by
      have h0 := hdiff_ev.2
      rw [map_sub, map_sub, h2, zero_sub, neg_eq_zero] at h0
      simpa only [map_mul, map_pow, map_add, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one] using h0
    have hx0_1 : ex7Branch1 (ex7X 0) ≠ 0 := by
      rw [ex7Branch1_X 0]; exact pow_ne_zero 2 Polynomial.X_ne_zero
    have hx0_2 : ex7Branch2 (ex7X 0) ≠ 0 := by
      rw [ex7Branch2_X 0]; exact pow_ne_zero 2 Polynomial.X_ne_zero
    have hquad := ex7_deg2_mem_ker c₀ c₁ c₂
      ((mul_eq_zero.mp hprod1).resolve_left (pow_ne_zero m' hx0_1))
      ((mul_eq_zero.mp hprod2).resolve_left (pow_ne_zero m' hx0_2))
    rw [← sub_add_cancel H (X 0 ^ m' * (C c₀ * X 0 ^ 2 + C c₁ * X 0 * X 1 + C c₂ * X 1 ^ 2))]
    exact I₂.add_mem hH_sub (I₂.mul_mem_left _ hquad)

/-- **Exact kernel equality for `ex 7` (`main.tex:331-339`)**:
`Ker ex7V` in `ex7B = ex7LocalRing[Y₁, Y₂, Y₃] / (Y₁³ - Y₂³)` equals the ideal generated by the
six polynomials `ex7Ker 0..5`. -/
theorem ex7V_ker_eq :
    RingHom.ker ex7V.toRingHom =
      Ideal.span (Set.range fun i : Fin 6 ↦ (Ideal.Quotient.mk ex7BRelIdeal
        (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) (ex7Ker i)) : ex7B)) := by
  let K_ideal : Ideal ex7B := Ideal.span (Set.range fun i : Fin 6 ↦ ex7MapMkHom (ex7Ker i))
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex7BRelIdeal) b
    have hsurj_A : ∀ p : MvPolynomial (Fin 3) ex7LocalRing,
        ∃ (s : ex7CoordRing), s ∈ ex7MaxIdeal.primeCompl ∧
          ∃ p₀ : MvPolynomial (Fin 3) ex7CoordRing,
            C (algebraMap ex7CoordRing ex7LocalRing s) * p =
              MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) p₀ := fun p ↦ by
      choose x hx using fun e : Fin 3 →₀ ℕ ↦
        IsLocalization.mk'_surjective ex7MaxIdeal.primeCompl (p.coeff e)
      let num : (Fin 3 →₀ ℕ) → ex7CoordRing := fun e ↦ (x e).1
      let den : (Fin 3 →₀ ℕ) → ex7MaxIdeal.primeCompl := fun e ↦ (x e).2
      let S_prod : ex7MaxIdeal.primeCompl := ∏ e ∈ p.support, den e
      refine ⟨S_prod.1, S_prod.2, ∑ e ∈ p.support, monomial e
          (num e * (∏ f ∈ p.support.erase e, (den f).1)), ?_⟩
      rw [map_sum]; conv_lhs => rhs; rw [p.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [map_monomial, C_mul_monomial]; congr 1
      have hfac : (S_prod : ex7CoordRing) = (den e : ex7CoordRing) *
          ∏ f ∈ p.support.erase e, (den f : ex7CoordRing) := by
        change ex7MaxIdeal.primeCompl.subtype (∏ f ∈ p.support, den f) = _
        rw [map_prod]
        exact (Finset.mul_prod_erase p.support (fun f ↦ (den f : ex7CoordRing)) he).symm
      have hmke : (fun p ↦ match p with
          | (r, m) => IsLocalization.mk' ex7LocalRing r m) (x e) =
          IsLocalization.mk' ex7LocalRing (num e) (den e) := rfl
      rw [← hx e, hmke, hfac, map_mul, map_mul, mul_comm (algebraMap _ _ (den e : ex7CoordRing)),
        mul_assoc, IsLocalization.mk'_spec', mul_comm]
    obtain ⟨s, hs, q₀, hsq⟩ := hsurj_A q
    have hu_s : IsUnit (algebraMap ex7CoordRing ex7LocalRing s) :=
      IsLocalization.map_units ex7LocalRing ⟨s, hs⟩
    have hv0 : ex7V (Ideal.Quotient.mk ex7BRelIdeal
        (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) q₀)) = 0 := by
      have h1 : ex7MapMkHom q₀ =
          ex7BMkHom (C (algebraMap ex7CoordRing ex7LocalRing s)) * ex7BMkHom q := by
        rw [← map_mul]; exact congrArg ex7BMkHom hsq.symm
      change ex7V (ex7MapMkHom q₀) = 0
      rw [h1, map_mul, show ex7V (ex7BMkHom q) = 0 from hb, mul_zero]
    let Q := ex7ExtractY3 q₀
    have hcoeff_mem (k : ℕ) : ex7MapMkHom (aeval ![X 0, X 1] (Q.coeff k)) ∈ K_ideal := by
      let R := Q.coeff k
      have hR_sum : R = ∑ m ∈ Finset.range (R.totalDegree + 1), R.homogeneousComponent m :=
        R.sum_homogeneousComponent.symm
      have hm_mem (m : ℕ) :
          ex7MapMkHom (aeval ![X 0, X 1] (R.homogeneousComponent m)) ∈ K_ideal := by
        have h1_c := ex7_branch_homog_vanish (one_pow 3) q₀ hv0 k m
        have h2_c := ex7_branch_homog_vanish
          (by linear_combination (omegaRoot - 1) * omegaRoot_sq) q₀ hv0 k m
        dsimp only at h1_c h2_c
        rw [ex7BranchC_one] at h1_c
        rw [ex7BranchC_omegaRoot] at h2_c
        have h1 : ex7Branch1 (eval ![ex7X 0, ex7X 1] (R.homogeneousComponent m)) = 0 :=
          Polynomial.map_injective (algebraMap ℚ omegaField) (algebraMap ℚ omegaField).injective
            (by simpa using h1_c)
        have hmem2 := ex7_fin2_homog_mem_ker (R.homogeneousComponent m) m
          (homogeneousComponent_mem m R) h1 h2_c
        rw [Ideal.mem_span_range_iff_exists_fun] at hmem2
        obtain ⟨g, hg⟩ := hmem2
        have hmap_eq : ∀ i : Fin 4, ex7MapMkHom (aeval ![X 0, X 1] (ex7KerFin2 i)) ∈ K_ideal :=
          fun i ↦ by
            have hk4 : ∀ j : Fin 4,
                aeval ![X 0, X 1] (ex7KerFin2 j) = ex7Ker ⟨j.1, by omega⟩ := by
              intro j
              have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
              rcases hj with rfl | rfl | rfl | rfl
              · change aeval ![X 0, X 1] (C (ex7X 1) * X 0 - C (ex7X 0) * X 1) =
                  C (ex7X 1) * X 0 - C (ex7X 0) * X 1; simp
              · change aeval ![X 0, X 1] (X 0 ^ 3 - X 1 ^ 3) = X 0 ^ 3 - X 1 ^ 3; simp
              · change aeval ![X 0, X 1] (C (ex7X 0) * X 0 ^ 2 - C (ex7X 1) * X 1 ^ 2) =
                  C (ex7X 0) * X 0 ^ 2 - C (ex7X 1) * X 1 ^ 2; simp
              · change aeval ![X 0, X 1] (C (ex7X 0 ^ 2) * X 0 - C (ex7X 1 ^ 2) * X 1) =
                  C (ex7X 0 ^ 2) * X 0 - C (ex7X 1 ^ 2) * X 1; simp
            rw [hk4 i]
            exact Ideal.subset_span ⟨⟨i.1, by omega⟩, rfl⟩
        have hg_eq : ex7MapMkHom (aeval ![X 0, X 1] (R.homogeneousComponent m)) =
            ∑ i : Fin 4, ex7MapMkHom (aeval ![X 0, X 1] (g i)) *
              ex7MapMkHom (aeval ![X 0, X 1] (ex7KerFin2 i)) := by
          rw [← hg, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, map_mul]
        rw [hg_eq]
        exact K_ideal.sum_mem fun i _ ↦ K_ideal.mul_mem_left _ (hmap_eq i)
      have hR_eq : ex7MapMkHom (aeval ![X 0, X 1] R) =
          ∑ m ∈ Finset.range (R.totalDegree + 1),
            ex7MapMkHom (aeval ![X 0, X 1] (R.homogeneousComponent m)) := by
        conv_lhs => rw [hR_sum]
        rw [map_sum, map_sum]
      rw [hR_eq]
      exact K_ideal.sum_mem fun m _ ↦ hm_mem m
    have hq₀_mem : ex7MapMkHom q₀ ∈ K_ideal := by
      have hq₀_eq : ex7MapMkHom q₀ =
          ∑ k ∈ Q.support,
            ex7MapMkHom (aeval ![X 0, X 1] (Q.coeff k)) * ex7MapMkHom (X 2 ^ k) := by
        dsimp only [Q]
        conv_lhs => rw [ex7ExtractY3_eval q₀]
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ map_mul _ _ _
      rw [hq₀_eq]
      exact K_ideal.sum_mem fun k _ ↦ K_ideal.mul_mem_right _ (hcoeff_mem k)
    have hq_eq : ex7BMkHom q =
        ex7BMkHom (C (↑(hu_s.unit⁻¹) : ex7LocalRing)) * ex7MapMkHom q₀ := by
      have hm₀ : ex7MapMkHom q₀ =
          ex7BMkHom (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) q₀) := rfl
      rw [hm₀, ← hsq, ← map_mul, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]
    have hb_eq : (Ideal.Quotient.mk ex7BRelIdeal q : ex7B) = ex7BMkHom q := rfl
    have hK_eq : Ideal.span (Set.range fun i : Fin 6 ↦ (Ideal.Quotient.mk ex7BRelIdeal
        (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) (ex7Ker i)) : ex7B)) =
        K_ideal := rfl
    rw [hb_eq, hK_eq, hq_eq]
    exact K_ideal.mul_mem_left _ hq₀_mem
  · rintro _ ⟨i, rfl⟩
    change ex7V (ex7MapMkHom (ex7Ker i)) = 0
    let _ : Algebra ex7CoordRing ex7TargetRing :=
      RingHom.toAlgebra ((algebraMap ex7LocalRing ex7TargetRing).comp
        (algebraMap ex7CoordRing ex7LocalRing))
    let a₃' : ex7TargetRing := algebraMap ex7Field ex7TargetRing ex7a3
    let y₃' : ex7TargetRing := ex7Y3Series ex7a1 ex7a2
    have hmk : ∀ p : MvPolynomial (Fin 3) ex7CoordRing,
        ex7V (ex7MapMkHom p) =
          aeval ![a₃' * algebraMap ex7CoordRing ex7TargetRing (ex7X 0),
            a₃' * algebraMap ex7CoordRing ex7TargetRing (ex7X 1), y₃'] p := fun p ↦ by
      let lhs : MvPolynomial (Fin 3) ex7CoordRing →+* ex7TargetRing :=
        ex7V.toRingHom.comp ex7MapMkHom
      let rhs : MvPolynomial (Fin 3) ex7CoordRing →+* ex7TargetRing :=
        (aeval ![a₃' * algebraMap ex7CoordRing ex7TargetRing (ex7X 0),
          a₃' * algebraMap ex7CoordRing ex7TargetRing (ex7X 1), y₃'] :
          MvPolynomial (Fin 3) ex7CoordRing →ₐ[ex7CoordRing] ex7TargetRing).toRingHom
      refine RingHom.congr_fun
        (show lhs = rhs from MvPolynomial.ringHom_ext (fun r ↦ ?_) fun k ↦ ?_) p
      · have h1 : lhs (C r) =
            ex7V (algebraMap ex7LocalRing ex7B (algebraMap ex7CoordRing ex7LocalRing r)) := by
          change ex7V (Ideal.Quotient.mk ex7BRelIdeal
            (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) (C r))) = _
          rw [map_C]; rfl
        rw [h1, AlgHom.commutes]
        simp only [rhs, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; rfl
      · have h2 : lhs (X k) = ex7V (Ideal.Quotient.mk ex7BRelIdeal (X k)) := by
          change ex7V (Ideal.Quotient.mk ex7BRelIdeal
            (MvPolynomial.map (algebraMap ex7CoordRing ex7LocalRing) (X k))) = _
          rw [map_X]
        rw [h2, ex7V_mk]
        simp only [rhs, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        fin_cases k <;> simp <;> rfl
    rw [hmk]
    exact ex7Ker_eval_eq_zero a₃' y₃' i

end Ex7KernelProof

end Papers.arxiv_1508_05511
