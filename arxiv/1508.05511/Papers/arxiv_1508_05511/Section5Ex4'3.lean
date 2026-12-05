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
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_1508_05511.Computations
public import Papers.arxiv_1508_05511.ExampleKernels
public import Papers.arxiv_1508_05511.Examples
public import Papers.arxiv_1508_05511.Section3Examples
public import Papers.arxiv_1508_05511.Section5Elim
public import Papers.arxiv_1508_05511.SmoothExtension

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_1508_05511.JacobianTaylor

/-!
# Section 5 Worked Computations and Errata: `ex 4'.3` (`arXiv:1508.05511` `v1`)

Formalizes the complete explicit `s, y', h, Q, g` equations, scaled Taylor congruences, elimination
isomorphism `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)`, localization equivalence, and errata disproofs for
Example 25 (`main.tex:735-797`):

* `ex4'2DToTarget`: canonical `cuspLocalRing`-algebra map `ex4'2D →ₐ[cuspLocalRing] ex4TargetRing`.
* `sec5Ex4'3YPrime`, `sec5Ex4'3HPoly`, `sec5Ex4'3Q1`, `sec5Ex4'3Q2`: exact `y'`, `h₁..h₄`, `Q₁`,
  and corrected `Q₂`.
* `sec5Ex4'3_computation`: verifies `y'`, `P(y') = x₂⁴`, `f₁(y') = f₂(y') = 0`,
  `scaledTaylorH = sec5Ex4'3HPoly`, `(∂f/∂Y) * G = P diag(..., T₁, T₄)`, `Q₁, Q₂`,
  `g₁ = Q₁ + T₁`, `g₂ = Q₂ + T₄`, `I(Y) ⊆ (h, g)`,
  `D_{4'}[Y, T] / (h, g) ≃ₐ[D_{4'}] D_{4'}[T] / (g)`, and localization invariance
  (`main.tex:735-797`).
* `sec5Ex4'3_printed_errata`: disproves `main.tex:771-772, 789`.

## Formalization notes

* `main.tex:771-772` (`ex 4'.3`): prints typos `2 a x₂⁹` (`2 x₂⁹`) and `3a_175a_3^9` (`a₁⁷`).
* `main.tex:789` (`ex 4'.3`): prints `g₂ = Q₂ + T₂` instead of `Q₂ + T₄`.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Section5Ex4'3

private lemma ex4'2D_three_mul_inv3 :
    (3 : ex4'2D) * algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3)) = 1 := by
  have hq : (3 : cuspLocalRing) * algebraMap ℚ cuspLocalRing (1 / 3) = 1 := by
    rw [← map_ofNat (algebraMap ℚ cuspLocalRing) 3, ← map_mul]; norm_num
  rw [← map_ofNat (algebraMap cuspLocalRing ex4'2D) 3, ← map_mul, hq, map_one]

private lemma ex4'2D_relations :
    let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
    let a₁ : ex4'2D := mkD (X 0)
    let a₃ : ex4'2D := mkD (X 1)
    let a : ex4'2D := mkD (X 2)
    let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
    a₃ ^ 2 + a₃ + 1 = 0 ∧ a₁ ^ 2 * a = a₃ ∧ a₃ ^ 3 = 1 ∧
      a₁ * (a₁ * a * a₃ ^ 2) = 1 ∧ a₃ * a₃ ^ 2 = 1 ∧
      (3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a) = 1 := by
  intro mkD a₁ a₃ a inv3
  have hr1 : a₃ ^ 2 + a₃ + 1 = 0 := by
    have h0 : mkD (X 1 ^ 2 + X 1 + 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
    simpa [a₃, map_add, map_pow, map_one] using h0
  have hr2 : a₁ ^ 2 * a = a₃ := sub_eq_zero.mp <| by
    have h0 : mkD (X 0 ^ 2 * X 2 - X 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
    simpa [a₁, a₃, a, map_sub, map_mul, map_pow] using h0
  have ha3_3 : a₃ ^ 3 = 1 := by linear_combination (a₃ - 1) * hr1
  have h13 : (3 : ex4'2D) * inv3 = 1 := ex4'2D_three_mul_inv3
  refine ⟨hr1, hr2, ha3_3, ?_, by linear_combination ha3_3, ?_⟩
  · linear_combination a₃ ^ 2 * hr2 + ha3_3
  · calc (3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a)
        = (3 * inv3) * ((a₁ ^ 2 * a) * a₃ ^ 2) := by ring
      _ = 1 := by rw [h13, one_mul, hr2]; linear_combination ha3_3

/-- Canonical `ex4'2D`-algebra morphism `ex4'2D →ₐ[cuspLocalRing] ex4TargetRing` sending
`(a₁, a₃, a) ↦ (ex4a1, ex4a3, ex4a3 / ex4a1²)`. -/
noncomputable def ex4'2DToTarget : ex4'2D →ₐ[cuspLocalRing] ex4TargetRing :=
  let a : ex4Field := ex4a3 / ex4a1 ^ 2
  let ha1 : ex4a1 ≠ 0 := by simpa using ex4_a1_a2_algIndep.ne_zero 0
  let ha_rel : ex4a1 ^ 2 * a - ex4a3 = 0 := by dsimp only [a]; field_simp [ha1]; ring
  Ideal.Quotient.liftₐ ex4'2DIdeal
    (aeval ![algebraMap ex4Field ex4TargetRing ex4a1, algebraMap ex4Field ex4TargetRing ex4a3,
      algebraMap ex4Field ex4TargetRing a]) fun p hp ↦ by
    have hker : ex4'2DIdeal ≤ RingHom.ker
        (aeval ![algebraMap ex4Field ex4TargetRing ex4a1, algebraMap ex4Field ex4TargetRing ex4a3,
          algebraMap ex4Field ex4TargetRing a] :
          MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing).toRingHom := by
      have hdi : ex4'2DIdeal = Ideal.span {X 1 ^ 2 + X 1 + 1, X 0 ^ 2 * X 2 - X 1} := rfl
      rw [hdi, Ideal.span_le]
      rintro q (rfl | rfl)
      · change aeval _ (X 1 ^ 2 + X 1 + 1) = 0
        have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
        simpa [map_add, map_pow, map_one] using h
      · change aeval _ (X 0 ^ 2 * X 2 - X 1) = 0
        have h := congrArg (algebraMap ex4Field ex4TargetRing) ha_rel
        simpa [map_sub, map_mul, map_pow] using h
    exact hker hp

/-- `y' = (a₁ x₂, a₁ a₃ x₂, a₁ ∑_{i=0}^{12} x₁^i/i!, -1/(3 a₁² a₃²))` in `ex 4'.3`
(`main.tex:750-757`). -/
@[expose] noncomputable def sec5Ex4'3YPrime : Fin 4 → ex4'2D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
  let a₁ : ex4'2D := mkD (X 0)
  let a₃ : ex4'2D := mkD (X 1)
  let a : ex4'2D := mkD (X 2)
  let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
  let x₁ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX1
  let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
  let y₃ : ex4'2D := a₁ * ∑ i ∈ Finset.range 13,
    algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / (Nat.factorial i : ℚ))) *
      x₁ ^ i
  ![a₁ * x₂, a₁ * a₃ * x₂, y₃, -(inv3 * a)]

/-- Linear relations `h₁..h₄` of `ex 4'.3` (`main.tex:750-757`). -/
@[expose] noncomputable def sec5Ex4'3HPoly : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
  let a₁ : ex4'2D := mkD (X 0)
  let a₃ : ex4'2D := mkD (X 1)
  let a : ex4'2D := mkD (X 2)
  let a₁Inv : ex4'2D := a₁ * a * a₃ ^ 2
  let a₃Inv : ex4'2D := a₃ ^ 2
  let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
  let inv9 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 9))
  let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
  let h₁ : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D :=
    X (Sum.inl 0) - C (x₂ ^ 8) * X (Sum.inr 2) - C (sec5Ex4'3YPrime 0)
  let h₂ : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D :=
    X (Sum.inl 1) + C (inv3 * x₂ ^ 6 * a) * X (Sum.inr 0) -
      C (x₂ ^ 8 * a₃Inv ^ 2) * X (Sum.inr 2) - C (sec5Ex4'3YPrime 1)
  let h₃ : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D :=
    X (Sum.inl 2) - C (x₂ ^ 8) * X (Sum.inr 1) - C (sec5Ex4'3YPrime 2)
  let h₄ : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D :=
    X (Sum.inl 3) + C (2 * inv9 * x₂ ^ 5 * a₁Inv ^ 5 * a₃Inv ^ 5) * X (Sum.inr 0) -
      C (2 * inv3 * x₂ ^ 7 * a₁Inv ^ 3 * a₃Inv ^ 5) * X (Sum.inr 2) +
      C (inv3 * x₂ ^ 6 * a) * X (Sum.inr 3) - C (sec5Ex4'3YPrime 3)
  ![h₁, h₂, h₃, h₄]

/-- Quadratic remainder `Q₁` of `ex 4'.3` (`main.tex:763-769`). -/
@[expose] noncomputable def sec5Ex4'3Q1 : MvPolynomial (Fin 4) ex4'2D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
  let a₁ : ex4'2D := mkD (X 0)
  let a₃ : ex4'2D := mkD (X 1)
  let a : ex4'2D := mkD (X 2)
  let a₁Inv : ex4'2D := a₁ * a * a₃ ^ 2
  let a₃Inv : ex4'2D := a₃ ^ 2
  let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
  let inv27 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 27))
  let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
  C (inv27 * x₂ ^ 10 * a ^ 3) * X 0 ^ 3 -
    C (inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6) * X 0 ^ 2 * X 2 +
    C (x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6) * X 0 * X 2 ^ 2 +
    C ((a₃ ^ 6 - 1) * x₂ ^ 16 * a₃Inv ^ 6) * X 2 ^ 3 -
    C (inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3) * X 0 ^ 2 +
    C (2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3) * X 0 * X 2 +
    C ((3 * a₁ * a₃ ^ 3 - 3 * a₁) * x₂ ^ 9 * a₃Inv ^ 3) * X 2 ^ 2

/-- Corrected quadratic remainder `Q₂` of `ex 4'.3` (`main.tex:771-782`, replacing typos
`2 a x₂⁹` with `2 x₂⁹` and `a₁75` with `a₁⁷`). -/
@[expose] noncomputable def sec5Ex4'3Q2 : MvPolynomial (Fin 4) ex4'2D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
  let a₁ : ex4'2D := mkD (X 0)
  let a₃ : ex4'2D := mkD (X 1)
  let a : ex4'2D := mkD (X 2)
  let a₁Inv : ex4'2D := a₁ * a * a₃ ^ 2
  let a₃Inv : ex4'2D := a₃ ^ 2
  let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
  let inv9 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 9))
  let inv27 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 27))
  let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
  C (2 * inv27 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9) * X 0 ^ 3 -
    C (2 * inv3 * x₂ ^ 11 * a₁Inv ^ 7 * a₃Inv ^ 9) * X 0 ^ 2 * X 2 +
    C (2 * x₂ ^ 13 * a₁Inv ^ 5 * a₃Inv ^ 9) * X 0 * X 2 ^ 2 -
    C (2 * x₂ ^ 15 * a₁Inv ^ 3 * a₃Inv ^ 9) * X 2 ^ 3 +
    C (inv9 * x₂ ^ 10 * a ^ 3) * X 0 ^ 2 * X 3 -
    C (2 * inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6) * X 0 * X 2 * X 3 +
    C (x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6) * X 2 ^ 2 * X 3 -
    C (inv3 * x₂ ^ 4 * a ^ 3) * X 0 ^ 2 +
    C (2 * x₂ ^ 6 * a₁Inv ^ 4 * a₃Inv ^ 6) * X 0 * X 2 -
    C (3 * x₂ ^ 8 * a₁Inv ^ 2 * a₃Inv ^ 6) * X 2 ^ 2 -
    C (2 * inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3) * X 0 * X 3 +
    C (2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3) * X 2 * X 3

@[elab_as_elim]
private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i <;> assumption

@[elab_as_elim]
private lemma fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i <;> assumption

private noncomputable abbrev sec5Ex4'3MkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D :=
  Ideal.Quotient.mk ex4'2DIdeal
private noncomputable abbrev sec5Ex4'3A1 : ex4'2D := sec5Ex4'3MkD (X 0)
private noncomputable abbrev sec5Ex4'3A3 : ex4'2D := sec5Ex4'3MkD (X 1)
private noncomputable abbrev sec5Ex4'3A : ex4'2D := sec5Ex4'3MkD (X 2)
private noncomputable abbrev sec5Ex4'3A1Inv : ex4'2D :=
  sec5Ex4'3A1 * sec5Ex4'3A * sec5Ex4'3A3 ^ 2
private noncomputable abbrev sec5Ex4'3A3Inv : ex4'2D := sec5Ex4'3A3 ^ 2
private noncomputable abbrev sec5Ex4'3Inv3 : ex4'2D :=
  algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
private noncomputable abbrev sec5Ex4'3Inv9 : ex4'2D :=
  algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 9))
private noncomputable abbrev sec5Ex4'3Inv27 : ex4'2D :=
  algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 27))

private lemma ex4'2D_a_split :
    sec5Ex4'3A = sec5Ex4'3A1Inv ^ 2 * sec5Ex4'3A3Inv ^ 2 := by
  have ha1 : sec5Ex4'3A1 * sec5Ex4'3A1Inv = 1 := ex4'2D_relations.2.2.2.1
  have ha3 : sec5Ex4'3A3 * sec5Ex4'3A3Inv = 1 := ex4'2D_relations.2.2.2.2.1
  have hr2 : sec5Ex4'3A1 ^ 2 * sec5Ex4'3A = sec5Ex4'3A3 := ex4'2D_relations.2.1
  have ha3_3 : sec5Ex4'3A3 ^ 3 = 1 := ex4'2D_relations.2.2.1
  calc sec5Ex4'3A
      = sec5Ex4'3A * (sec5Ex4'3A1 * sec5Ex4'3A1Inv) ^ 2 *
          (sec5Ex4'3A3 * sec5Ex4'3A3Inv) ^ 2 := by rw [ha1, ha3]; ring
    _ = ((sec5Ex4'3A1 ^ 2 * sec5Ex4'3A) * sec5Ex4'3A3 ^ 2) *
          sec5Ex4'3A1Inv ^ 2 * sec5Ex4'3A3Inv ^ 2 := by ring
    _ = sec5Ex4'3A1Inv ^ 2 * sec5Ex4'3A3Inv ^ 2 := by
        rw [hr2]; linear_combination sec5Ex4'3A1Inv ^ 2 * sec5Ex4'3A3Inv ^ 2 * ha3_3

private lemma ex4'2D_a1a3_step (k m : ℕ) :
    sec5Ex4'3A1 * sec5Ex4'3A3 * sec5Ex4'3A1Inv ^ (k + 1) * sec5Ex4'3A3Inv ^ (m + 1) =
      sec5Ex4'3A1Inv ^ k * sec5Ex4'3A3Inv ^ m := by
  have ha1 : sec5Ex4'3A1 * sec5Ex4'3A1Inv = 1 := ex4'2D_relations.2.2.2.1
  have ha3 : sec5Ex4'3A3 * sec5Ex4'3A3Inv = 1 := ex4'2D_relations.2.2.2.2.1
  calc sec5Ex4'3A1 * sec5Ex4'3A3 * sec5Ex4'3A1Inv ^ (k + 1) * sec5Ex4'3A3Inv ^ (m + 1)
      = (sec5Ex4'3A1 * sec5Ex4'3A1Inv) * (sec5Ex4'3A3 * sec5Ex4'3A3Inv) *
          sec5Ex4'3A1Inv ^ k * sec5Ex4'3A3Inv ^ m := by ring
    _ = sec5Ex4'3A1Inv ^ k * sec5Ex4'3A3Inv ^ m := by rw [ha1, ha3, one_mul, one_mul]

private lemma sec5Ex4'3G'_def' (R : Type*) [CommRing R] :
    sec5Ex4'3G' R = Matrix.of ![![0, 0, 9 * X 1 ^ 4, 0],
      ![-3 * X 1 ^ 2, 0, 9 * X 0 ^ 2 * X 1 ^ 2, 0],
      ![0, 9 * X 1 ^ 4, 0, 0],
      ![6 * X 1 * X 3, 0, -18 * X 0 ^ 2 * X 1 * X 3, -3 * X 1 ^ 2]] := rfl

private lemma sec5Ex4'3G_def' (R : Type*) [CommRing R] :
    sec5Ex4'3G R = (X 3 ^ 2 : MvPolynomial (Fin 4) R) • sec5Ex4'3G' R := rfl

private lemma sec5Ex4'3_G₀ :
    let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
    let a₁ : ex4'2D := mkD (X 0)
    let a₃ : ex4'2D := mkD (X 1)
    let a : ex4'2D := mkD (X 2)
    let a₁Inv : ex4'2D := a₁ * a * a₃ ^ 2
    let a₃Inv : ex4'2D := a₃ ^ 2
    let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
    let inv9 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 9))
    let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
    let G₀ : Matrix (Fin 4) (Fin 4) ex4'2D := (sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)
    ∀ i j : Fin 4, G₀ i j = ![![0, 0, x₂ ^ 4, 0],
      ![-(inv3 * x₂ ^ 2 * a), 0, x₂ ^ 4 * a₃Inv ^ 2, 0],
      ![0, x₂ ^ 4, 0, 0],
      ![-(2 * inv9 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5), 0,
        2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5, -(inv3 * x₂ ^ 2 * a)]] i j := by
  intro mkD a₁ a₃ a a₁Inv a₃Inv inv3 inv9 x₂ G₀ i j
  have hrel := ex4'2D_relations
  have hr2 : a₁ ^ 2 * a = a₃ := hrel.2.1
  have ha3_3 : a₃ ^ 3 = 1 := hrel.2.2.1
  have ha1_inv : a₁ * a₁Inv = 1 := hrel.2.2.2.1
  have ha3_inv : a₃ * a₃Inv = 1 := hrel.2.2.2.2.1
  have hy4_inv : (3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a) = 1 := hrel.2.2.2.2.2
  have h13 : (3 : ex4'2D) * inv3 = 1 := ex4'2D_three_mul_inv3
  have hinv9 : inv9 = inv3 ^ 2 := by
    have hq : algebraMap ℚ cuspLocalRing (1 / 9) = algebraMap ℚ cuspLocalRing (1 / 3) ^ 2 := by
      rw [← map_pow]; norm_num
    dsimp only [inv9, inv3]; rw [hq, map_pow]
  have ha_split : a = a₁Inv ^ 2 * a₃Inv ^ 2 := by
    calc a = a * (a₁ * a₁Inv) ^ 2 * (a₃ * a₃Inv) ^ 2 := by rw [ha1_inv, ha3_inv]; ring
      _ = ((a₁ ^ 2 * a) * a₃ ^ 2) * a₁Inv ^ 2 * a₃Inv ^ 2 := by ring
      _ = a₁Inv ^ 2 * a₃Inv ^ 2 := by rw [hr2]; linear_combination a₁Inv ^ 2 * a₃Inv ^ 2 * ha3_3
  have hy0 : sec5Ex4'3YPrime 0 = a₁ * x₂ := rfl
  have hy1 : sec5Ex4'3YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hy3 : sec5Ex4'3YPrime 3 = -(inv3 * a) := rfl
  have hdiag : (-(inv3 * a)) ^ 2 * (-3 * (a₁ * a₃ * x₂) ^ 2) = -(inv3 * x₂ ^ 2 * a) := by
    linear_combination -x₂ ^ 2 * inv3 * a * hy4_inv
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    simp only [G₀, sec5Ex4'3G_def', sec5Ex4'3G'_def', Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, map_mul, map_pow, map_ofNat, map_zero, eval_X,
      neg_mul, mul_neg, mul_zero]
  · rw [hy1, hy3]
    rw [show (-(inv3 * a)) ^ 2 * (9 * (a₁ * a₃ * x₂) ^ 4) =
      x₂ ^ 4 * ((3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a)) ^ 2 by ring, hy4_inv, one_pow, mul_one]
  · rw [hy1, hy3]; linear_combination hdiag
  · rw [hy0, hy1, hy3]
    have hid : (9 * inv3 ^ 2) * (a₁ * a₃ * a) ^ 2 * a₁ ^ 2 = a₃Inv ^ 2 := by
      rw [show 9 * inv3 ^ 2 = (3 * inv3) ^ 2 by ring, h13, one_pow, one_mul,
        show (a₁ * a₃ * a) ^ 2 * a₁ ^ 2 = (a₁ ^ 2 * a) ^ 2 * a₃ ^ 2 by ring, hr2]
      dsimp only [a₃Inv]; ring
    rw [← hid]; ring
  · rw [hy1, hy3]
    rw [show (-(inv3 * a)) ^ 2 * (9 * (a₁ * a₃ * x₂) ^ 4) =
      x₂ ^ 4 * ((3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a)) ^ 2 by ring, hy4_inv, one_pow, mul_one]
  · rw [hy1, hy3, hinv9, ha_split]
    have hs : (a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 * a₁ * a₃ = a₁Inv ^ 5 * a₃Inv ^ 5 := by
      calc (a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 * a₁ * a₃
          = (a₁ * a₁Inv) * (a₃ * a₃Inv) * a₁Inv ^ 5 * a₃Inv ^ 5 := by ring
        _ = a₁Inv ^ 5 * a₃Inv ^ 5 := by rw [ha1_inv, ha3_inv, one_mul, one_mul]
    calc (-(inv3 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 *
          (6 * (a₁ * a₃ * x₂) * -(inv3 * (a₁Inv ^ 2 * a₃Inv ^ 2)))
        = -2 * inv3 ^ 2 * x₂ * (3 * inv3) * ((a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 * a₁ * a₃) := by ring
      _ = -(2 * inv3 ^ 2 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5) := by rw [h13, mul_one, hs]; ring
  · have hs : (a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 * a₁ ^ 3 * a₃ = a₁Inv ^ 3 * a₃Inv ^ 5 := by
      calc (a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 * a₁ ^ 3 * a₃
          = (a₁ * a₁Inv) ^ 3 * (a₃ * a₃Inv) * a₁Inv ^ 3 * a₃Inv ^ 5 := by ring
        _ = a₁Inv ^ 3 * a₃Inv ^ 5 := by rw [ha1_inv, ha3_inv]; ring
    rw [hy0, hy1, hy3, ha_split]
    calc -((-(inv3 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 *
            (18 * (a₁ * x₂) ^ 2 * (a₁ * a₃ * x₂) * -(inv3 * (a₁Inv ^ 2 * a₃Inv ^ 2))))
        = 2 * inv3 * x₂ ^ 3 * (3 * inv3) ^ 2 *
            ((a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 * a₁ ^ 3 * a₃) := by ring
      _ = 2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5 := by rw [h13, one_pow, mul_one, hs]; ring
  · rw [hy1, hy3]; linear_combination hdiag

private noncomputable abbrev sec5Ex4'3G₀Mat : Matrix (Fin 4) (Fin 4) ex4'2D :=
  let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
  ![![0, 0, x₂ ^ 4, 0],
    ![-(sec5Ex4'3Inv3 * x₂ ^ 2 * sec5Ex4'3A), 0, x₂ ^ 4 * sec5Ex4'3A3Inv ^ 2, 0],
    ![0, x₂ ^ 4, 0, 0],
    ![-(2 * sec5Ex4'3Inv9 * x₂ * sec5Ex4'3A1Inv ^ 5 * sec5Ex4'3A3Inv ^ 5), 0,
      2 * sec5Ex4'3Inv3 * x₂ ^ 3 * sec5Ex4'3A1Inv ^ 3 * sec5Ex4'3A3Inv ^ 5,
      -(sec5Ex4'3Inv3 * x₂ ^ 2 * sec5Ex4'3A)]]

private lemma sec5Ex4'3_G₀_apply (i j : Fin 4) :
    ((sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)) i j = sec5Ex4'3G₀Mat i j :=
  sec5Ex4'3_G₀ i j

private lemma sec5Ex4'3_hH_eq :
    let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
    let G₀ : Matrix (Fin 4) (Fin 4) ex4'2D := (sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)
    ∀ k : Fin 4, scaledTaylorH 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ k = sec5Ex4'3HPoly k := by
  intro x₂ G₀ k
  let a : ex4'2D := sec5Ex4'3A; let a₁Inv : ex4'2D := sec5Ex4'3A1Inv
  let a₃Inv : ex4'2D := sec5Ex4'3A3Inv; let inv3 : ex4'2D := sec5Ex4'3Inv3
  let inv9 : ex4'2D := sec5Ex4'3Inv9
  have hG₀ : ∀ i j : Fin 4, G₀ i j = sec5Ex4'3G₀Mat i j := sec5Ex4'3_G₀_apply
  rw [scaledTaylorH_def]
  induction k using fin4_elim
  · have hp0 : sec5Ex4'3HPoly 0 =
        X (Sum.inl 0) - C (x₂ ^ 8) * X (Sum.inr 2) - C (sec5Ex4'3YPrime 0) := rfl
    rw [hp0, Fin.sum_univ_four, show G₀ 0 0 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 2 = x₂ ^ 4 from by rw [hG₀]; rfl,
      show G₀ 0 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, zero_add, C_1, one_mul, ← mul_assoc, ← map_mul]
    rw [show x₂ ^ 4 * x₂ ^ 4 = x₂ ^ 8 by ring]; ring
  · have hp1 : sec5Ex4'3HPoly 1 = X (Sum.inl 1) + C (inv3 * x₂ ^ 6 * a) * X (Sum.inr 0) -
        C (x₂ ^ 8 * a₃Inv ^ 2) * X (Sum.inr 2) - C (sec5Ex4'3YPrime 1) := rfl
    rw [hp1, Fin.sum_univ_four, show G₀ 1 0 = -(inv3 * x₂ ^ 2 * a) from by rw [hG₀]; rfl,
      show G₀ 1 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 1 2 = x₂ ^ 4 * a₃Inv ^ 2 from by rw [hG₀]; rfl,
      show G₀ 1 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, C_1, one_mul, mul_add, ← mul_assoc, ← map_mul]
    rw [show x₂ ^ 4 * -(inv3 * x₂ ^ 2 * a) = -(inv3 * x₂ ^ 6 * a) by ring,
      show x₂ ^ 4 * x₂ ^ 4 * a₃Inv ^ 2 = x₂ ^ 8 * a₃Inv ^ 2 by ring, map_neg]
    ring
  · have hp2 : sec5Ex4'3HPoly 2 =
        X (Sum.inl 2) - C (x₂ ^ 8) * X (Sum.inr 1) - C (sec5Ex4'3YPrime 2) := rfl
    rw [hp2, Fin.sum_univ_four, show G₀ 2 0 = 0 from by rw [hG₀]; rfl,
      show G₀ 2 1 = x₂ ^ 4 from by rw [hG₀]; rfl,
      show G₀ 2 2 = 0 from by rw [hG₀]; rfl,
      show G₀ 2 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, zero_add, C_1, one_mul, ← mul_assoc, ← map_mul]
    rw [show x₂ ^ 4 * x₂ ^ 4 = x₂ ^ 8 by ring]; ring
  · have hp3 : sec5Ex4'3HPoly 3 =
        X (Sum.inl 3) + C (2 * inv9 * x₂ ^ 5 * a₁Inv ^ 5 * a₃Inv ^ 5) * X (Sum.inr 0) -
          C (2 * inv3 * x₂ ^ 7 * a₁Inv ^ 3 * a₃Inv ^ 5) * X (Sum.inr 2) +
          C (inv3 * x₂ ^ 6 * a) * X (Sum.inr 3) - C (sec5Ex4'3YPrime 3) := rfl
    rw [hp3, Fin.sum_univ_four,
      show G₀ 3 0 = -(2 * inv9 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5) from by rw [hG₀]; rfl,
      show G₀ 3 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 3 2 = 2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5 from by rw [hG₀]; rfl,
      show G₀ 3 3 = -(inv3 * x₂ ^ 2 * a) from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, C_1, one_mul, mul_add, ← mul_assoc, ← map_mul]
    rw [show x₂ ^ 4 * -(2 * inv9 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5) =
        -(2 * inv9 * x₂ ^ 5 * a₁Inv ^ 5 * a₃Inv ^ 5) by ring,
      show x₂ ^ 4 * 2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5 =
        2 * inv3 * x₂ ^ 7 * a₁Inv ^ 3 * a₃Inv ^ 5 by ring,
      show x₂ ^ 4 * -(inv3 * x₂ ^ 2 * a) = -(inv3 * x₂ ^ 6 * a) by ring, map_neg, map_neg]
    ring

private lemma sec5Ex4'3_Q1 :
    let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
    let G₀ : Matrix (Fin 4) (Fin 4) ex4'2D := (sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)
    taylorScaledQuadRemainder 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ 3 (X 0 ^ 3 - X 1 ^ 3) =
      sec5Ex4'3Q1 := by
  intro x₂ G₀
  let a₁ := sec5Ex4'3A1; let a₃ := sec5Ex4'3A3; let a := sec5Ex4'3A
  let a₁Inv := sec5Ex4'3A1Inv; let a₃Inv : ex4'2D := a₃ ^ 2
  let inv3 := sec5Ex4'3Inv3; let inv9 := sec5Ex4'3Inv9; let inv27 := sec5Ex4'3Inv27
  have ha3_3 : a₃ ^ 3 = 1 := ex4'2D_relations.2.2.1
  have h13 : (3 : ex4'2D) * inv3 = 1 := ex4'2D_three_mul_inv3
  have hinv27 : inv27 = inv3 ^ 3 := by
    have hq : algebraMap ℚ cuspLocalRing (1 / 27) = algebraMap ℚ cuspLocalRing (1 / 3) ^ 3 := by
      rw [← map_pow]; norm_num
    dsimp only [inv27, inv3, sec5Ex4'3Inv27, sec5Ex4'3Inv3]; rw [hq, map_pow]
  have ha_split : a = a₁Inv ^ 2 * a₃Inv ^ 2 := ex4'2D_a_split
  have ha1a3_step (k m : ℕ) :
      a₁ * a₃ * a₁Inv ^ (k + 1) * a₃Inv ^ (m + 1) = a₁Inv ^ k * a₃Inv ^ m :=
    ex4'2D_a1a3_step k m
  have hy0 : sec5Ex4'3YPrime 0 = a₁ * x₂ := rfl
  have hy1 : sec5Ex4'3YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hG₀ : ∀ i j : Fin 4, G₀ i j = sec5Ex4'3G₀Mat i j := sec5Ex4'3_G₀_apply
  have htf1 : taylor sec5Ex4'3YPrime (X 0 ^ 3 - X 1 ^ 3 : MvPolynomial (Fin 4) ex4'2D) =
      (C (sec5Ex4'3YPrime 0 ^ 3 - sec5Ex4'3YPrime 1 ^ 3) +
        ∑ k : Fin 4, C (![3 * sec5Ex4'3YPrime 0 ^ 2, -3 * sec5Ex4'3YPrime 1 ^ 2, 0, 0] k) * X k) +
        (monomial (Finsupp.single 0 2) (3 * sec5Ex4'3YPrime 0) +
          monomial (Finsupp.single 1 2) (-(3 * sec5Ex4'3YPrime 1)) +
          monomial (Finsupp.single 0 3) 1 + monomial (Finsupp.single 1 3) (-1)) := by
    have hv2 : (![3 * sec5Ex4'3YPrime 0 ^ 2, -3 * sec5Ex4'3YPrime 1 ^ 2, 0, 0] :
        Fin 4 → ex4'2D) 2 = 0 := rfl
    have hv3 : (![3 * sec5Ex4'3YPrime 0 ^ 2, -3 * sec5Ex4'3YPrime 1 ^ 2, 0, 0] :
        Fin 4 → ex4'2D) 3 = 0 := rfl
    have hm02 : monomial (Finsupp.single (0 : Fin 4) 2) (3 * sec5Ex4'3YPrime 0) =
        C (3 * sec5Ex4'3YPrime 0) * X 0 ^ 2 := by rw [← C_mul_X_pow_eq_monomial]
    have hm12 : monomial (Finsupp.single (1 : Fin 4) 2) (-(3 * sec5Ex4'3YPrime 1)) =
        C (-(3 * sec5Ex4'3YPrime 1)) * X 1 ^ 2 := by rw [← C_mul_X_pow_eq_monomial]
    have hm03 : monomial (Finsupp.single (0 : Fin 4) 3) (1 : ex4'2D) = X 0 ^ 3 := by
      rw [X_pow_eq_monomial]
    have hm13 : monomial (Finsupp.single (1 : Fin 4) 3) (-1 : ex4'2D) = -(X 1 ^ 3) := by
      rw [← C_mul_X_pow_eq_monomial, map_neg, map_one, neg_one_mul]
    simp only [map_sub, map_pow, taylor_X, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, hv2, hv3, C_0, zero_mul, add_zero, hm02, hm12, hm03, hm13,
      map_neg, map_mul, map_ofNat]
    ring
  have hrow0 : ∑ j : Fin 4, C (G₀ 0 j) * X j = C (x₂ ^ 4) * X 2 := by
    rw [Fin.sum_univ_four, show G₀ 0 0 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 2 = x₂ ^ 4 from by rw [hG₀]; rfl,
      show G₀ 0 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, zero_add]
  have hrow1 : ∑ j : Fin 4, C (G₀ 1 j) * X j =
      C (-(inv3 * x₂ ^ 2 * a)) * X 0 + C (x₂ ^ 4 * a₃Inv ^ 2) * X 2 := by
    rw [Fin.sum_univ_four, show G₀ 1 0 = -(inv3 * x₂ ^ 2 * a) from by rw [hG₀]; rfl,
      show G₀ 1 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 1 2 = x₂ ^ 4 * a₃Inv ^ 2 from by rw [hG₀]; rfl,
      show G₀ 1 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero]
  rw [taylorScaledQuadRemainder_eq_quadTrunc, htf1, taylorQuadTrunc_add,
    taylorQuadTrunc_of_totalDegree_le_one _ _ _ _ (totalDegree_linear_form _ _), zero_add,
    taylorQuadTrunc_add, taylorQuadTrunc_add, taylorQuadTrunc_add,
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp)]
  simp only [Finsupp.sum_single_index, Finsupp.single_apply, Fin.prod_univ_four,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, pow_zero, mul_one, pow_one,
    Nat.sub_self, one_mul, show 3 - 2 = 1 by rfl]
  rw [hrow0, hrow1, hy0, hy1]
  have h_x02 : inv27 * x₂ ^ 10 * a ^ 3 = -(1 * x₂ ^ 4) * (-(inv3 * x₂ ^ 2 * a)) ^ 3 := by
    rw [hinv27]; ring
  have h_x02_2 : -(inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6) =
      -(1 * x₂ ^ 4) * (3 * (-(inv3 * x₂ ^ 2 * a)) ^ 2 * (x₂ ^ 4 * a₃Inv ^ 2)) := by
    rw [ha_split]
    calc -(inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6)
        = -x₂ ^ 12 * inv3 * (3 * inv3) * a₁Inv ^ 4 * a₃Inv ^ 6 := by rw [h13]; ring
      _ = -(1 * x₂ ^ 4) * (3 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 *
            (x₂ ^ 4 * a₃Inv ^ 2)) := by ring
  have h_x0_22 : x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6 =
      -(1 * x₂ ^ 4) * (3 * (-(inv3 * x₂ ^ 2 * a)) * (x₂ ^ 4 * a₃Inv ^ 2) ^ 2) := by
    rw [ha_split]
    calc x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6
        = x₂ ^ 14 * (3 * inv3) * a₁Inv ^ 2 * a₃Inv ^ 6 := by rw [h13]; ring
      _ = -(1 * x₂ ^ 4) * (3 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) *
            (x₂ ^ 4 * a₃Inv ^ 2) ^ 2) := by ring
  have h_x23 : (a₃ ^ 6 - 1) * x₂ ^ 16 * a₃Inv ^ 6 =
      1 * x₂ ^ 4 * (x₂ ^ 4) ^ 3 + -(1 * x₂ ^ 4) * (x₂ ^ 4 * a₃Inv ^ 2) ^ 3 := by
    have ha3inv_6 : a₃Inv ^ 6 = 1 := by
      rw [show a₃Inv ^ 6 = (a₃ ^ 3) ^ 4 by dsimp only [a₃Inv]; ring, ha3_3, one_pow]
    have hz1 : a₃ ^ 6 = 1 := by linear_combination (a₃ ^ 3 + 1) * ha3_3
    rw [show 1 * x₂ ^ 4 * (x₂ ^ 4) ^ 3 + -(1 * x₂ ^ 4) * (x₂ ^ 4 * a₃Inv ^ 2) ^ 3 =
        x₂ ^ 16 * (1 - a₃Inv ^ 6) by ring, ha3inv_6, hz1]
    ring
  have h_x0_2 : -(inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3) =
      -(3 * (a₁ * a₃ * x₂)) * (-(inv3 * x₂ ^ 2 * a)) ^ 2 := by
    rw [ha_split]
    calc -(inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3)
        = -x₂ ^ 5 * inv3 * (3 * inv3) * (a₁ * a₃ * a₁Inv ^ 4 * a₃Inv ^ 4) := by
            rw [h13, mul_one, ha1a3_step 3 3]; ring
      _ = -(3 * (a₁ * a₃ * x₂)) * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 := by ring
  have h_x0x2 : 2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3 =
      -(3 * (a₁ * a₃ * x₂)) * (2 * (-(inv3 * x₂ ^ 2 * a)) * (x₂ ^ 4 * a₃Inv ^ 2)) := by
    rw [ha_split]
    calc 2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3
        = 2 * x₂ ^ 7 * (3 * inv3) * (a₁ * a₃ * a₁Inv ^ 2 * a₃Inv ^ 4) := by
            rw [h13, mul_one, ha1a3_step 1 3]; ring
      _ = -(3 * (a₁ * a₃ * x₂)) * (2 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) *
            (x₂ ^ 4 * a₃Inv ^ 2)) := by ring
  have h_x22 : (3 * a₁ * a₃ ^ 3 - 3 * a₁) * x₂ ^ 9 * a₃Inv ^ 3 =
      3 * (a₁ * x₂) * (x₂ ^ 4) ^ 2 + -(3 * (a₁ * a₃ * x₂)) * (x₂ ^ 4 * a₃Inv ^ 2) ^ 2 := by
    have ha34 : a₃ * a₃Inv ^ 4 = 1 := by
      rw [show a₃ * a₃Inv ^ 4 = (a₃ ^ 3) ^ 3 by dsimp only [a₃Inv]; ring, ha3_3, one_pow]
    have hz : 3 * a₁ * a₃ ^ 3 - 3 * a₁ = 0 := by linear_combination 3 * a₁ * ha3_3
    rw [hz, zero_mul, zero_mul]
    calc (0 : ex4'2D) = 3 * a₁ * x₂ ^ 9 * (1 - a₃ * a₃Inv ^ 4) := by rw [ha34, sub_self, mul_zero]
      _ = 3 * (a₁ * x₂) * (x₂ ^ 4) ^ 2 + -(3 * (a₁ * a₃ * x₂)) * (x₂ ^ 4 * a₃Inv ^ 2) ^ 2 := by
          ring
  rw [show sec5Ex4'3Q1 = C (inv27 * x₂ ^ 10 * a ^ 3) * X 0 ^ 3 +
      C (-(inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6)) * X 0 ^ 2 * X 2 +
      C (x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6) * X 0 * X 2 ^ 2 +
      C ((a₃ ^ 6 - 1) * x₂ ^ 16 * a₃Inv ^ 6) * X 2 ^ 3 +
      C (-(inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3)) * X 0 ^ 2 +
      C (2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3) * X 0 * X 2 +
      C ((3 * a₁ * a₃ ^ 3 - 3 * a₁) * x₂ ^ 9 * a₃Inv ^ 3) * X 2 ^ 2 by
    dsimp only [sec5Ex4'3Q1, x₂, a₁, a₃, a, a₁Inv, a₃Inv, inv3, inv27, sec5Ex4'3A1Inv,
      sec5Ex4'3A3Inv, sec5Ex4'3Inv3, sec5Ex4'3Inv27]
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, C_1]
    dsimp only [sec5Ex4'3A1, sec5Ex4'3A3, sec5Ex4'3A]; ring]
  rw [h_x02, h_x02_2, h_x0_22, h_x23, h_x0_2, h_x0x2, h_x22]
  simp only [map_mul, map_pow, map_add, map_neg, map_ofNat, C_1]
  ring

private lemma sec5Ex4'3_Q2 :
    let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
    let G₀ : Matrix (Fin 4) (Fin 4) ex4'2D := (sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)
    taylorScaledQuadRemainder 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ 3
      (-3 * X 1 ^ 2 * X 3 - C (x₂ ^ 2)) = sec5Ex4'3Q2 := by
  intro x₂ G₀
  let a₁ : ex4'2D := sec5Ex4'3A1; let a₃ : ex4'2D := sec5Ex4'3A3
  let a : ex4'2D := sec5Ex4'3A; let a₁Inv : ex4'2D := sec5Ex4'3A1Inv
  let a₃Inv : ex4'2D := sec5Ex4'3A3Inv; let inv3 : ex4'2D := sec5Ex4'3Inv3
  let inv9 : ex4'2D := sec5Ex4'3Inv9; let inv27 : ex4'2D := sec5Ex4'3Inv27
  have h13 : (3 : ex4'2D) * inv3 = 1 := ex4'2D_three_mul_inv3
  have hinv9 : inv9 = inv3 ^ 2 := by
    have hq : algebraMap ℚ cuspLocalRing (1 / 9) = algebraMap ℚ cuspLocalRing (1 / 3) ^ 2 := by
      rw [← map_pow]; norm_num
    dsimp only [inv9, inv3, sec5Ex4'3Inv9, sec5Ex4'3Inv3]; rw [hq, map_pow]
  have hinv27 : inv27 = inv3 ^ 3 := by
    have hq : algebraMap ℚ cuspLocalRing (1 / 27) = algebraMap ℚ cuspLocalRing (1 / 3) ^ 3 := by
      rw [← map_pow]; norm_num
    dsimp only [inv27, inv3, sec5Ex4'3Inv27, sec5Ex4'3Inv3]; rw [hq, map_pow]
  have ha_split : a = a₁Inv ^ 2 * a₃Inv ^ 2 := ex4'2D_a_split
  have ha1a3_step (k m : ℕ) :
      a₁ * a₃ * a₁Inv ^ (k + 1) * a₃Inv ^ (m + 1) = a₁Inv ^ k * a₃Inv ^ m :=
    ex4'2D_a1a3_step k m
  have hy1 : sec5Ex4'3YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hy3 : sec5Ex4'3YPrime 3 = -(inv3 * a) := rfl
  have hG₀ : ∀ i j : Fin 4, G₀ i j = sec5Ex4'3G₀Mat i j := sec5Ex4'3_G₀_apply
  have hrow1 : ∑ j : Fin 4, C (G₀ 1 j) * X j =
      C (-(inv3 * x₂ ^ 2 * a)) * X 0 + C (x₂ ^ 4 * a₃Inv ^ 2) * X 2 := by
    rw [Fin.sum_univ_four,
      show G₀ 1 0 = -(inv3 * x₂ ^ 2 * a) from by rw [hG₀]; rfl,
      show G₀ 1 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 1 2 = x₂ ^ 4 * a₃Inv ^ 2 from by rw [hG₀]; rfl,
      show G₀ 1 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero]
  have hrow3 : ∑ j : Fin 4, C (G₀ 3 j) * X j =
      C (-(2 * inv9 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5)) * X 0 +
        C (2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5) * X 2 +
        C (-(inv3 * x₂ ^ 2 * a)) * X 3 := by
    rw [Fin.sum_univ_four,
      show G₀ 3 0 = -(2 * inv9 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5) from by rw [hG₀]; rfl,
      show G₀ 3 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 3 2 = 2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5 from by rw [hG₀]; rfl,
      show G₀ 3 3 = -(inv3 * x₂ ^ 2 * a) from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero]
  have hsum13 : (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1).sum (fun _ m ↦ m) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hsum123 : (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1).sum (fun _ m ↦ m) = 3 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have htf2 : taylor sec5Ex4'3YPrime (-3 * X 1 ^ 2 * X 3 - C (x₂ ^ 2) :
        MvPolynomial (Fin 4) ex4'2D) =
      (C (-3 * sec5Ex4'3YPrime 1 ^ 2 * sec5Ex4'3YPrime 3 - x₂ ^ 2) +
        ∑ k : Fin 4, C (![0, -6 * sec5Ex4'3YPrime 1 * sec5Ex4'3YPrime 3, 0,
          -3 * sec5Ex4'3YPrime 1 ^ 2] k) * X k) +
        (monomial (Finsupp.single 1 2) (-(3 * sec5Ex4'3YPrime 3)) +
          monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (-(6 * sec5Ex4'3YPrime 1)) +
          monomial (Finsupp.single 1 2 + Finsupp.single 3 1) (-3)) := by
    have hv2 : (![0, -6 * sec5Ex4'3YPrime 1 * sec5Ex4'3YPrime 3, 0,
        -3 * sec5Ex4'3YPrime 1 ^ 2] : Fin 4 → ex4'2D) 2 = 0 := rfl
    have hv3 : (![0, -6 * sec5Ex4'3YPrime 1 * sec5Ex4'3YPrime 3, 0,
        -3 * sec5Ex4'3YPrime 1 ^ 2] : Fin 4 → ex4'2D) 3 =
        -3 * sec5Ex4'3YPrime 1 ^ 2 := rfl
    have hm12 : monomial (Finsupp.single (1 : Fin 4) 2) (-(3 * sec5Ex4'3YPrime 3)) =
        C (-(3 * sec5Ex4'3YPrime 3)) * X 1 ^ 2 := by rw [← C_mul_X_pow_eq_monomial]
    have hm13 : monomial (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1)
        (-(6 * sec5Ex4'3YPrime 1)) = C (-(6 * sec5Ex4'3YPrime 1)) * (X 1 * X 3) := by
      rw [X, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
    have hm123 : monomial (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) (-3 : ex4'2D) =
        -3 * (X 1 ^ 2 * X 3) := by
      rw [show (-3 : MvPolynomial (Fin 4) ex4'2D) = C (-3) by rw [map_neg, map_ofNat],
        X_pow_eq_monomial, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
    simp only [map_sub, map_mul, map_neg, map_ofNat, map_pow, taylor_X, taylor_C,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3,
      C_0, zero_mul, add_zero, zero_add, hm12, hm13, hm123]
    ring
  rw [taylorScaledQuadRemainder_eq_quadTrunc, htf2, taylorQuadTrunc_add,
    taylorQuadTrunc_of_totalDegree_le_one _ _ _ _ (totalDegree_linear_form _ _), zero_add,
    taylorQuadTrunc_add, taylorQuadTrunc_add,
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by rw [hsum13]),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by rw [hsum123]; decide)]
  simp only [hsum13, hsum123, Finsupp.sum_single_index, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, Fin.prod_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_add, add_zero, pow_zero, mul_one, pow_one, Nat.sub_self, one_mul,
    show 3 - 2 = 1 by rfl]
  rw [hrow1, hrow3, hy1, hy3, hinv9, ha_split]
  have h3inv3 : -(3 * -(inv3 * (a₁Inv ^ 2 * a₃Inv ^ 2))) = a₁Inv ^ 2 * a₃Inv ^ 2 := by
    linear_combination (a₁Inv ^ 2 * a₃Inv ^ 2) * h13
  rw [h3inv3]
  have h2_03 : 2 * inv3 ^ 3 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9 =
      -(3 * x₂ ^ 4) * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 *
        -(2 * inv3 ^ 2 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5) := by
    linear_combination -2 * inv3 ^ 3 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9 * h13
  have h2_022 : -(2 * inv3 * x₂ ^ 11 * a₁Inv ^ 7 * a₃Inv ^ 9) =
      -(3 * x₂ ^ 4) * ((-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 *
          (2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5) +
        2 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) * (x₂ ^ 4 * a₃Inv ^ 2) *
          -(2 * inv3 ^ 2 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5)) := by
    linear_combination 2 * inv3 * x₂ ^ 11 * a₁Inv ^ 7 * a₃Inv ^ 9 * (3 * inv3 + 1) * h13
  have h2_022' : 2 * x₂ ^ 13 * a₁Inv ^ 5 * a₃Inv ^ 9 =
      -(3 * x₂ ^ 4) * (2 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) *
          (x₂ ^ 4 * a₃Inv ^ 2) * (2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5) +
        (x₂ ^ 4 * a₃Inv ^ 2) ^ 2 * -(2 * inv3 ^ 2 * x₂ * a₁Inv ^ 5 * a₃Inv ^ 5)) := by
    linear_combination -2 * x₂ ^ 13 * a₁Inv ^ 5 * a₃Inv ^ 9 * (3 * inv3 + 1) * h13
  have h2_23 : -(2 * x₂ ^ 15 * a₁Inv ^ 3 * a₃Inv ^ 9) =
      -(3 * x₂ ^ 4) * (x₂ ^ 4 * a₃Inv ^ 2) ^ 2 *
        (2 * inv3 * x₂ ^ 3 * a₁Inv ^ 3 * a₃Inv ^ 5) := by
    linear_combination 2 * x₂ ^ 15 * a₁Inv ^ 3 * a₃Inv ^ 9 * h13
  have h2_023 : inv3 ^ 2 * x₂ ^ 10 * (a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 =
      -(3 * x₂ ^ 4) * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 *
        -(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2)) := by
    linear_combination -inv3 ^ 2 * x₂ ^ 10 * (a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3 * h13
  have h2_023' : -(2 * inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6) =
      -(3 * x₂ ^ 4) * 2 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) *
        (x₂ ^ 4 * a₃Inv ^ 2) * -(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2)) := by
    linear_combination 2 * inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6 * h13
  have h2_223 : x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6 =
      -(3 * x₂ ^ 4) * (x₂ ^ 4 * a₃Inv ^ 2) ^ 2 *
        -(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2)) := by
    linear_combination -x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6 * h13
  have h2_02 : -(inv3 * x₂ ^ 4 * (a₁Inv ^ 2 * a₃Inv ^ 2) ^ 3) =
      a₁Inv ^ 2 * a₃Inv ^ 2 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) ^ 2 -
        12 * x₂ ^ 4 * inv3 ^ 3 * (a₁ * a₃ * a₁Inv ^ 7 * a₃Inv ^ 7) := by
    rw [ha1a3_step 6 6]
    linear_combination inv3 * x₂ ^ 4 * a₁Inv ^ 6 * a₃Inv ^ 6 * (4 * inv3 + 1) * h13
  have h2_02' : 2 * x₂ ^ 6 * a₁Inv ^ 4 * a₃Inv ^ 6 =
      a₁Inv ^ 2 * a₃Inv ^ 2 * (2 * (-(inv3 * x₂ ^ 2 * (a₁Inv ^ 2 * a₃Inv ^ 2))) *
          (x₂ ^ 4 * a₃Inv ^ 2)) +
        12 * x₂ ^ 6 * inv3 ^ 2 * (a₁ * a₃ * a₁Inv ^ 5 * a₃Inv ^ 7) +
        12 * x₂ ^ 6 * inv3 ^ 2 * (a₁ * a₃ * a₁Inv ^ 5 * a₃Inv ^ 7) := by
    rw [ha1a3_step 4 6]
    linear_combination -2 * x₂ ^ 6 * a₁Inv ^ 4 * a₃Inv ^ 6 * (4 * inv3 + 1) * h13
  have h2_22 : -(3 * x₂ ^ 8 * a₁Inv ^ 2 * a₃Inv ^ 6) =
      a₁Inv ^ 2 * a₃Inv ^ 2 * (x₂ ^ 4 * a₃Inv ^ 2) ^ 2 -
        12 * x₂ ^ 8 * inv3 * (a₁ * a₃ * a₁Inv ^ 3 * a₃Inv ^ 7) := by
    rw [ha1a3_step 2 6]
    linear_combination 4 * x₂ ^ 8 * a₁Inv ^ 2 * a₃Inv ^ 6 * h13
  have h2_03' : -(2 * inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3) =
      -(6 * x₂ ^ 5 * inv3 ^ 2 * (a₁ * a₃ * a₁Inv ^ 4 * a₃Inv ^ 4)) := by
    rw [ha1a3_step 3 3]; linear_combination 2 * inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3 * h13
  have h2_23' : 2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3 =
      6 * x₂ ^ 7 * inv3 * (a₁ * a₃ * a₁Inv ^ 2 * a₃Inv ^ 4) := by
    rw [ha1a3_step 1 3]; linear_combination -2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3 * h13
  rw [show sec5Ex4'3Q2 = C (2 * inv27 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9) * X 0 ^ 3 +
      C (-(2 * inv3 * x₂ ^ 11 * a₁Inv ^ 7 * a₃Inv ^ 9)) * X 0 ^ 2 * X 2 +
      C (2 * x₂ ^ 13 * a₁Inv ^ 5 * a₃Inv ^ 9) * X 0 * X 2 ^ 2 +
      C (-(2 * x₂ ^ 15 * a₁Inv ^ 3 * a₃Inv ^ 9)) * X 2 ^ 3 +
      C (inv9 * x₂ ^ 10 * a ^ 3) * X 0 ^ 2 * X 3 +
      C (-(2 * inv3 * x₂ ^ 12 * a₁Inv ^ 4 * a₃Inv ^ 6)) * X 0 * X 2 * X 3 +
      C (x₂ ^ 14 * a₁Inv ^ 2 * a₃Inv ^ 6) * X 2 ^ 2 * X 3 +
      C (-(inv3 * x₂ ^ 4 * a ^ 3)) * X 0 ^ 2 +
      C (2 * x₂ ^ 6 * a₁Inv ^ 4 * a₃Inv ^ 6) * X 0 * X 2 +
      C (-(3 * x₂ ^ 8 * a₁Inv ^ 2 * a₃Inv ^ 6)) * X 2 ^ 2 +
      C (-(2 * inv3 * x₂ ^ 5 * a₁Inv ^ 3 * a₃Inv ^ 3)) * X 0 * X 3 +
      C (2 * x₂ ^ 7 * a₁Inv * a₃Inv ^ 3) * X 2 * X 3 by
    dsimp only [sec5Ex4'3Q2, x₂, a₁, a₃, a, a₁Inv, a₃Inv, inv3, inv9, inv27, sec5Ex4'3A1Inv,
      sec5Ex4'3A3Inv, sec5Ex4'3Inv3, sec5Ex4'3Inv9, sec5Ex4'3Inv27]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    dsimp only [sec5Ex4'3A1, sec5Ex4'3A3, sec5Ex4'3A]; ring]
  rw [hinv9, hinv27, ha_split, h2_03, h2_022, h2_022', h2_23, h2_023, h2_023', h2_223,
    h2_02, h2_02', h2_22, h2_03', h2_23']
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat]
  ring

private lemma sec5Ex4'3_jac_pderiv {R : Type*} [CommRing R] (x₂ : R) :
    let f₁ : MvPolynomial (Fin 4) R := X 0 ^ 3 - X 1 ^ 3
    let f₂ : MvPolynomial (Fin 4) R := -3 * X 1 ^ 2 * X 3 - C (x₂ ^ 2)
    let f : Fin 2 → MvPolynomial (Fin 4) R := ![f₁, f₂]
    let P : MvPolynomial (Fin 4) R := 9 * X 1 ^ 4 * X 3 ^ 2
    ∀ (i : Fin 2) (j : Fin 4),
      ∑ k : Fin 4, pderiv k (f i) * sec5Ex4'3G R k j =
        if ![0, 3] i = j then P else 0 := by
  intro f₁ f₂ f P i j
  have hf2c : f₂ = C (-3) * X 1 ^ 2 * X 3 - C (x₂ ^ 2) := by
    simp [f₂, map_neg, map_ofNat]
  have hpd00 : pderiv 0 f₁ = 3 * X 0 ^ 2 := by simp [f₁, pderiv_X]
  have hpd01 : pderiv 1 f₁ = -3 * X 1 ^ 2 := by simp [f₁, pderiv_X]
  have hpd02 : pderiv 2 f₁ = 0 := by simp [f₁, pderiv_X]
  have hpd03 : pderiv 3 f₁ = 0 := by simp [f₁, pderiv_X]
  have hpd10 : pderiv 0 f₂ = 0 := by simp [hf2c, pderiv_X]
  have hpd11 : pderiv 1 f₂ = -6 * X 1 * X 3 := by
    rw [hf2c]
    simp only [Fin.isValue, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_eq_same, smul_eq_mul, mul_one, Pi.single_eq_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, derivation_C, mul_zero, add_zero, sub_zero]
    rw [map_neg, map_ofNat]; ring
  have hpd12 : pderiv 2 f₂ = 0 := by simp [hf2c, pderiv_X]
  have hpd13 : pderiv 3 f₂ = -3 * X 1 ^ 2 := by
    rw [hf2c]
    simp only [Fin.isValue, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_eq_same, smul_eq_mul, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true,
      Pi.single_eq_of_ne, derivation_C, mul_zero, add_zero, sub_zero]
    rw [map_neg, map_ofNat]; ring
  induction i using fin2_elim <;> induction j using fin4_elim
  all_goals
    try (simp [Fin.sum_univ_four, f, hpd00, hpd01, hpd02, hpd03, hpd10, hpd11, hpd12,
      hpd13, sec5Ex4'3G_def', sec5Ex4'3G'_def', P]; done)
  all_goals
    simp only [Fin.sum_univ_four, Fin.isValue, f, hpd00, hpd01, hpd02, hpd03, hpd10, hpd11,
      hpd12, hpd13, sec5Ex4'3G_def', sec5Ex4'3G'_def', P, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero]
    ring

private lemma sec5Ex4'3_hcong :
    let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
    let f₁ : MvPolynomial (Fin 4) ex4'2D := X 0 ^ 3 - X 1 ^ 3
    let f₂ : MvPolynomial (Fin 4) ex4'2D := -3 * X 1 ^ 2 * X 3 - C (x₂ ^ 2)
    let f : Fin 2 → MvPolynomial (Fin 4) ex4'2D := ![f₁, f₂]
    let g : Fin 2 → MvPolynomial (Fin 4) ex4'2D := ![sec5Ex4'3Q1 + X 0, sec5Ex4'3Q2 + X 3]
    ∀ i : Fin 2, rename Sum.inl (f i) - C (x₂ ^ 8) * rename Sum.inr (g i) ∈
      Ideal.span (Set.range sec5Ex4'3HPoly) := by
  intro x₂ f₁ f₂ f g
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
  let a₁ : ex4'2D := mkD (X 0)
  let a₃ : ex4'2D := mkD (X 1)
  let a : ex4'2D := mkD (X 2)
  let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
  have hrel := ex4'2D_relations
  have ha3_3 : a₃ ^ 3 = 1 := hrel.2.2.1
  have hy4_inv : (3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a) = 1 := hrel.2.2.2.2.2
  have hy0 : sec5Ex4'3YPrime 0 = a₁ * x₂ := rfl
  have hy1 : sec5Ex4'3YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hy3 : sec5Ex4'3YPrime 3 = -(inv3 * a) := rfl
  let P : MvPolynomial (Fin 4) ex4'2D := 9 * X 1 ^ 4 * X 3 ^ 2
  let G₀ : Matrix (Fin 4) (Fin 4) ex4'2D := (sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)
  have hf1_0 : eval sec5Ex4'3YPrime f₁ = 0 := by
    simp only [f₁, map_sub, map_pow, eval_X, hy0, hy1]
    linear_combination -(a₁ * x₂) ^ 3 * ha3_3
  have hf2_0 : eval sec5Ex4'3YPrime f₂ = 0 := by
    simp only [f₂, map_sub, map_mul, map_neg, map_ofNat, map_pow, eval_X, eval_C, hy1, hy3]
    linear_combination x₂ ^ 2 * hy4_inv
  have hP_0 : eval sec5Ex4'3YPrime P = x₂ ^ 4 := by
    simp only [P, map_mul, map_pow, map_ofNat, eval_X, hy1, hy3]
    rw [show 9 * (a₁ * a₃ * x₂) ^ 4 * (-(inv3 * a)) ^ 2 =
      x₂ ^ 4 * ((3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a)) ^ 2 by ring, hy4_inv, one_pow, mul_one]
  have hH_eq : ∀ k : Fin 4, scaledTaylorH 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ k = sec5Ex4'3HPoly k :=
    sec5Ex4'3_hH_eq
  have hjac := sec5Ex4'3_jac_pderiv x₂
  have hQ1 : taylorScaledQuadRemainder 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ 3 f₁ = sec5Ex4'3Q1 :=
    sec5Ex4'3_Q1
  have hQ2 : taylorScaledQuadRemainder 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ 3 f₂ = sec5Ex4'3Q2 :=
    sec5Ex4'3_Q2
  have hsum_set : Set.range (fun k : Fin 4 ↦ C (1 : ex4'2D) * (X (Sum.inl k) -
      C (sec5Ex4'3YPrime k)) - C (x₂ ^ 4) * ∑ j : Fin 4, C (G₀ k j) * X (Sum.inr j)) =
      Set.range sec5Ex4'3HPoly := by
    congr 1; funext k
    exact (scaledTaylorH_def 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ k).symm.trans (hH_eq k)
  have hlin_eval (i : Fin 2) :
      (∑ k : Fin 4, C (eval sec5Ex4'3YPrime (pderiv k (f i))) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D)) =
        C (x₂ ^ 4) * X (Sum.inr (![0, 3] i)) := by
    calc (∑ k : Fin 4, C (eval sec5Ex4'3YPrime (pderiv k (f i))) *
          ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D))
        = ∑ j : Fin 4, C (∑ k : Fin 4, eval sec5Ex4'3YPrime (pderiv k (f i)) * G₀ k j) *
            X (Sum.inr j) := by
          trans ∑ j : Fin 4, (∑ k : Fin 4, C (eval sec5Ex4'3YPrime (pderiv k (f i))) *
              C (G₀ k j)) * X (Sum.inr j)
          · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [map_sum, map_mul]
      _ = ∑ j : Fin 4, C (eval sec5Ex4'3YPrime (if ![0, 3] i = j then P else 0)) *
            X (Sum.inr j) := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * X (Sum.inr j)) (congrArg C ?_)
          have hg : ∀ k, G₀ k j = eval sec5Ex4'3YPrime (sec5Ex4'3G ex4'2D k j) := fun _ ↦ rfl
          simp_rw [hg, ← map_mul, ← map_sum]
          exact congrArg (eval sec5Ex4'3YPrime) (hjac i j)
      _ = C (x₂ ^ 4) * X (Sum.inr (![0, 3] i)) := by
          induction i using fin2_elim <;>
            simp [Fin.sum_univ_four, apply_ite (eval sec5Ex4'3YPrime), hP_0]
  intro i; induction i using fin2_elim
  · have hst := scaled_taylor_congruence 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀
      (show f₁.totalDegree ≤ 3 by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simpa using (totalDegree_X_pow_le 3 (R := ex4'2D) (0 : Fin 4))
        · simpa using (totalDegree_X_pow_le 3 (R := ex4'2D) (1 : Fin 4)))
    have hlin0 : (∑ k : Fin 4, C (eval sec5Ex4'3YPrime (pderiv k f₁)) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D)) =
        C (x₂ ^ 4) * X (Sum.inr 0) := by
      simpa [f] using hlin_eval 0
    dsimp only at hst
    rw [hsum_set] at hst
    have hcoeff : C ((1 : ex4'2D) ^ (3 - 1) * x₂ ^ 4) *
          (C (x₂ ^ 4) * (X (Sum.inr 0) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D)) +
        C ((x₂ ^ 4) ^ 2) *
          (rename Sum.inr sec5Ex4'3Q1 : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D) =
        C (x₂ ^ 8) * (rename Sum.inr (g 0) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D) := by
      have hg0 : g 0 = sec5Ex4'3Q1 + X 0 := rfl
      rw [hg0, map_add, rename_X, one_pow, one_mul, ← mul_assoc, ← map_mul,
        show x₂ ^ 4 * x₂ ^ 4 = x₂ ^ 8 by ring, show (x₂ ^ 4) ^ 2 = x₂ ^ 8 by ring]
      ring
    rw [hf1_0, mul_zero, C_0, sub_zero, hlin0, hQ1, one_pow, C_1, one_mul, hcoeff] at hst
    exact hst
  · have hst := scaled_taylor_congruence 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀
      (show f₂.totalDegree ≤ 3 by
        refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
          (by rw [totalDegree_C]; exact Nat.zero_le 3))
        have h12 : (-3 * X 1 ^ 2 : MvPolynomial (Fin 4) ex4'2D).totalDegree ≤ 2 := by
          rw [show (-3 : MvPolynomial (Fin 4) ex4'2D) = C (-3) by rw [map_neg, map_ofNat]]
          exact (totalDegree_mul _ _).trans
            (by rw [totalDegree_C, zero_add]; exact totalDegree_X_pow_le 2 1)
        exact Nat.add_le_add h12 (totalDegree_X_le_one 3))
    have hlin1 : (∑ k : Fin 4, C (eval sec5Ex4'3YPrime (pderiv k f₂)) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D)) =
        C (x₂ ^ 4) * X (Sum.inr 3) := by
      simpa [f] using hlin_eval 1
    dsimp only at hst
    rw [hsum_set] at hst
    have hcoeff : C ((1 : ex4'2D) ^ (3 - 1) * x₂ ^ 4) *
          (C (x₂ ^ 4) * (X (Sum.inr 3) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D)) +
        C ((x₂ ^ 4) ^ 2) *
          (rename Sum.inr sec5Ex4'3Q2 : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D) =
        C (x₂ ^ 8) * (rename Sum.inr (g 1) : MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D) := by
      have hg1 : g 1 = sec5Ex4'3Q2 + X 3 := rfl
      rw [hg1, map_add, rename_X, one_pow, one_mul, ← mul_assoc, ← map_mul,
        show x₂ ^ 4 * x₂ ^ 4 = x₂ ^ 8 by ring, show (x₂ ^ 4) ^ 2 = x₂ ^ 8 by ring]
      ring
    rw [hf2_0, mul_zero, C_0, sub_zero, hlin1, hQ2, one_pow, C_1, one_mul, hcoeff] at hst
    exact hst

private lemma sec5Ex4'3_elim :
    let g : Fin 2 → MvPolynomial (Fin 4) ex4'2D := ![sec5Ex4'3Q1 + X 0, sec5Ex4'3Q2 + X 3]
    let I_hg : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D) :=
      Ideal.span (Set.range (Sum.elim sec5Ex4'3HPoly fun i ↦ rename Sum.inr (g i)))
    let I_g : Ideal (MvPolynomial (Fin 4) ex4'2D) := Ideal.span (Set.range g)
    ∃ e : (MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D ⧸ I_hg) ≃ₐ[ex4'2D]
        (MvPolynomial (Fin 4) ex4'2D ⧸ I_g),
      ∀ u, Nonempty (Localization.Away u ≃ₐ[ex4'2D] Localization.Away (e u)) := by
  intro g I_hg I_g
  let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
  let G₀ : Matrix (Fin 4) (Fin 4) ex4'2D := (sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)
  let p : Fin 4 → MvPolynomial (Fin 4) ex4'2D :=
    fun k ↦ C (sec5Ex4'3YPrime k) + C (x₂ ^ 4) * ∑ j : Fin 4, C (G₀ k j) * X j
  have hp_eq : ∀ k : Fin 4, sec5Ex4'3HPoly k = C (1 : ex4'2D) * X (Sum.inl k) -
      rename Sum.inr (p k) := by
    intro k; rw [← sec5Ex4'3_hH_eq k, scaledTaylorH_def]
    simp only [p, C_1, one_mul, map_add, map_mul, map_sum, rename_C, rename_X]
    ring
  have hI_hg_eq : I_hg = Ideal.span (Set.range (Sum.elim
      (fun k ↦ C (1 : ex4'2D) * X (Sum.inl k) - rename Sum.inr (p k))
      fun i ↦ rename Sum.inr (g i))) := by
    refine congrArg Ideal.span <| by
      ext z; constructor <;> rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl a, (hp_eq a).symm⟩
      · exact ⟨Sum.inr i, rfl⟩
      · exact ⟨Sum.inl a, hp_eq a⟩
      · exact ⟨Sum.inr i, rfl⟩
  let e : (MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D ⧸ I_hg) ≃ₐ[ex4'2D]
      (MvPolynomial (Fin 4) ex4'2D ⧸ I_g) :=
    (Ideal.quotientEquivAlgOfEq ex4'2D hI_hg_eq).trans
      (sec5_linearElimAlgEquiv (1 : ex4'2D) isUnit_one p g)
  exact ⟨e, fun u ↦ ⟨algEquiv_localizationAway e u⟩⟩

/-- Exact Section 5 computation and `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)` isomorphism for `ex 4'.3`
(`main.tex:735-797`). -/
theorem sec5Ex4'3_computation :
    let x₂ : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
    let f₁ : MvPolynomial (Fin 4) ex4'2D := X 0 ^ 3 - X 1 ^ 3
    let f₂ : MvPolynomial (Fin 4) ex4'2D := -3 * X 1 ^ 2 * X 3 - C (x₂ ^ 2)
    let f : Fin 2 → MvPolynomial (Fin 4) ex4'2D := ![f₁, f₂]
    let P : MvPolynomial (Fin 4) ex4'2D := 9 * X 1 ^ 4 * X 3 ^ 2
    let G₀ : Matrix (Fin 4) (Fin 4) ex4'2D := (sec5Ex4'3G ex4'2D).map (eval sec5Ex4'3YPrime)
    let g : Fin 2 → MvPolynomial (Fin 4) ex4'2D := ![sec5Ex4'3Q1 + X 0, sec5Ex4'3Q2 + X 3]
    let I_hg : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D) :=
      Ideal.span (Set.range (Sum.elim sec5Ex4'3HPoly fun i ↦ rename Sum.inr (g i)))
    let I_g : Ideal (MvPolynomial (Fin 4) ex4'2D) := Ideal.span (Set.range g)
    eval sec5Ex4'3YPrime f₁ = 0 ∧ eval sec5Ex4'3YPrime f₂ = 0 ∧
      eval sec5Ex4'3YPrime P = x₂ ^ 4 ∧
      (∀ k : Fin 4, scaledTaylorH 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ k = sec5Ex4'3HPoly k) ∧
      (∀ (i : Fin 2) (j : Fin 4),
        ∑ k : Fin 4, pderiv k (f i) * sec5Ex4'3G ex4'2D k j =
          if ![0, 3] i = j then P else 0) ∧
      taylorScaledQuadRemainder 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ 3 f₁ = sec5Ex4'3Q1 ∧
      taylorScaledQuadRemainder 1 (x₂ ^ 4) sec5Ex4'3YPrime G₀ 3 f₂ = sec5Ex4'3Q2 ∧
      (∀ i : Fin 2, rename Sum.inl (f i) - C (x₂ ^ 8) * rename Sum.inr (g i) ∈
        Ideal.span (Set.range sec5Ex4'3HPoly)) ∧
      Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg ∧
      ∃ e : (MvPolynomial (Fin 4 ⊕ Fin 4) ex4'2D ⧸ I_hg) ≃ₐ[ex4'2D]
          (MvPolynomial (Fin 4) ex4'2D ⧸ I_g),
        ∀ u, Nonempty (Localization.Away u ≃ₐ[ex4'2D] Localization.Away (e u)) := by
  intro x₂ f₁ f₂ f P G₀ g I_hg I_g
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
  let a₁ : ex4'2D := mkD (X 0)
  let a₃ : ex4'2D := mkD (X 1)
  let a : ex4'2D := mkD (X 2)
  let inv3 : ex4'2D := algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (1 / 3))
  have hrel := ex4'2D_relations
  have ha3_3 : a₃ ^ 3 = 1 := hrel.2.2.1
  have hy4_inv : (3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a) = 1 := hrel.2.2.2.2.2
  have hy0 : sec5Ex4'3YPrime 0 = a₁ * x₂ := rfl
  have hy1 : sec5Ex4'3YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hy3 : sec5Ex4'3YPrime 3 = -(inv3 * a) := rfl
  have hf1_0 : eval sec5Ex4'3YPrime f₁ = 0 := by
    simp only [f₁, map_sub, map_pow, eval_X, hy0, hy1]
    linear_combination -(a₁ * x₂) ^ 3 * ha3_3
  have hf2_0 : eval sec5Ex4'3YPrime f₂ = 0 := by
    simp only [f₂, map_sub, map_mul, map_neg, map_ofNat, map_pow, eval_X, eval_C, hy1, hy3]
    linear_combination x₂ ^ 2 * hy4_inv
  have hP_0 : eval sec5Ex4'3YPrime P = x₂ ^ 4 := by
    simp only [P, map_mul, map_pow, map_ofNat, eval_X, hy1, hy3]
    rw [show 9 * (a₁ * a₃ * x₂) ^ 4 * (-(inv3 * a)) ^ 2 =
      x₂ ^ 4 * ((3 * a₁ ^ 2 * a₃ ^ 2) * (inv3 * a)) ^ 2 by ring, hy4_inv, one_pow, mul_one]
  have hcong := sec5Ex4'3_hcong
  have hI_le : Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
    intro i
    have h1 : rename Sum.inl (f i) - C (x₂ ^ 8) * rename Sum.inr (g i) ∈ I_hg :=
      Ideal.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩) (hcong i)
    have h2 : C (x₂ ^ 8) * rename Sum.inr (g i) ∈ I_hg :=
      I_hg.mul_mem_left _ (Ideal.subset_span ⟨Sum.inr i, rfl⟩)
    simpa using I_hg.add_mem h1 h2
  exact ⟨hf1_0, hf2_0, hP_0, sec5Ex4'3_hH_eq, sec5Ex4'3_jac_pderiv x₂, sec5Ex4'3_Q1,
    sec5Ex4'3_Q2, hcong, hI_le, sec5Ex4'3_elim⟩

/-- **Disproof of `main.tex:771-772, 789` (Example 25)**: over `ex4TargetRing`,
1. The printed `T₁³` coefficient typo `2 a x₂⁹ / (27 a₁⁹ a₃⁹)` (`main.tex:771`) disagrees with the
   exact coefficient `2 x₂⁹ / (27 a₁⁹ a₃⁹)` since `a = a₃ / a₁² ≠ 1`;
2. The printed `T₁² T₃` typo (literal TeX `3a_175a_3^9`, exponent `75` vs `7`, `main.tex:772`)
   disagrees with the exact coefficient `-2 x₂¹¹ / (3 a₁⁷ a₃⁹)` since `a₁⁷ ≠ a₁⁷⁵`;
3. Printed `g₂ = Q₂ + T₂` (`main.tex:789`) disagrees with `Q₂ + T₄` at `T = (0, 1, 0, 0)`:
   `(Q₂ + T₄) - (Q₂ + T₂)` evaluates to `-1`, while the unscaled difference
   `d² (g₂_exact - g₂_printed)` evaluates to `-x₂⁸ ≠ 0`. -/
theorem sec5Ex4'3_printed_errata :
    let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
    let a₁ : ex4TargetRing := ex4'2DToTarget (mkD (X 0))
    let a₃ : ex4TargetRing := ex4'2DToTarget (mkD (X 1))
    let a : ex4TargetRing := ex4'2DToTarget (mkD (X 2))
    let a₁Inv : ex4TargetRing := a₁ * a * a₃ ^ 2
    let a₃Inv : ex4TargetRing := a₃ ^ 2
    let inv3 : ex4TargetRing := algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (1 / 3))
    let inv27 : ex4TargetRing := algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (1 / 27))
    let x₂ : ex4TargetRing := ex4'2DToTarget (algebraMap cuspLocalRing ex4'2D cuspLocalX2)
    2 * a * inv27 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9 ≠
        2 * inv27 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9 ∧
      -(2 * inv3 * x₂ ^ 11 * a₁Inv ^ 75 * a₃Inv ^ 9) ≠
        -(2 * inv3 * x₂ ^ 11 * a₁Inv ^ 7 * a₃Inv ^ 9) ∧
      (aeval ![0, 1, 0, 0] (MvPolynomial.map ex4'2DToTarget.toRingHom (sec5Ex4'3Q2 + X 3)) -
        aeval ![0, 1, 0, 0] (MvPolynomial.map ex4'2DToTarget.toRingHom (sec5Ex4'3Q2 + X 1)) =
        (-1 : ex4TargetRing) ∧
        x₂ ^ 8 * (-1 : ex4TargetRing) ≠ 0) := by
  intro mkD a₁ a₃ a a₁Inv a₃Inv inv3 inv27 x₂
  let mkF : ex4Field →+* ex4TargetRing := algebraMap ex4Field ex4TargetRing
  let aF : ex4Field := ex4a3 / ex4a1 ^ 2
  let a₁InvF : ex4Field := ex4a1 * aF * ex4a3 ^ 2
  let a₃InvF : ex4Field := ex4a3 ^ 2
  let inv3F : ex4Field := algebraMap ℚ ex4Field (1 / 3)
  let inv27F : ex4Field := algebraMap ℚ ex4Field (1 / 27)
  have hx2_eq : x₂ = algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 :=
    ex4'2DToTarget.commutes _
  have ha1_ne : ex4a1 ≠ 0 := by simpa using ex4_a1_a2_algIndep.ne_zero 0
  have ha3_ne : ex4a3 ≠ 0 := fun h0 ↦ by
    have h := ex4a3_sq; rw [h0] at h; norm_num at h
  have ha1InvF_eq : ex4a1 * a₁InvF = 1 := by
    dsimp only [a₁InvF, aF]
    have ha3_3 : ex4a3 ^ 3 = 1 := by linear_combination (ex4a3 - 1) * ex4a3_sq
    calc ex4a1 * (ex4a1 * (ex4a3 / ex4a1 ^ 2) * ex4a3 ^ 2)
        = (ex4a1 ^ 2 / ex4a1 ^ 2) * ex4a3 ^ 3 := by ring
      _ = 1 := by rw [div_self (pow_ne_zero 2 ha1_ne), ha3_3, one_mul]
  have ha1InvF_ne : a₁InvF ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at ha1InvF_eq; exact one_ne_zero ha1InvF_eq.symm
  have ha3InvF_ne : a₃InvF ≠ 0 := pow_ne_zero 2 ha3_ne
  have halg_inj := algebraicIndependent_iff_injective_aeval.mp ex4_a1_a2_algIndep
  have haF_ne_one : aF ≠ 1 := fun h1 ↦ by
    have h4 : ex4a1 ^ 4 + ex4a1 ^ 2 + 1 = 0 := by
      have hsq : ex4a1 ^ 2 = ex4a3 := by
        have hm := congrArg (· * ex4a1 ^ 2) h1
        dsimp only [aF] at hm
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 ha1_ne), one_mul] at hm
        exact hm.symm
      linear_combination ex4a3_sq + (ex4a1 ^ 2 + ex4a3 + 1) * hsq
    have hP : aeval ![ex4a1, ex4a2] (X 0 ^ 4 + X 0 ^ 2 + 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      simpa [map_add, map_pow, map_one] using h4
    have hP0 := halg_inj (hP.trans (map_zero _).symm)
    have hval := congrArg (eval ![0, 0]) hP0; norm_num at hval
  have ha1InvF_68_ne : a₁InvF ^ 68 ≠ 1 := fun h1 ↦ by
    have h68 : ex4a1 ^ 68 = 1 := by
      calc ex4a1 ^ 68 = ex4a1 ^ 68 * a₁InvF ^ 68 := by rw [h1, mul_one]
        _ = (ex4a1 * a₁InvF) ^ 68 := by ring
        _ = 1 := by rw [ha1InvF_eq, one_pow]
    have hP : aeval ![ex4a1, ex4a2] (X 0 ^ 68 - 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      simpa [map_sub, map_pow, map_one, sub_eq_zero] using h68
    have hP0 := halg_inj (hP.trans (map_zero _).symm)
    have hval := congrArg (eval ![0, 0]) hP0; norm_num at hval
  have ha1_eq : a₁ = mkF ex4a1 := by
    dsimp only [a₁, mkD, ex4'2DToTarget]; change aeval _ (X 0) = _; simp; rfl
  have ha3_eq : a₃ = mkF ex4a3 := by
    dsimp only [a₃, mkD, ex4'2DToTarget]; change aeval _ (X 1) = _; simp; rfl
  have ha_eq : a = mkF aF := by
    dsimp only [a, mkD, ex4'2DToTarget, aF]; change aeval _ (X 2) = _; simp; rfl
  have hinv3_eq : inv3 = mkF inv3F := rfl
  have hinv27_eq : inv27 = mkF inv27F := rfl
  have ha1Inv_eq : a₁Inv = mkF a₁InvF := by
    dsimp only [a₁Inv, a₁InvF]; rw [ha1_eq, ha_eq, ha3_eq]
    simp only [← map_pow, ← map_mul]
  have ha3Inv_eq : a₃Inv = mkF a₃InvF := by
    dsimp only [a₃Inv, a₃InvF]; rw [ha3_eq, ← map_pow]
  have hdiff1 :
      2 * a * inv27 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9 -
          2 * inv27 * x₂ ^ 9 * a₁Inv ^ 9 * a₃Inv ^ 9 =
        algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 ^ 9 *
          mkF (2 * (aF - 1) * inv27F * a₁InvF ^ 9 * a₃InvF ^ 9) := by
    rw [← hx2_eq, ha_eq, hinv27_eq, ha1Inv_eq, ha3Inv_eq]
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]; ring
  have hc1_ne : (2 * (aF - 1) * inv27F * a₁InvF ^ 9 * a₃InvF ^ 9 : ex4Field) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_) ?_
    · exact sub_ne_zero.mpr haF_ne_one
    · intro h0; have := (algebraMap ℚ ex4Field).injective (h0.trans (map_zero _).symm)
      norm_num at this
    · exact pow_ne_zero 9 ha1InvF_ne
    · exact pow_ne_zero 9 ha3InvF_ne
  have hdiff2 :
      -(2 * inv3 * x₂ ^ 11 * a₁Inv ^ 75 * a₃Inv ^ 9) -
          -(2 * inv3 * x₂ ^ 11 * a₁Inv ^ 7 * a₃Inv ^ 9) =
        algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 ^ 11 *
          mkF (-(2 * inv3F * (a₁InvF ^ 75 - a₁InvF ^ 7) * a₃InvF ^ 9)) := by
    rw [← hx2_eq, hinv3_eq, ha1Inv_eq, ha3Inv_eq]
    simp only [map_neg, map_mul, map_pow, map_sub, map_ofNat]; ring
  have hc2_ne : (-(2 * inv3F * (a₁InvF ^ 75 - a₁InvF ^ 7) * a₃InvF ^ 9) : ex4Field) ≠ 0 := by
    rw [neg_ne_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_
    · intro h0; have := (algebraMap ℚ ex4Field).injective (h0.trans (map_zero _).symm)
      norm_num at this
    · have hfac : a₁InvF ^ 75 - a₁InvF ^ 7 = a₁InvF ^ 7 * (a₁InvF ^ 68 - 1) := by ring
      rw [hfac]
      exact mul_ne_zero (pow_ne_zero 7 ha1InvF_ne) (sub_ne_zero.mpr ha1InvF_68_ne)
    · exact pow_ne_zero 9 ha3InvF_ne
  refine ⟨fun heq ↦ ex4Target_x2_pow_mul_algebraMap_ne_zero 9 hc1_ne ?_,
      fun heq ↦ ex4Target_x2_pow_mul_algebraMap_ne_zero 11 hc2_ne ?_,
      ⟨by simp [map_add], by rw [mul_neg_one, neg_ne_zero, hx2_eq]; simpa [map_pow] using
        algebraMap_ex4Target_x2_pow_ne_zero 8⟩⟩
  · rw [← hdiff1, heq, sub_self]
  · rw [← hdiff2, heq, sub_self]

end Section5Ex4'3

end Papers.arxiv_1508_05511
